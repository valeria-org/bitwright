//! Building expressions, with construction-time canonicalization.
//!
//! Every stored node is canonical; there is no raw mode. The rules below are O(1), sound
//! under bitwright's total semantics (they are tested exhaustively at small widths against the
//! independent reference evaluator), and never increase the node count of the result.
//!
//! 1. Validation of arity and widths (errors, never panics).
//! 2. Folding when every operand is a constant.
//! 3. Canonical operand order for commutative operators (constants on the right); `ugt/uge/
//!    sgt/sge` become swapped `ult/ule/slt/sle`.
//! 4. Normalized spellings: `x - c -> x + (-c)`, `0 - x -> -x`, rotate counts reduced modulo
//!    the width, `rotr` by a constant becomes `rotl`, `not(cmp)` becomes the inverse compare,
//!    `x ^ ones -> ~x`, `select(~c, a, b) -> select(c, b, a)`.
//! 5. Identities: neutral and absorbing constants, `x ^ x`, `x - x`, idempotence of `&`/`|`,
//!    involutions (`~~x`, `--x`, `bswap∘bswap`, `bitrev∘bitrev`), reflexive and trivially
//!    decided compares, `select` with a constant condition or equal arms.
//! 6. Cast collapse: nested extensions, extract of an extract, extract that stays inside the
//!    operand of an extension or a concatenation, concatenation of adjacent extracts, and
//!    `concat(0, x) -> zext(x)`.

use super::{Context, Expr, Node, OpCode};
use crate::error::{Error, WidthError};
use crate::ext::{ExtId, ExtSig, Registry};
use crate::ops::{BinOp, CmpOp, CmpOpExt, UnOp};
use crate::{BitVec, Width};

/// Maximum constant-offset steps inspected per native array address.
const ARRAY_OFFSET_STEPS: usize = 8;

/// The possible argument orders of an extension call before canonicalization.
fn ext_orders(args: [u32; 3], swappable: bool) -> impl Iterator<Item = [u32; 3]> {
    core::iter::once(args).chain(swappable.then_some([args[1], args[0], args[2]]))
}

/// Work shared by every requested projection of one extension call.
struct ExtCall<'a> {
    reg: &'a Registry,
    op: ExtId,
    arity: usize,
    kids: [u32; crate::ext::MAX_ARGS],
    swappable: bool,
    folded: Option<Vec<BitVec>>,
}

impl Context {
    // ----- predicates on stored nodes -------------------------------------------------------

    fn is_const_where(&self, i: u32, f: impl Fn(&BitVec) -> bool) -> bool {
        self.const_val(i).is_some_and(|v| f(&v))
    }

    /// The value of an inline (at most 64-bit) constant node without building a `BitVec`.
    fn small_const(&self, i: u32) -> Option<u64> {
        let n = self.node(i);
        (n.op == OpCode::Const && n.aux & super::AUX_POOLED == 0)
            .then(|| u64::from(n.a) | (u64::from(n.b) << 32))
    }

    fn is_zero(&self, i: u32) -> bool {
        match self.small_const(i) {
            Some(v) => v == 0,
            None => self.is_const_where(i, BitVec::is_zero),
        }
    }

    fn is_ones(&self, i: u32) -> bool {
        match self.small_const(i) {
            Some(v) => v == u64::MAX >> (64 - self.wid(i)),
            None => self.is_const_where(i, BitVec::is_ones),
        }
    }

    /// Whether `b` is a constant shift count of at least `w`.
    fn shifts_out(&self, b: u32, w: u16) -> bool {
        match self.small_const(b) {
            Some(v) => v >= u64::from(w),
            None => self.is_const_where(b, |c| count_at_least(c, w)),
        }
    }

    fn is_one(&self, i: u32) -> bool {
        match self.small_const(i) {
            Some(v) => v == 1,
            None => self.is_const_where(i, |v| v.to_u64() == Some(1)),
        }
    }

    /// The quotient in `(x / d) * d`, signed or unsigned. Match the actual divisor node:
    /// a truncated quotient or a product at another width need not have the same bounds.
    pub(crate) fn product_quotient(&self, p: u32) -> Option<Node> {
        let p = self.node(p);
        if p.op != OpCode::Mul {
            return None;
        }
        [(p.a, p.b), (p.b, p.a)].into_iter().find_map(|(q, d)| {
            let q = self.node(q);
            (matches!(q.op, OpCode::UDiv | OpCode::SDiv) && q.b == d).then_some(q)
        })
    }

    /// Sign bit of `(x ^ p) & (x ^ r)`, where `p = (x/d)*d`. A signed
    /// quotient rounds toward zero, so `x-p` cannot overflow. An unsigned one
    /// rounds down: `x` and `p` differ in sign only between the sign boundary
    /// and the next multiple of `d`.
    fn remainder_overflow_bit(&mut self, left: u32, right: u32) -> Result<Option<u32>, Error> {
        let (a, b) = (self.node(left), self.node(right));
        if a.op != OpCode::Xor || b.op != OpCode::Xor {
            return Ok(None);
        }
        let (x, u, v) = if a.a == b.a {
            (a.a, a.b, b.b)
        } else if a.a == b.b {
            (a.a, a.b, b.a)
        } else if a.b == b.a {
            (a.b, a.a, b.b)
        } else if a.b == b.b {
            (a.b, a.a, b.a)
        } else {
            return Ok(None);
        };
        for (p, r) in [(u, v), (v, u)] {
            let Some(q) = self.product_quotient(p).filter(|q| q.a == x) else {
                continue;
            };
            let rem = self.node(r);
            let difference = rem.a == x && rem.b == p && rem.op == OpCode::Sub;
            let remainder = rem.a == x && rem.b == q.b;
            if q.op == OpCode::SDiv {
                if difference || (remainder && rem.op == OpCode::SRem) {
                    return self.c_bool(false).map(Some);
                }
                continue;
            }
            let w = self.wid(x);
            let Some(d) = self.small_const(q.b).filter(|&d| d != 0 && w <= 64) else {
                continue;
            };
            let sign = 1 << (w - 1);
            // In the crossing interval x is negative. Its remainder has its
            // sign set iff d > sign (then p=0 and r=x throughout that interval).
            let other_negative = if difference || (remainder && rem.op == OpCode::URem) {
                d > sign
            } else if let Some(c) = self.small_const(r) {
                c & sign != 0
            } else {
                continue;
            };
            let offset = sign % d;
            if other_negative || offset == 0 {
                return self.c_bool(false).map(Some);
            }
            // [sign, ceil(sign/d)*d) in one unsigned comparison. No endpoint
            // overflow, including for a 64-bit word.
            let s = self.mk_const_u64(w, sign)?;
            let biased = self.c_bin(BinOp::Xor, x, s)?;
            let span = self.mk_const_u64(w, d - offset)?;
            return self.c_cmp(CmpOp::Ult, biased, span).map(Some);
        }
        Ok(None)
    }

    fn c_zero(&mut self, w: u16) -> Result<u32, Error> {
        if w <= 64 {
            return self.mk_const_u64(w, 0);
        }
        self.mk_const(&BitVec::zero(Width::new(w)?))
    }

    fn c_bool(&mut self, b: bool) -> Result<u32, Error> {
        self.mk_const_u64(1, u64::from(b))
    }

    fn c_uint(&mut self, w: u16, v: u64) -> Result<u32, Error> {
        if (1..=64).contains(&w) {
            return self.mk_const_u64(w, v & (u64::MAX >> (64 - w)));
        }
        self.mk_const(&BitVec::wrapping_from_u64(Width::new(w)?, v))
    }

    // ----- canonicalizing constructors on indices -------------------------------------------

    pub(crate) fn c_un(&mut self, op: UnOp, a: u32) -> Result<u32, Error> {
        let n = self.node(a);
        let w = n.width;
        if op == UnOp::Bswap && !w.is_multiple_of(8) {
            return Err(WidthError::NotByteMultiple { bits: w }.into());
        }
        if let Some(v) = self.const_val(a) {
            return self.mk_const(&BitVec::un_unchecked(op, &v));
        }
        match op {
            UnOp::Not => {
                if n.op == OpCode::Not {
                    return Ok(n.a);
                }
                if let Some(c) = n.op.as_cmp() {
                    let (q, swap) = c.negated().canonical();
                    let (x, y) = if swap { (n.b, n.a) } else { (n.a, n.b) };
                    return self.c_cmp(q, x, y);
                }
            }
            UnOp::Neg if n.op == OpCode::Neg => return Ok(n.a),
            UnOp::Bswap if n.op == OpCode::Bswap || w == 8 => {
                return Ok(if w == 8 { a } else { n.a });
            }
            UnOp::Bswap if n.op == OpCode::Not => {
                let inner = self.c_un(UnOp::Bswap, n.a)?;
                return self.c_un(UnOp::Not, inner);
            }
            UnOp::BitRev if n.op == OpCode::BitRev || w == 1 => {
                return Ok(if w == 1 { a } else { n.a });
            }
            UnOp::Popcnt if w == 1 => return Ok(a),
            UnOp::Popcnt if n.op == OpCode::Bswap => return self.c_un(UnOp::Popcnt, n.a),
            _ => {}
        }
        self.mk(Node::new(OpCode::from_un(op), w, a, 0, 0))
    }

    pub(crate) fn c_bin(&mut self, op: BinOp, a: u32, b: u32) -> Result<u32, Error> {
        let (wa, wb) = (self.wid(a), self.wid(b));
        if wa != wb {
            return Err(WidthError::Mismatch {
                left: wa,
                right: wb,
            }
            .into());
        }
        let w = wa;
        if self.is_const(a)
            && self.is_const(b)
            && let (Some(x), Some(y)) = (self.const_val(a), self.const_val(b))
        {
            return self.mk_const(&BitVec::bin_unchecked(op, &x, &y));
        }
        // Commutative operators: constants right, otherwise the canonical order.
        let (a, b) = if op.is_commutative() && self.order(a, b).is_gt() {
            (b, a)
        } else {
            (a, b)
        };
        if matches!(op, BinOp::And | BinOp::Or)
            && self.node(a).op == OpCode::Bswap
            && self.node(b).op == OpCode::Bswap
        {
            let inner = self.c_bin(op, self.node(a).a, self.node(b).a)?;
            return self.c_un(UnOp::Bswap, inner);
        }
        match op {
            BinOp::Sub => {
                if a == b {
                    return self.c_zero(w);
                }
                if let Some(c) = self.small_const(b) {
                    if c == 0 {
                        return Ok(a);
                    }
                    let neg = self.c_uint(w, c.wrapping_neg())?;
                    return self.c_bin(BinOp::Add, a, neg);
                }
                if let Some(c) = self.const_val(b) {
                    if c.is_zero() {
                        return Ok(a);
                    }
                    let neg = self.mk_const(&BitVec::un_unchecked(UnOp::Neg, &c))?;
                    return self.c_bin(BinOp::Add, a, neg);
                }
                if self.is_zero(a) {
                    return self.c_un(UnOp::Neg, b);
                }
            }
            BinOp::Add if self.is_zero(b) => return Ok(a),
            // `a + a` is `a << 1`: one form for a doubling, the one the rules and passes read
            // (as every other power of two is a shift).
            BinOp::Add if a == b => {
                let one = self.c_uint(w, 1)?;
                return self.c_bin(BinOp::Shl, a, one);
            }
            BinOp::Mul => {
                if self.is_zero(b) {
                    return Ok(b);
                }
                if self.is_one(b) {
                    return Ok(a);
                }
            }
            BinOp::And => {
                if self.is_zero(b) || a == b {
                    return Ok(b);
                }
                if self.is_ones(b) {
                    return Ok(a);
                }
                if w == 1
                    && let Some(bit) = self.remainder_overflow_bit(a, b)?
                {
                    return Ok(bit);
                }
            }
            BinOp::Or => {
                if self.is_ones(b) || a == b {
                    return Ok(b);
                }
                if self.is_zero(b) {
                    return Ok(a);
                }
            }
            BinOp::Xor => {
                if a == b {
                    return self.c_zero(w);
                }
                if self.is_zero(b) {
                    return Ok(a);
                }
                if self.is_ones(b) {
                    return self.c_un(UnOp::Not, a);
                }
            }
            BinOp::UMulHi => {
                if self.is_zero(b) {
                    return Ok(b);
                }
                if self.is_one(b) {
                    return self.c_zero(w);
                }
            }
            BinOp::SMulHi if self.is_zero(b) => return Ok(b),
            BinOp::UDiv => {
                if self.is_zero(b) {
                    return self.mk_const(&BitVec::ones(Width::new(w)?));
                }
                if self.is_one(b) {
                    return Ok(a);
                }
            }
            BinOp::URem => {
                if self.is_zero(a) || self.is_zero(b) {
                    return Ok(a);
                }
                if self.is_one(b) {
                    return self.c_zero(w);
                }
            }
            BinOp::SDiv => {
                if self.is_one(b) {
                    return Ok(a);
                }
                if self.is_ones(b) {
                    return self.c_un(UnOp::Neg, a);
                }
            }
            BinOp::SRem => {
                if self.is_zero(b) {
                    return Ok(a);
                }
                if self.is_one(b) || self.is_ones(b) {
                    return self.c_zero(w);
                }
            }
            BinOp::Shl | BinOp::LShr => {
                if self.is_zero(b) || self.is_zero(a) {
                    return Ok(a);
                }
                if self.shifts_out(b, w) {
                    return self.c_zero(w);
                }
            }
            BinOp::AShr => {
                if self.is_zero(b) || self.is_zero(a) || self.is_ones(a) {
                    return Ok(a);
                }
                if self.shifts_out(b, w) {
                    let top = self.c_uint(w, u64::from(w) - 1)?;
                    return self.c_bin(BinOp::AShr, a, top);
                }
            }
            BinOp::RotL | BinOp::RotR => {
                if self.is_zero(a) || self.is_ones(a) {
                    return Ok(a);
                }
                if let Some(c) = self.const_val(b) {
                    let r = count_mod(&c, w);
                    if r == 0 {
                        return Ok(a);
                    }
                    let left = if op == BinOp::RotL {
                        r
                    } else {
                        u64::from(w) - r
                    };
                    if op == BinOp::RotR || c.to_u64() != Some(left) {
                        let k = self.c_uint(w, left)?;
                        return self.c_bin(BinOp::RotL, a, k);
                    }
                    // Fold constant rotations of shift-or/xor rotation spellings directly:
                    // `rotl((x << s) | (x >>u (W - s)), k2) == rotl(x, (s + k2) % W)` for `0 < s < W`.
                    // (`rotl(rotl(x, k1), k2)` is left to `core.shift::rotl_rotl`.)
                    let inner = self.node(a);
                    let w64 = u64::from(w);
                    if matches!(inner.op, OpCode::Or | OpCode::Xor) {
                        let (na, nb) = (self.node(inner.a), self.node(inner.b));
                        let pair = match (na.op, nb.op) {
                            (OpCode::Shl, OpCode::LShr) => Some((na, nb)),
                            (OpCode::LShr, OpCode::Shl) => Some((nb, na)),
                            _ => None,
                        };
                        if let Some((shl, lshr)) = pair
                            && shl.a == lshr.a
                            && let (Some(sa), Some(sb)) = (
                                self.const_val(shl.b).and_then(|v| v.to_u64()),
                                self.const_val(lshr.b).and_then(|v| v.to_u64()),
                            )
                            && sa > 0
                            && sa < w64
                            && sb == w64 - sa
                        {
                            let sum = (sa + left) % w64;
                            return if sum == 0 {
                                Ok(shl.a)
                            } else {
                                let k = self.c_uint(w, sum)?;
                                self.c_bin(BinOp::RotL, shl.a, k)
                            };
                        }
                    }
                }
            }
            BinOp::Pdep | BinOp::Pext => {
                if self.is_zero(a) || self.is_zero(b) {
                    return self.c_zero(w);
                }
                if self.is_ones(b) {
                    return Ok(a);
                }
            }
            _ => {}
        }
        self.mk(Node::new(OpCode::from_bin(op), w, a, b, 0))
    }

    pub(crate) fn c_cmp(&mut self, op: CmpOp, a: u32, b: u32) -> Result<u32, Error> {
        let (wa, wb) = (self.wid(a), self.wid(b));
        if wa != wb {
            return Err(WidthError::Mismatch {
                left: wa,
                right: wb,
            }
            .into());
        }
        if self.is_const(a)
            && self.is_const(b)
            && let (Some(x), Some(y)) = (self.const_val(a), self.const_val(b))
        {
            return self.c_bool(BitVec::cmp_unchecked(op, &x, &y));
        }
        let (a, b) = if op.is_commutative() && self.order(a, b).is_gt() {
            (b, a)
        } else {
            (a, b)
        };
        if a == b {
            return self.c_bool(matches!(op, CmpOp::Eq | CmpOp::Ule | CmpOp::Sle));
        }
        if matches!(op, CmpOp::Eq | CmpOp::Ne) {
            for (id, other) in [(a, b), (b, a)] {
                let n = self.node(id);
                match n.op {
                    // Division by zero returns all ones, so x <u 0 also gives the
                    // correct result for the zero-quotient test.
                    OpCode::UDiv if self.is_zero(other) => {
                        return if op == CmpOp::Eq {
                            self.c_cmp(CmpOp::Ult, n.a, n.b)
                        } else {
                            self.c_cmp(CmpOp::Ule, n.b, n.a)
                        };
                    }
                    // With a nonzero divisor, the remainder changes x iff y <= x.
                    // Subtracting zero leaves x unchanged; an unsigned borrow makes it
                    // larger. This comparison therefore also handles the totalized y=0 case.
                    OpCode::URem if n.a == other => {
                        if self.is_const(n.b) {
                            // urem(x, 0) has already folded to x.
                            return if op == CmpOp::Eq {
                                self.c_cmp(CmpOp::Ult, n.a, n.b)
                            } else {
                                self.c_cmp(CmpOp::Ule, n.b, n.a)
                            };
                        }
                        let difference = self.c_bin(BinOp::Sub, n.a, n.b)?;
                        return if op == CmpOp::Eq {
                            self.c_cmp(CmpOp::Ule, n.a, difference)
                        } else {
                            self.c_cmp(CmpOp::Ult, difference, n.a)
                        };
                    }
                    _ => {}
                }
            }
        }
        let smin = |v: &BitVec| *v == BitVec::smin(v.width());
        let smax = |v: &BitVec| *v == BitVec::smax(v.width());
        let sign_test = match op {
            CmpOp::Sle if self.is_zero(a) => Some((b, true)),
            CmpOp::Slt if self.is_zero(b) => Some((a, false)),
            _ => None,
        };
        if let Some((i, invert)) = sign_test {
            let n = self.node(i);
            if n.op == OpCode::And
                && let Some(bit) = self.remainder_overflow_bit(n.a, n.b)?
            {
                return if invert {
                    self.c_un(UnOp::Not, bit)
                } else {
                    Ok(bit)
                };
            }
        }
        // floor(x/d)*d <= x without wrapping; when d is zero the product is zero.
        let unsigned_bound = |x, p| {
            self.product_quotient(p)
                .is_some_and(|q| q.op == OpCode::UDiv && q.a == x)
        };
        let decided = match op {
            CmpOp::Ult if self.is_zero(b) || self.is_ones(a) => Some(false),
            CmpOp::Ule if self.is_zero(a) || self.is_ones(b) => Some(true),
            CmpOp::Slt if self.is_const_where(b, smin) || self.is_const_where(a, smax) => {
                Some(false)
            }
            CmpOp::Sle if self.is_const_where(a, smin) || self.is_const_where(b, smax) => {
                Some(true)
            }
            CmpOp::Ult if unsigned_bound(a, b) => Some(false),
            CmpOp::Ule if unsigned_bound(b, a) => Some(true),
            _ => None,
        };
        if let Some(d) = decided {
            return self.c_bool(d);
        }
        if wa == 1 && matches!(op, CmpOp::Eq | CmpOp::Ne) {
            // 1-bit equality with a constant is the operand or its complement.
            if let Some(c) = self.const_val(b) {
                let keep = (op == CmpOp::Eq) != c.is_zero();
                return if keep { Ok(a) } else { self.c_un(UnOp::Not, a) };
            }
        }
        self.mk(Node::new(OpCode::from_cmp(op), 1, a, b, 0))
    }

    /// Small sums of zero-extended bits. Count each occurrence even
    /// if part of the sum is shared. An unsigned sum of n bits is at
    /// most n, so crossing a zero extension requires n < 2^width.
    fn bit_sum(&self, root: u32) -> Option<([u32; 8], usize)> {
        let mut terms = [root; 8];
        let (mut i, mut count) = (0, 1);
        while i < count {
            let n = self.node(terms[i]);
            match n.op {
                OpCode::Add if count < terms.len() => {
                    terms[i] = n.a;
                    terms[count] = n.b;
                    count += 1;
                }
                OpCode::Zext if self.wid(n.a) == 1 => {
                    terms[i] = n.a;
                    i += 1;
                }
                _ => return None,
            }
        }
        (count >= 3 && count < (1usize << self.wid(root).min(4))).then_some((terms, count))
    }

    pub(crate) fn c_zext(&mut self, a: u32, to: u16) -> Result<u32, Error> {
        let w = self.wid(a);
        let tw = Width::new(to)?;
        if to < w {
            return Err(WidthError::NotWider { from: w, to }.into());
        }
        if to == w {
            return Ok(a);
        }
        if let Some(v) = self.const_val(a) {
            return self.mk_const(&v.zext(tw)?);
        }
        let n = self.node(a);
        if n.op == OpCode::Zext {
            return self.c_zext(n.a, to);
        }
        if n.op == OpCode::Add
            && self.len().saturating_add(16) <= self.config.max_nodes as usize
            && self.engine_allowance.is_none_or(|left| left >= 16)
            && let Some((bits, count)) = self.bit_sum(a)
        {
            let mut sum = self.c_zext(bits[0], to)?;
            for &bit in &bits[1..count] {
                let term = self.c_zext(bit, to)?;
                sum = self.c_bin(BinOp::Add, sum, term)?;
            }
            return Ok(sum);
        }
        self.mk(Node::new(OpCode::Zext, to, a, 0, 0))
    }

    pub(crate) fn c_sext(&mut self, a: u32, to: u16) -> Result<u32, Error> {
        let w = self.wid(a);
        let tw = Width::new(to)?;
        if to < w {
            return Err(WidthError::NotWider { from: w, to }.into());
        }
        if to == w {
            return Ok(a);
        }
        if let Some(v) = self.const_val(a) {
            return self.mk_const(&v.sext(tw)?);
        }
        let n = self.node(a);
        match n.op {
            OpCode::Sext => return self.c_sext(n.a, to),
            // The top bit of a strict zero extension is 0.
            OpCode::Zext => return self.c_zext(n.a, to),
            _ => {}
        }
        self.mk(Node::new(OpCode::Sext, to, a, 0, 0))
    }

    pub(crate) fn c_extract(&mut self, a: u32, lo: u16, len: u16) -> Result<u32, Error> {
        let w = self.wid(a);
        let lw = Width::new(len)?;
        if u32::from(lo) + u32::from(len) > u32::from(w) {
            return Err(WidthError::ExtractRange { width: w, lo, len }.into());
        }
        if lo == 0 && len == w {
            return Ok(a);
        }
        if let Some(v) = self.const_val(a) {
            return self.mk_const(&v.extract(lo, lw)?);
        }
        let n = self.node(a);
        let inner_w = |cx: &Self| cx.wid(n.a);
        match n.op {
            OpCode::And if len == 1 && lo == w - 1 => {
                if let Some(bit) = self.remainder_overflow_bit(n.a, n.b)? {
                    return Ok(bit);
                }
            }
            OpCode::Extract => return self.c_extract(n.a, n.b as u16 + lo, len),
            OpCode::Zext => {
                let iw = inner_w(self);
                if lo + len <= iw {
                    return self.c_extract(n.a, lo, len);
                }
                if lo >= iw {
                    return self.c_zero(len);
                }
            }
            OpCode::Sext => {
                let iw = inner_w(self);
                if lo + len <= iw {
                    return self.c_extract(n.a, lo, len);
                }
                if len == 1 && lo >= iw - 1 {
                    return self.c_extract(n.a, iw - 1, 1);
                }
            }
            OpCode::Concat => {
                let low_w = self.wid(n.b);
                if lo + len <= low_w {
                    return self.c_extract(n.b, lo, len);
                }
                if lo >= low_w {
                    return self.c_extract(n.a, lo - low_w, len);
                }
            }
            _ => {}
        }
        self.mk(Node::new(OpCode::Extract, len, a, u32::from(lo), 0))
    }

    pub(crate) fn c_concat(&mut self, hi: u32, lo: u32) -> Result<u32, Error> {
        let (hw, lw) = (self.wid(hi), self.wid(lo));
        let total = u32::from(hw) + u32::from(lw);
        if total > u32::from(Width::MAX_BITS) {
            return Err(WidthError::ConcatTooWide { hi: hw, lo: lw }.into());
        }
        let total = total as u16;
        if let (Some(h), Some(l)) = (self.const_val(hi), self.const_val(lo)) {
            return self.mk_const(&BitVec::concat(&h, &l)?);
        }
        if self.is_zero(hi) {
            return self.c_zext(lo, total);
        }
        let (nh, nl) = (self.node(hi), self.node(lo));
        if nh.op == OpCode::Concat
            && let (Some(left), Some(right)) = (self.const_val(nh.b), self.const_val(lo))
        {
            let tail = self.mk_const(&BitVec::concat(&left, &right)?)?;
            return self.c_concat(nh.a, tail);
        }
        if nh.op == OpCode::Extract
            && nl.op == OpCode::Extract
            && nh.a == nl.a
            && nh.b == nl.b + u32::from(lw)
        {
            return self.c_extract(nl.a, nl.b as u16, total);
        }
        self.mk(Node::new(OpCode::Concat, total, hi, lo, 0))
    }

    pub(crate) fn c_select(&mut self, c: u32, t: u32, f: u32) -> Result<u32, Error> {
        let wc = self.wid(c);
        if wc != 1 {
            return Err(WidthError::ConditionWidth { bits: wc }.into());
        }
        let (wt, wf) = (self.wid(t), self.wid(f));
        if wt != wf {
            return Err(WidthError::Mismatch {
                left: wt,
                right: wf,
            }
            .into());
        }
        if let Some(v) = self.const_val(c) {
            return Ok(if v.is_zero() { f } else { t });
        }
        if t == f {
            return Ok(t);
        }
        let nc = self.node(c);
        if nc.op == OpCode::Not {
            return self.c_select(nc.a, f, t);
        }
        if wt == 1 {
            if self.is_one(t) && self.is_zero(f) {
                return Ok(c);
            }
            if self.is_zero(t) && self.is_one(f) {
                return self.c_un(UnOp::Not, c);
            }
        }
        self.mk(Node::new(OpCode::Select, wt, c, t, f))
    }

    /// The registry operation `op` and its signature at the widths of `args`.
    fn ext_sig(
        &self,
        op: ExtId,
        args: &[u32],
    ) -> Result<(std::sync::Arc<Registry>, ExtSig), Error> {
        let reg = self
            .registry
            .clone()
            .ok_or_else(|| Error::Unsupported("the context has no extension registry".into()))?;
        let o = reg
            .op(op)
            .ok_or_else(|| Error::Unsupported("no such extension operation".into()))?;
        if args.is_empty() || args.len() > crate::ext::MAX_ARGS {
            return Err(Error::Unsupported(format!(
                "`{}` called with {} arguments (1 to {})",
                o.name(),
                args.len(),
                crate::ext::MAX_ARGS
            )));
        }
        let mut widths = [Width::W1; crate::ext::MAX_ARGS];
        for (slot, &arg) in widths.iter_mut().zip(args) {
            *slot = self.width_of(arg);
        }
        let widths = &widths[..args.len()];
        let sig = o.signature(widths).map_err(|why| {
            Error::Unsupported(format!(
                "`{}` at widths {:?}: {why}",
                o.name(),
                widths.iter().map(|w| w.bits()).collect::<Vec<_>>()
            ))
        })?;
        if sig.is_empty() || sig.len() > crate::ext::MAX_OUTPUTS {
            return Err(Error::Contract(format!(
                "`{}` declares {} outputs",
                o.name(),
                sig.len()
            )));
        }
        Ok((reg, sig))
    }

    fn prepare_ext<'a>(
        &self,
        reg: &'a Registry,
        op: ExtId,
        sig: &ExtSig,
        args: &[u32],
    ) -> Result<ExtCall<'a>, Error> {
        let o = reg
            .op(op)
            .ok_or_else(|| Error::Contract("no such operation".into()))?;
        let arity = args.len();
        let mut kids = [0u32; 3];
        kids[..arity].copy_from_slice(args);
        // Commutative operations take their first two arguments in canonical order (only
        // arguments of one width can trade places).
        let swappable = o.traits().can_swap(args, |i| self.width_of(i));
        if swappable && self.order(kids[0], kids[1]).is_gt() {
            kids.swap(0, 1);
        }
        // A host returning an invalid tuple cannot justify folding any output.
        let folded = self.const_val(kids[0]).and_then(|first| {
            let mut vals = [first; crate::ext::MAX_ARGS];
            for i in 1..arity {
                vals[i] = self.const_val(kids[i])?;
            }
            crate::ext::run_eval_at(o, sig, &vals[..arity]).ok()
        });
        Ok(ExtCall {
            reg,
            op,
            arity,
            kids,
            swappable,
            folded,
        })
    }

    fn ext_projection(&mut self, call: &ExtCall<'_>, k: usize, w: Width) -> Result<u32, Error> {
        if let Some(out) = &call.folded {
            return self.mk_const(&out[k]);
        }
        let (op, arity, kids) = (call.op, call.arity, call.kids);
        // A round trip may name either call's arguments in their pre-canonical order.
        for rt in call.reg.round_trips(op.raw()) {
            if usize::from(rt.g_output) != k || rt.args.len() != arity {
                continue;
            }
            let Some(pos) = rt
                .args
                .iter()
                .position(|a| *a == crate::ext::InverseArg::Output)
            else {
                continue;
            };
            for outer in ext_orders(kids, call.swappable) {
                let inner = self.node(outer[pos]);
                let Some((f_arity, f_out)) = inner.op.as_ext() else {
                    continue;
                };
                let arg = usize::from(rt.f_arg);
                if inner.aux != rt.f || f_out != usize::from(rt.f_output) || arg >= f_arity {
                    continue;
                }
                let args = [inner.a, inner.b, inner.c];
                for fargs in ext_orders(args, self.ext_can_swap(inner)) {
                    let fits = rt.args.iter().zip(outer).all(|(a, x)| match *a {
                        crate::ext::InverseArg::Output => x == outer[pos],
                        crate::ext::InverseArg::Arg(i) => {
                            fargs[..f_arity].get(usize::from(i)) == Some(&x)
                        }
                    });
                    if fits && self.wid(fargs[arg]) == w.bits() {
                        return Ok(fargs[arg]);
                    }
                }
            }
        }
        let code = OpCode::ext(arity, k)
            .ok_or_else(|| Error::Unsupported(format!("output {k} of {arity} arguments")))?;
        let mut n = Node::new(code, w.bits(), kids[0], kids[1], kids[2]);
        n.aux = op.raw();
        self.mk(n)
    }

    /// Validate the requested output before evaluating, and intern only that projection.
    pub(crate) fn c_ext(&mut self, op: ExtId, k: usize, args: &[u32]) -> Result<u32, Error> {
        let (reg, sig) = self.ext_sig(op, args)?;
        let w = sig
            .width(k)
            .ok_or_else(|| Error::Unsupported(format!("no output {k}")))?;
        let call = self.prepare_ext(&reg, op, &sig, args)?;
        self.ext_projection(&call, k, w)
    }

    /// [`Context::c_ext`] for the operation at registry position `index` (from a node).
    fn c_ext_at(&mut self, index: u8, k: usize, args: &[u32]) -> Result<u32, Error> {
        let op = self
            .registry
            .as_deref()
            .and_then(|r| r.id_at(index))
            .ok_or_else(|| Error::Contract("an extension node without its operation".into()))?;
        self.c_ext(op, k, args)
    }

    /// Rebuilds node `i` with new children, through the canonicalizing constructors.
    pub(crate) fn rebuild(&mut self, i: u32, kids: [u32; 3]) -> Result<u32, Error> {
        let n = self.node(i);
        if matches!(n.op, OpCode::Const | OpCode::Sym | OpCode::ArrSym) {
            return Ok(i);
        }
        let fp = self.fp_desc(i);
        self.rebuild_node(n, fp, kids)
    }

    /// Node `n` (of this context or another, with its floating-point description `fp`, if it
    /// is a floating-point operation) over the children `kids` of this one, through the
    /// canonicalizing constructors. Not for constants and symbols.
    fn rebuild_node(
        &mut self,
        n: Node,
        fp: Option<crate::fp::node::Desc>,
        kids: [u32; 3],
    ) -> Result<u32, Error> {
        let [a, b, c] = kids;
        match n.op {
            OpCode::Const | OpCode::Sym | OpCode::ArrSym => Err(Error::Contract(
                "a constant or symbol rebuilt as an operation".into(),
            )),
            OpCode::Zext => self.c_zext(a, n.width),
            OpCode::Sext => self.c_sext(a, n.width),
            OpCode::Extract => self.c_extract(a, n.b as u16, n.width),
            OpCode::Concat => self.c_concat(a, b),
            OpCode::Select => self.c_select(a, b, c),
            OpCode::ArrConst => self.c_array_const(n.b as u16, a),
            OpCode::ArrStore => self.c_array_store(a, b, c),
            OpCode::ArrIte => self.c_array_ite(a, b, c),
            OpCode::ArrSelect => self.c_array_select(a, b),
            OpCode::ArrEq => self.c_array_eq(a, b),
            op if op.as_ext().is_some() => {
                let (arity, k) = op.as_ext().unwrap_or((1, 0));
                self.c_ext_at(n.aux, k, &[a, b, c][..arity])
            }
            op => {
                if let Some(u) = op.as_un() {
                    self.c_un(u, a)
                } else if let Some(bo) = op.as_bin() {
                    self.c_bin(bo, a, b)
                } else if let Some(co) = op.as_cmp() {
                    self.c_cmp(co, a, b)
                } else if let Some(d) = fp {
                    self.c_fp(d, &[a, b, c][..d.kind().arity()])
                } else {
                    unreachable!("every opcode is covered")
                }
            }
        }
    }

    /// Copies `roots` of the context `src` into this one: `roots[i]` of the result is equal to
    /// `roots[i]` of `src`. Nodes are rebuilt through the constructors, so the copies are in
    /// this context's canonical form and share whatever it already holds. Symbols keep their
    /// keys (a key this context has at another width is an error); an extension operation must
    /// be in this context's registry at the position it has in `src`'s (as
    /// [`extend_registry`](Context::extend_registry) keeps it).
    pub fn import(&mut self, src: &Context, roots: &[Expr]) -> Result<Vec<Expr>, Error> {
        self.import_mapped(src, roots, &[])
    }

    /// [`import`](Self::import) with some nodes of `src` (by index) already mapped to nodes of
    /// this context: they are taken as they are, and so is what only they reach.
    pub(crate) fn import_mapped(
        &mut self,
        src: &Context,
        roots: &[Expr],
        pre: &[(u32, u32)],
    ) -> Result<Vec<Expr>, Error> {
        let ids = src.ids(roots)?;
        let mut map: crate::hash::IdMap<u32, u32> = pre.iter().copied().collect();
        let mut stack: Vec<(u32, bool)> = ids.iter().rev().map(|&i| (i, false)).collect();
        while let Some((i, expanded)) = stack.pop() {
            if map.contains_key(&i) {
                continue;
            }
            let n = src.node(i);
            if !expanded {
                stack.push((i, true));
                let mut todo = [0u32; 3];
                let mut nt = 0usize;
                for c in n.children() {
                    if !map.contains_key(&c) {
                        todo[nt] = c;
                        nt += 1;
                    }
                }
                for &c in todo[..nt].iter().rev() {
                    stack.push((c, false));
                }
                continue;
            }
            let mut kids = [0u32; 3];
            for (k, c) in n.children().enumerate() {
                kids[k] = map[&c];
            }
            let j = self.import_node(src, i, kids)?;
            map.insert(i, j);
        }
        Ok(ids.iter().map(|i| self.handle(map[i])).collect())
    }

    /// Node `i` of the context `src` over the copies `kids` of its operands in this one, as
    /// [`import`](Self::import) copies it (a constant by its value, a symbol by its key with
    /// what the host declared of it).
    pub(crate) fn import_node(
        &mut self,
        src: &Context,
        i: u32,
        kids: [u32; 3],
    ) -> Result<u32, Error> {
        let n = src.node(i);
        match n.op {
            OpCode::Const => {
                let v = src
                    .const_val(i)
                    .ok_or_else(|| Error::Contract("a constant without a value".into()))?;
                self.mk_const(&v)
            }
            OpCode::Sym => {
                let e = &src.symbols.entries[n.a as usize];
                let s = self.symbol(e.key.clone(), e.width)?;
                // With what the host declared of it: results from `src` may rely on it.
                if let Some(k) = e.known {
                    match self.declared_known(s)? {
                        None => self.declare_known(s, k)?,
                        Some(have) if have == k => {}
                        Some(_) => {
                            return Err(Error::Unsupported(format!(
                                "symbol {} has other declared known bits in this context",
                                e.key
                            )));
                        }
                    }
                }
                self.id(s)
            }
            OpCode::ArrSym => {
                let e = &src.arr_symbols.entries[n.a as usize];
                let a = self.array_symbol(e.key.clone(), e.index_width, e.elem_width)?;
                self.array_id(a)
            }
            op => {
                if op.as_ext().is_some() {
                    self.same_ext_op(src, n.aux)?;
                }
                self.rebuild_node(n, src.fp_desc(i), kids)
            }
        }
    }

    /// Whether the extension operation at registry position `index` of `src` is at the same
    /// position here (same name, revision and traits).
    fn same_ext_op(&self, src: &Context, index: u8) -> Result<(), Error> {
        let theirs = src.registry.as_deref().and_then(|r| r.op_at(index));
        let ours = self.registry.as_deref().and_then(|r| r.op_at(index));
        match (theirs, ours) {
            (Some(p), Some(o))
                if p.name() == o.name()
                    && p.revision() == o.revision()
                    && p.traits() == o.traits() =>
            {
                Ok(())
            }
            (Some(p), _) => Err(Error::Unsupported(format!(
                "the extension operation {} is not in this context's registry at its position",
                p.name()
            ))),
            (None, _) => Err(Error::Contract(
                "an extension node without its operation".into(),
            )),
        }
    }

    // ----- public builder -------------------------------------------------------------------

    /// Every output of the extension call `op(args)` (1 to 3 arguments), in order. Needs a
    /// context built with a registry holding `op`
    /// ([`with_registry`](Context::with_registry)); outputs of calls on constants are
    /// constants. Construction checks one signature and evaluates constant inputs once
    /// for the whole tuple.
    pub fn ext(&mut self, op: ExtId, args: &[Expr]) -> Result<Vec<Expr>, Error> {
        let ids = self.ids(args)?;
        let (reg, sig) = self.ext_sig(op, &ids)?;
        let call = self.prepare_ext(&reg, op, &sig, &ids)?;
        sig.outputs()
            .enumerate()
            .map(|(k, (_, w))| self.ext_projection(&call, k, w).map(|i| self.handle(i)))
            .collect()
    }

    /// Output `k` of the extension call `op(args)`.
    pub fn ext_output(&mut self, op: ExtId, k: usize, args: &[Expr]) -> Result<Expr, Error> {
        let ids = self.ids(args)?;
        let i = self.c_ext(op, k, &ids)?;
        Ok(self.handle(i))
    }

    /// A constant.
    pub fn constant(&mut self, v: &BitVec) -> Result<Expr, Error> {
        let i = self.mk_const(v)?;
        Ok(self.handle(i))
    }

    /// The constant `v`, which must fit in `width` bits.
    pub fn constant_u64(&mut self, width: Width, v: u64) -> Result<Expr, Error> {
        let w = width.bits();
        if w <= 64 && (w == 64 || v >> w == 0) {
            let i = self.mk_const_u64(w, v)?;
            return Ok(self.handle(i));
        }
        self.constant(&BitVec::from_u64(width, v)?)
    }

    /// The constant `v`, which must fit in `width` bits.
    pub fn constant_u128(&mut self, width: Width, v: u128) -> Result<Expr, Error> {
        self.constant(&BitVec::from_u128(width, v)?)
    }

    /// The constant `v`, which must be representable as a signed `width`-bit value.
    pub fn constant_i128(&mut self, width: Width, v: i128) -> Result<Expr, Error> {
        self.constant(&BitVec::from_i128(width, v)?)
    }

    /// Zero.
    pub fn zero(&mut self, width: Width) -> Result<Expr, Error> {
        self.constant(&BitVec::zero(width))
    }

    /// One.
    pub fn one(&mut self, width: Width) -> Result<Expr, Error> {
        self.constant(&BitVec::one(width))
    }

    /// All ones.
    pub fn ones(&mut self, width: Width) -> Result<Expr, Error> {
        self.constant(&BitVec::ones(width))
    }

    /// A 1-bit constant.
    pub fn bool(&mut self, b: bool) -> Result<Expr, Error> {
        self.constant(&BitVec::from_bool(b))
    }

    /// A unary operator.
    pub fn un(&mut self, op: UnOp, a: Expr) -> Result<Expr, Error> {
        let a = self.id(a)?;
        let i = self.c_un(op, a)?;
        Ok(self.handle(i))
    }

    /// A binary operator; the operands must have the same width.
    pub fn bin(&mut self, op: BinOp, a: Expr, b: Expr) -> Result<Expr, Error> {
        let (a, b) = (self.id(a)?, self.id(b)?);
        let i = self.c_bin(op, a, b)?;
        Ok(self.handle(i))
    }

    /// A comparison (1-bit result); the operands must have the same width.
    pub fn cmp(&mut self, op: impl Into<CmpOpExt>, a: Expr, b: Expr) -> Result<Expr, Error> {
        let (a, b) = (self.id(a)?, self.id(b)?);
        let (op, swap) = op.into().canonical();
        let (a, b) = if swap { (b, a) } else { (a, b) };
        let i = self.c_cmp(op, a, b)?;
        Ok(self.handle(i))
    }

    /// Zero extension to `to` (at least the operand's width; equal width is the identity).
    pub fn zext(&mut self, a: Expr, to: Width) -> Result<Expr, Error> {
        let a = self.id(a)?;
        let i = self.c_zext(a, to.bits())?;
        Ok(self.handle(i))
    }

    /// Sign extension to `to` (at least the operand's width; equal width is the identity).
    pub fn sext(&mut self, a: Expr, to: Width) -> Result<Expr, Error> {
        let a = self.id(a)?;
        let i = self.c_sext(a, to.bits())?;
        Ok(self.handle(i))
    }

    /// The low `to` bits.
    pub fn trunc(&mut self, a: Expr, to: Width) -> Result<Expr, Error> {
        self.extract(a, 0, to)
    }

    /// Bits `[lo, lo + len)`.
    pub fn extract(&mut self, a: Expr, lo: u16, len: Width) -> Result<Expr, Error> {
        let a = self.id(a)?;
        let i = self.c_extract(a, lo, len.bits())?;
        Ok(self.handle(i))
    }

    /// `hi` in the high bits, `lo` in the low bits.
    pub fn concat(&mut self, hi: Expr, lo: Expr) -> Result<Expr, Error> {
        let (h, l) = (self.id(hi)?, self.id(lo)?);
        let i = self.c_concat(h, l)?;
        Ok(self.handle(i))
    }

    /// `cond ? then : els`; the condition must be 1 bit wide.
    pub fn select(&mut self, cond: Expr, then: Expr, els: Expr) -> Result<Expr, Error> {
        let (c, t, f) = (self.id(cond)?, self.id(then)?, self.id(els)?);
        let i = self.c_select(c, t, f)?;
        Ok(self.handle(i))
    }
}

macro_rules! unary_shorthands {
    ($($(#[$doc:meta])* $name:ident => $op:ident;)*) => {
        impl Context {
            $($(#[$doc])* pub fn $name(&mut self, a: Expr) -> Result<Expr, Error> {
                self.un(UnOp::$op, a)
            })*
        }
    };
}

macro_rules! binary_shorthands {
    ($($(#[$doc:meta])* $name:ident => $op:ident;)*) => {
        impl Context {
            $($(#[$doc])* pub fn $name(&mut self, a: Expr, b: Expr) -> Result<Expr, Error> {
                self.bin(BinOp::$op, a, b)
            })*
        }
    };
}

macro_rules! compare_shorthands {
    ($($(#[$doc:meta])* $name:ident => $op:ident;)*) => {
        impl Context {
            $($(#[$doc])* pub fn $name(&mut self, a: Expr, b: Expr) -> Result<Expr, Error> {
                self.cmp(CmpOpExt::$op, a, b)
            })*
        }
    };
}

unary_shorthands! {
    /// Bitwise complement.
    not => Not;
    /// Two's-complement negation.
    neg => Neg;
    /// Number of set bits.
    popcnt => Popcnt;
    /// Leading zeros (`clz(0) = W`).
    clz => Clz;
    /// Trailing zeros (`ctz(0) = W`).
    ctz => Ctz;
    /// Byte reversal (`W % 8 == 0`).
    bswap => Bswap;
    /// Bit reversal.
    bitrev => BitRev;
}

binary_shorthands! {
    /// Addition.
    add => Add;
    /// Subtraction.
    sub => Sub;
    /// Multiplication.
    mul => Mul;
    /// High half of the unsigned double-width product.
    umulhi => UMulHi;
    /// High half of the signed double-width product.
    smulhi => SMulHi;
    /// Unsigned division (`udiv(x, 0) = ones`).
    udiv => UDiv;
    /// Unsigned remainder (`urem(x, 0) = x`).
    urem => URem;
    /// Signed division (`bvsdiv`).
    sdiv => SDiv;
    /// Signed remainder (`bvsrem`).
    srem => SRem;
    /// Bitwise and.
    and => And;
    /// Bitwise or.
    or => Or;
    /// Bitwise exclusive or.
    xor => Xor;
    /// Left shift (a count `>= W` gives 0).
    shl => Shl;
    /// Logical right shift (a count `>= W` gives 0).
    lshr => LShr;
    /// Arithmetic right shift (a count `>= W` gives the sign fill).
    ashr => AShr;
    /// Rotate left by `count mod W`.
    rotl => RotL;
    /// Rotate right by `count mod W`.
    rotr => RotR;
    /// Parallel bit deposit.
    pdep => Pdep;
    /// Parallel bit extract.
    pext => Pext;
}

compare_shorthands! {
    /// `a == b`.
    eq => Eq;
    /// `a != b`.
    ne => Ne;
    /// Unsigned `a < b`.
    ult => Ult;
    /// Unsigned `a <= b`.
    ule => Ule;
    /// Unsigned `a > b`.
    ugt => Ugt;
    /// Unsigned `a >= b`.
    uge => Uge;
    /// Signed `a < b`.
    slt => Slt;
    /// Signed `a <= b`.
    sle => Sle;
    /// Signed `a > b`.
    sgt => Sgt;
    /// Signed `a >= b`.
    sge => Sge;
}

/// Derived constructors: they build existing node kinds.
impl Context {
    /// Unsigned minimum.
    pub fn umin(&mut self, a: Expr, b: Expr) -> Result<Expr, Error> {
        let c = self.ult(a, b)?;
        self.select(c, a, b)
    }

    /// Unsigned maximum.
    pub fn umax(&mut self, a: Expr, b: Expr) -> Result<Expr, Error> {
        let c = self.ult(a, b)?;
        self.select(c, b, a)
    }

    /// Signed minimum.
    pub fn smin(&mut self, a: Expr, b: Expr) -> Result<Expr, Error> {
        let c = self.slt(a, b)?;
        self.select(c, a, b)
    }

    /// Signed maximum.
    pub fn smax(&mut self, a: Expr, b: Expr) -> Result<Expr, Error> {
        let c = self.slt(a, b)?;
        self.select(c, b, a)
    }

    /// `a & ~b`.
    pub fn andn(&mut self, a: Expr, b: Expr) -> Result<Expr, Error> {
        let nb = self.not(b)?;
        self.and(a, nb)
    }

    /// `a | ~b`.
    pub fn orn(&mut self, a: Expr, b: Expr) -> Result<Expr, Error> {
        let nb = self.not(b)?;
        self.or(a, nb)
    }

    /// `~(a ^ b)`.
    pub fn xnor(&mut self, a: Expr, b: Expr) -> Result<Expr, Error> {
        let x = self.xor(a, b)?;
        self.not(x)
    }

    /// Bit `i` as a 1-bit value.
    pub fn bit(&mut self, a: Expr, i: u16) -> Result<Expr, Error> {
        self.extract(a, i, Width::W1)
    }

    /// Absolute value (`abs(smin) = smin`).
    pub fn abs(&mut self, a: Expr) -> Result<Expr, Error> {
        let w = self.width(a)?;
        let z = self.zero(w)?;
        let negative = self.slt(a, z)?;
        let n = self.neg(a)?;
        self.select(negative, n, a)
    }

    /// The carry out of `a + b` (1 bit).
    pub fn add_carry(&mut self, a: Expr, b: Expr) -> Result<Expr, Error> {
        let s = self.add(a, b)?;
        self.ult(s, a)
    }

    /// The borrow out of `a - b` (1 bit).
    pub fn sub_borrow(&mut self, a: Expr, b: Expr) -> Result<Expr, Error> {
        self.ult(a, b)
    }

    /// Signed overflow of `a + b` (1 bit).
    pub fn sadd_overflow(&mut self, a: Expr, b: Expr) -> Result<Expr, Error> {
        let s = self.add(a, b)?;
        let x = self.xor(s, a)?;
        let y = self.xor(s, b)?;
        let t = self.and(x, y)?;
        let z = self.zero(self.width(a)?)?;
        self.slt(t, z)
    }

    /// Signed overflow of `a - b` (1 bit).
    pub fn ssub_overflow(&mut self, a: Expr, b: Expr) -> Result<Expr, Error> {
        let d = self.sub(a, b)?;
        let x = self.xor(a, b)?;
        let y = self.xor(a, d)?;
        let t = self.and(x, y)?;
        let z = self.zero(self.width(a)?)?;
        self.slt(t, z)
    }

    /// `a + b` clamped to the unsigned range: all ones when the sum carries out.
    pub fn add_sat_u(&mut self, a: Expr, b: Expr) -> Result<Expr, Error> {
        let s = self.add(a, b)?;
        let c = self.add_carry(a, b)?;
        let ones = self.ones(self.width(a)?)?;
        self.select(c, ones, s)
    }

    /// `a - b` clamped to the unsigned range: 0 when `b` exceeds `a`.
    pub fn sub_sat_u(&mut self, a: Expr, b: Expr) -> Result<Expr, Error> {
        let d = self.sub(a, b)?;
        let borrow = self.ult(a, b)?;
        let zero = self.zero(self.width(a)?)?;
        self.select(borrow, zero, d)
    }

    /// `a + b` clamped to the signed range: the signed minimum or maximum on overflow.
    pub fn add_sat_s(&mut self, a: Expr, b: Expr) -> Result<Expr, Error> {
        let s = self.add(a, b)?;
        let o = self.sadd_overflow(a, b)?;
        // Addition overflows only when both operands have the sign of `a`.
        let limit = self.signed_limit(a)?;
        self.select(o, limit, s)
    }

    /// `a - b` clamped to the signed range: the signed minimum or maximum on overflow.
    pub fn sub_sat_s(&mut self, a: Expr, b: Expr) -> Result<Expr, Error> {
        let d = self.sub(a, b)?;
        let o = self.ssub_overflow(a, b)?;
        // Subtraction overflows only in the direction of `a`'s sign.
        let limit = self.signed_limit(a)?;
        self.select(o, limit, d)
    }

    /// The signed minimum if `a` is negative, else the signed maximum.
    fn signed_limit(&mut self, a: Expr) -> Result<Expr, Error> {
        let w = self.width(a)?;
        let zero = self.zero(w)?;
        let neg = self.slt(a, zero)?;
        let min = self.constant(&BitVec::smin(w))?;
        let max = self.constant(&BitVec::smax(w))?;
        self.select(neg, min, max)
    }

    /// The full `2W`-bit unsigned product (`2W <= 512`).
    pub fn mul_wide_u(&mut self, a: Expr, b: Expr) -> Result<Expr, Error> {
        let hi = self.umulhi(a, b)?;
        let lo = self.mul(a, b)?;
        self.concat(hi, lo)
    }

    /// The full `2W`-bit signed product (`2W <= 512`).
    pub fn mul_wide_s(&mut self, a: Expr, b: Expr) -> Result<Expr, Error> {
        let hi = self.smulhi(a, b)?;
        let lo = self.mul(a, b)?;
        self.concat(hi, lo)
    }

    // ----- arrays (QF_ABV) ------------------------------------------------------------------

    /// A constant array `(Array (_ BitVec index) (_ BitVec E))` mapping every index to `value`.
    pub fn array_const(&mut self, index: Width, value: Expr) -> Result<super::ArrayExpr, Error> {
        let v = self.id(value)?;
        if self.node(v).op.is_array_sort() {
            return Err(Error::Unsupported(
                "array element value must be a bit-vector".into(),
            ));
        }
        let id = self.c_array_const(index.bits(), v)?;
        Ok(self.array_handle(id))
    }

    /// Functional array update `store(base, index, value)`.
    pub fn array_store(
        &mut self,
        base: super::ArrayExpr,
        index: Expr,
        value: Expr,
    ) -> Result<super::ArrayExpr, Error> {
        let b = self.array_id(base)?;
        let i = self.id(index)?;
        let v = self.id(value)?;
        if self.node(i).op.is_array_sort() || self.node(v).op.is_array_sort() {
            return Err(Error::Unsupported(
                "array store index and value must be bit-vectors".into(),
            ));
        }
        let (idx_w, elem_w) = self
            .array_sort_of(b)
            .ok_or_else(|| Error::Contract("array node without array sort".into()))?;
        if self.wid(i) != idx_w.bits() {
            return Err(WidthError::Mismatch {
                left: idx_w.bits(),
                right: self.wid(i),
            }
            .into());
        }
        if self.wid(v) != elem_w.bits() {
            return Err(WidthError::Mismatch {
                left: elem_w.bits(),
                right: self.wid(v),
            }
            .into());
        }
        let id = self.c_array_store(b, i, v)?;
        Ok(self.array_handle(id))
    }

    /// Conditional array selection `cond ? then_arr : else_arr` with 1-bit `cond`.
    pub fn array_ite(
        &mut self,
        cond: Expr,
        then_arr: super::ArrayExpr,
        else_arr: super::ArrayExpr,
    ) -> Result<super::ArrayExpr, Error> {
        let c = self.id(cond)?;
        let t = self.array_id(then_arr)?;
        let e = self.array_id(else_arr)?;
        if self.node(c).op.is_array_sort() {
            return Err(Error::Unsupported(
                "condition must be a 1-bit vector".into(),
            ));
        }
        if self.wid(c) != 1 {
            return Err(WidthError::Mismatch {
                left: 1,
                right: self.wid(c),
            }
            .into());
        }
        let (ti, te) = self
            .array_sort_of(t)
            .ok_or_else(|| Error::Contract("array node without array sort".into()))?;
        let (ei, ee) = self
            .array_sort_of(e)
            .ok_or_else(|| Error::Contract("array node without array sort".into()))?;
        if ti != ei {
            return Err(WidthError::Mismatch {
                left: ti.bits(),
                right: ei.bits(),
            }
            .into());
        }
        if te != ee {
            return Err(WidthError::Mismatch {
                left: te.bits(),
                right: ee.bits(),
            }
            .into());
        }
        let id = self.c_array_ite(c, t, e)?;
        Ok(self.array_handle(id))
    }

    /// Array read `select(array, index)`, returning a bit-vector of the array's element width.
    pub fn array_select(&mut self, array: super::ArrayExpr, index: Expr) -> Result<Expr, Error> {
        let a = self.array_id(array)?;
        let i = self.id(index)?;
        if self.node(i).op.is_array_sort() {
            return Err(Error::Unsupported(
                "array index must be a bit-vector".into(),
            ));
        }
        let (idx_w, _) = self
            .array_sort_of(a)
            .ok_or_else(|| Error::Contract("array node without array sort".into()))?;
        if self.wid(i) != idx_w.bits() {
            return Err(WidthError::Mismatch {
                left: idx_w.bits(),
                right: self.wid(i),
            }
            .into());
        }
        let id = self.c_array_select(a, i)?;
        Ok(self.handle(id))
    }

    /// Extensional array equality `a == b`, returning a 1-bit expression.
    pub fn array_eq(&mut self, a: super::ArrayExpr, b: super::ArrayExpr) -> Result<Expr, Error> {
        let ia = self.array_id(a)?;
        let ib = self.array_id(b)?;
        let (ai, ae) = self
            .array_sort_of(ia)
            .ok_or_else(|| Error::Contract("array node without array sort".into()))?;
        let (bi, be) = self
            .array_sort_of(ib)
            .ok_or_else(|| Error::Contract("array node without array sort".into()))?;
        if ai != bi {
            return Err(WidthError::Mismatch {
                left: ai.bits(),
                right: bi.bits(),
            }
            .into());
        }
        if ae != be {
            return Err(WidthError::Mismatch {
                left: ae.bits(),
                right: be.bits(),
            }
            .into());
        }
        let id = self.c_array_eq(ia, ib)?;
        Ok(self.handle(id))
    }

    pub(crate) fn c_array_const(&mut self, idx_w: u16, val: u32) -> Result<u32, Error> {
        let elem_w = self.wid(val);
        self.mk(Node::new(
            OpCode::ArrConst,
            elem_w,
            val,
            u32::from(idx_w),
            0,
        ))
    }

    /// XOR as a word operation or its common two-level AND-inverter
    /// form, !(x & y) & !(!x & !y). Check both pairings exactly.
    fn xor_inputs(&self, id: u32) -> Option<(u32, u32)> {
        let n = self.node(id);
        if n.op == OpCode::Xor {
            return Some((n.a, n.b));
        }
        if n.op != OpCode::And {
            return None;
        }
        let nand = |id| {
            let outer = self.node(id);
            if outer.op != OpCode::Not {
                return None;
            }
            let inner = self.node(outer.a);
            (inner.op == OpCode::And).then_some((inner.a, inner.b))
        };
        let (a, b) = (nand(n.a)?, nand(n.b)?);
        for ((x, y), (i, j)) in [(a, b), (b, a)] {
            let (u, v) = (self.node(i), self.node(j));
            if u.op == OpCode::Not
                && v.op == OpCode::Not
                && ((u.a, v.a) == (x, y) || (v.a, u.a) == (x, y))
            {
                return Some((x, y));
            }
        }
        None
    }

    /// Cancel a repeated XOR before storing the value. Subsequent
    /// reads of this cell then refer to the original word directly.
    fn unmasked_value(&self, value: u32) -> Option<u32> {
        let (a, b) = self.xor_inputs(value)?;
        for (pair, mask) in [(a, b), (b, a)] {
            if let Some((x, y)) = self.xor_inputs(pair) {
                if mask == x {
                    return Some(y);
                }
                if mask == y {
                    return Some(x);
                }
            }
        }
        None
    }

    pub(crate) fn c_array_store(
        &mut self,
        mut base: u32,
        idx: u32,
        val: u32,
    ) -> Result<u32, Error> {
        let val = self.unmasked_value(val).unwrap_or(val);
        // The last write to i hides an earlier one even across a write
        // to j. This holds whether i and j alias or not. Only rebuild if
        // the shortened prefix is available without allocating a node.
        let prev = self.node(base);
        if prev.op == OpCode::ArrStore && prev.b != idx {
            let old = self.node(prev.a);
            if old.op == OpCode::ArrStore
                && old.b == idx
                && let Some(prefix) = self.find(&Node { a: old.a, ..prev })
            {
                base = prefix;
            }
        }
        // Redundant same-index overwrite: `store(store(a, i, _), i, v) => store(a, i, v)`.
        while self.node(base).op == OpCode::ArrStore && self.node(base).b == idx {
            base = self.node(base).a;
        }
        // No-op store on a constant array of the same value.
        let bn = self.node(base);
        if bn.op == OpCode::ArrConst && bn.a == val {
            return Ok(base);
        }
        // No-op store of own read: `store(a, i, select(a, i)) => a`.
        let vn = self.node(val);
        if vn.op == OpCode::ArrSelect && vn.a == base && vn.b == idx {
            return Ok(base);
        }
        let elem_w = self.wid(val);
        self.mk(Node::new(OpCode::ArrStore, elem_w, base, idx, val))
    }

    pub(crate) fn c_array_ite(
        &mut self,
        mut cond: u32,
        mut t: u32,
        mut e: u32,
    ) -> Result<u32, Error> {
        if let Some(c) = self.const_val(cond) {
            return Ok(if !c.is_zero() { t } else { e });
        }
        if t == e {
            return Ok(t);
        }
        if self.node(cond).op == OpCode::Not {
            cond = self.node(cond).a;
            core::mem::swap(&mut t, &mut e);
        }
        let elem_w = self.wid(t);
        self.mk(Node::new(OpCode::ArrIte, elem_w, cond, t, e))
    }

    /// A fully initialized small table can be an affine function of
    /// the index bits over the element's modular arithmetic. Derive the
    /// bias and weights from zero and the unit vectors, then check every
    /// cell before removing the array dependency.
    fn table_weights(&self, mut arr: u32, bits: u16) -> Option<(BitVec, Vec<BitVec>)> {
        if bits > 8 || self.node(arr).op != OpCode::ArrStore {
            return None;
        }
        let count = 1usize << bits;
        if self.meta[arr as usize].height < count as u32
            || self.small_const(self.node(arr).b).is_none()
            || self.len().saturating_add(5 * usize::from(bits) + 2) > self.config.max_nodes as usize
        {
            return None;
        }
        let mut cells = vec![None; count];
        let mut missing = count;
        // Newest write wins. A symbolic index can alias any remaining
        // cell, so stop there. Limit the search through shadowed writes.
        for _ in 0..2 * count {
            let n = self.node(arr);
            if n.op != OpCode::ArrStore {
                return None;
            }
            let at = self.small_const(n.b)? as usize;
            if cells[at].is_none() {
                cells[at] = Some(self.const_val(n.c)?);
                missing -= 1;
                if missing == 0 {
                    break;
                }
            }
            arr = n.a;
        }
        if missing != 0 {
            return None;
        }
        let bias = cells[0]?;
        let mut weights = Vec::with_capacity(bits.into());
        for i in 0..bits {
            weights.push(BitVec::bin_unchecked(BinOp::Sub, &cells[1 << i]?, &bias));
        }
        // Clearing the lowest set bit gives a smaller, already checked
        // index. This recurrence proves the formula by induction.
        for i in 1..count {
            let w = &weights[i.trailing_zeros() as usize];
            if cells[i]? != BitVec::bin_unchecked(BinOp::Add, &cells[i & (i - 1)]?, w) {
                return None;
            }
        }
        Some((bias, weights))
    }

    pub(crate) fn c_array_select(&mut self, mut arr: u32, idx: u32) -> Result<u32, Error> {
        let mut read_address = None;
        let mut uncertain_store = None;
        let mut remaining = 4096;
        let value = loop {
            if remaining == 0 {
                break None;
            }
            remaining -= 1;
            let n = self.node(arr);
            match n.op {
                OpCode::ArrConst => break Some(n.a),
                OpCode::ArrStore => {
                    if n.b == idx {
                        break Some(n.c);
                    }
                    let (base, offset) = match read_address {
                        Some(address) => address,
                        None => {
                            let address = crate::memory::Memory::split_bounded(
                                self,
                                self.handle(idx),
                                ARRAY_OFFSET_STEPS,
                            )?;
                            read_address = Some(address);
                            address
                        }
                    };
                    let (store_base, store_offset) = crate::memory::Memory::split_bounded(
                        self,
                        self.handle(n.b),
                        ARRAY_OFFSET_STEPS,
                    )?;
                    if base == store_base {
                        if offset == store_offset {
                            break Some(n.c);
                        }
                    } else if uncertain_store.is_none() {
                        // Look just beyond one possible alias for a known value. A miss
                        // keeps this store intact and allocates no comparison or mux.
                        uncertain_store = Some(arr);
                        remaining = remaining.min(8);
                    } else {
                        break None;
                    }
                    arr = n.a;
                }
                _ => break None,
            }
        };
        if let Some(value) = value {
            if let Some(store) = uncertain_store {
                let n = self.node(store);
                if n.c != value {
                    let aliases = self.c_cmp(CmpOp::Eq, idx, n.b)?;
                    return self.c_select(aliases, n.c, value);
                }
            }
            return Ok(value);
        }
        let arr = uncertain_store.unwrap_or(arr);
        let elem_w = self.wid(arr);
        if let Some((bias, weights)) = self.table_weights(arr, self.wid(idx)) {
            let mut sum = self.mk_const(&bias)?;
            for (i, weight) in weights.iter().enumerate() {
                if weight.is_zero() {
                    continue;
                }
                let bit = self.c_extract(idx, i as u16, 1)?;
                let addend = if *weight == BitVec::one(weight.width()) {
                    self.c_zext(bit, elem_w)?
                } else {
                    let term = self.mk_const(weight)?;
                    let zero = self.c_zero(elem_w)?;
                    self.c_select(bit, term, zero)?
                };
                sum = self.c_bin(BinOp::Add, sum, addend)?;
            }
            return Ok(sum);
        }
        self.mk(Node::new(OpCode::ArrSelect, elem_w, arr, idx, 0))
    }

    pub(crate) fn c_array_eq(&mut self, mut a: u32, mut b: u32) -> Result<u32, Error> {
        if a == b {
            return self.mk_const_u64(1, 1);
        }
        let (na, nb) = (self.node(a), self.node(b));
        // A single update can differ from its own base only at its written index.
        for (store, base) in [(na, b), (nb, a)] {
            if store.op == OpCode::ArrStore && store.a == base {
                let previous = self.c_array_select(base, store.b)?;
                return self.c_cmp(CmpOp::Eq, previous, store.c);
            }
        }
        if na.op == OpCode::ArrStore
            && nb.op == OpCode::ArrStore
            && na.a == nb.a
            && (na.b == nb.b
                || crate::memory::Memory::split_bounded(
                    self,
                    self.handle(na.b),
                    ARRAY_OFFSET_STEPS,
                )? == crate::memory::Memory::split_bounded(
                    self,
                    self.handle(nb.b),
                    ARRAY_OFFSET_STEPS,
                )?)
        {
            // Every other cell comes from the same base array.
            return self.c_cmp(CmpOp::Eq, na.c, nb.c);
        }
        if na.op == OpCode::ArrConst && nb.op == OpCode::ArrConst {
            // Every BitVec index sort has >= 2 elements, so const(v1) == const(v2) <=> v1 == v2.
            return self.c_cmp(CmpOp::Eq, na.a, nb.a);
        }
        if self.order(a, b) == core::cmp::Ordering::Greater {
            core::mem::swap(&mut a, &mut b);
        }
        self.mk(Node::new(OpCode::ArrEq, 1, a, b, 0))
    }

    /// SMT-LIB / BTOR2 overflow predicates (`bvuaddo`, `bvusubo`, `bvsaddo`, `bvssubo`,
    /// `bvumulo`, `bvsmulo`, `bvsdivo`): whether the exact result is outside the `W`-bit range.
    pub(crate) fn bv_overflow(&mut self, op: &str, a: Expr, b: Expr) -> Result<Expr, Error> {
        let w = self.width(a)?;
        let zero = self.constant(&BitVec::zero(w))?;
        let negative = |cx: &mut Context, e: Expr| cx.cmp(CmpOpExt::Slt, e, zero);
        match op {
            "bvuaddo" | "uaddo" => {
                let sum = self.bin(BinOp::Add, a, b)?;
                self.cmp(CmpOpExt::Ult, sum, a)
            }
            "bvusubo" | "usubo" => self.cmp(CmpOpExt::Ult, a, b),
            "bvsaddo" | "saddo" => {
                let sum = self.bin(BinOp::Add, a, b)?;
                let (x, y) = (self.bin(BinOp::Xor, a, sum)?, self.bin(BinOp::Xor, b, sum)?);
                let both = self.bin(BinOp::And, x, y)?;
                negative(self, both)
            }
            "bvssubo" | "ssubo" => {
                let diff = self.bin(BinOp::Sub, a, b)?;
                let (x, y) = (self.bin(BinOp::Xor, a, b)?, self.bin(BinOp::Xor, a, diff)?);
                let both = self.bin(BinOp::And, x, y)?;
                negative(self, both)
            }
            "bvumulo" | "umulo" => {
                let hi = self.bin(BinOp::UMulHi, a, b)?;
                self.cmp(CmpOpExt::Ne, hi, zero)
            }
            "bvsmulo" | "smulo" => {
                let (hi, lo) = (self.bin(BinOp::SMulHi, a, b)?, self.bin(BinOp::Mul, a, b)?);
                let sign = self.constant(&BitVec::wrapping_from_u64(w, u64::from(w.bits() - 1)))?;
                let ext = self.bin(BinOp::AShr, lo, sign)?;
                self.cmp(CmpOpExt::Ne, hi, ext)
            }
            _ => {
                let (smin, ones) = (
                    self.constant(&BitVec::smin(w))?,
                    self.constant(&BitVec::ones(w))?,
                );
                let (x, y) = (
                    self.cmp(CmpOpExt::Eq, a, smin)?,
                    self.cmp(CmpOpExt::Eq, b, ones)?,
                );
                self.bin(BinOp::And, x, y)
            }
        }
    }

    /// SMT-LIB / BTOR2 `bvsmod`: signed remainder taking the divisor's sign.
    pub(crate) fn bv_smod(&mut self, s: Expr, t: Expr) -> Result<Expr, Error> {
        let w = self.width(s)?;
        let zero = self.zero(w)?;
        let ms = self.cmp(CmpOpExt::Slt, s, zero)?;
        let mt = self.cmp(CmpOpExt::Slt, t, zero)?;
        let ns = self.un(UnOp::Neg, s)?;
        let nt = self.un(UnOp::Neg, t)?;
        let abs_s = self.select(ms, ns, s)?;
        let abs_t = self.select(mt, nt, t)?;
        let u = self.bin(BinOp::URem, abs_s, abs_t)?;
        let nu = self.un(UnOp::Neg, u)?;
        let u_is_0 = self.cmp(CmpOpExt::Eq, u, zero)?;
        let neg_u_plus_t = self.bin(BinOp::Add, nu, t)?;
        let u_plus_t = self.bin(BinOp::Add, u, t)?;
        let if_ms = self.select(mt, nu, neg_u_plus_t)?;
        let if_not_ms = self.select(mt, u_plus_t, u)?;
        let r = self.select(ms, if_ms, if_not_ms)?;
        self.select(u_is_0, u, r)
    }
}

/// Whether the unsigned value of `c` is at least `w`.
fn count_at_least(c: &BitVec, w: u16) -> bool {
    c.to_u64().is_none_or(|v| v >= u64::from(w))
}

/// `c mod w` for a shift or rotate count.
pub(crate) fn count_mod(c: &BitVec, w: u16) -> u64 {
    let mut rem: u128 = 0;
    for &l in c.limbs().iter().rev() {
        rem = ((rem << 64) | u128::from(l)) % u128::from(w);
    }
    rem as u64
}

/// Trap guards for hosts that model faulting division or out-of-range shift counts (bitwright's
/// operators are total). A guard is an ordinary 1-bit expression; on a path that does not fault,
/// assume it false ([`Assumptions::assume_false`](crate::Assumptions::assume_false)).
pub mod traps {
    use super::*;

    /// The divide-by-zero guard of an unsigned division: `b == 0`.
    pub fn udiv(cx: &mut Context, _a: Expr, b: Expr) -> Result<Expr, Error> {
        let z = cx.zero(cx.width(b)?)?;
        cx.eq(b, z)
    }

    /// The trap guard of an unsigned remainder: `b == 0`.
    pub fn urem(cx: &mut Context, a: Expr, b: Expr) -> Result<Expr, Error> {
        udiv(cx, a, b)
    }

    /// The trap guard of a signed division that faults on overflow:
    /// `b == 0 | (a == smin & b == -1)`.
    pub fn sdiv(cx: &mut Context, a: Expr, b: Expr) -> Result<Expr, Error> {
        let w = cx.width(b)?;
        let zero = cx.zero(w)?;
        let by_zero = cx.eq(b, zero)?;
        let smin = cx.constant(&BitVec::smin(w))?;
        let minus_one = cx.ones(w)?;
        let a_min = cx.eq(a, smin)?;
        let b_m1 = cx.eq(b, minus_one)?;
        let overflow = cx.and(a_min, b_m1)?;
        cx.or(by_zero, overflow)
    }

    /// The trap guard of a signed remainder on hosts that fault like signed division.
    pub fn srem(cx: &mut Context, a: Expr, b: Expr) -> Result<Expr, Error> {
        sdiv(cx, a, b)
    }

    /// The guard of a shift by an out-of-range count, for hosts that treat it as a fault or as
    /// undefined (bitwright gives it a value): `count >=u W`.
    pub fn shift(cx: &mut Context, count: Expr) -> Result<Expr, Error> {
        let w = cx.width(count)?;
        let limit = cx.constant(&BitVec::wrapping_from_u64(w, u64::from(w.bits())))?;
        cx.uge(count, limit)
    }

    /// The guard of a rotation by an out-of-range count, for hosts that treat it as a fault or
    /// as undefined (bitwright rotates by `count mod W`): `count >=u W`.
    pub fn rotate(cx: &mut Context, count: Expr) -> Result<Expr, Error> {
        shift(cx, count)
    }
}
