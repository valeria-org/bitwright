//! what a condition fixes, put into the operands it guards.
//!
//! Obfuscated case tables can have the form `(x & 52 == c) & C`, where `C` is an MBA over `x`
//! that is 1 whenever `x & 52 == c`. `C` alone does not simplify (72 nodes to 59);
//! with `x`'s bits under 52 written as `c` it folds to 1. The engine never reads one operand
//! of `a & b` under the other, so the table stays. Wherever `a` is 0, `a & b` is 0 whatever `b`
//! is, so `b` may be read where `a` holds: with every node `a` fixes bits of written with
//! those bits. Likewise the arms of `select(c, t, f)` under `c` and under `!c`, and `t` in
//! `zext(c) · t`.
//!
//! [`push`] writes a root so; the engine asks it again and keeps the answer only when it is
//! smaller than the root's own (see `Runner::strategy`).
//!
//! The noise also hides values behind one condition: `rotl(select(c, 0, k) + k2, 51)` masked
//! down is a constant on either side of `c`, often the same one, but no pass evaluates a node
//! at both values of the condition it depends on. [`cut`] finds every piece of a root whose
//! inputs are only conditions (at most [`MAX_CASES`] of them), evaluates it for each value of
//! those conditions, and writes it as the table of those constants: `select(c, v1, v0)`, or
//! `v` where the cases agree.
//!
//! And a root is often far simpler on one side of a condition than it is as a whole: with a
//! flag that picks between two masked values fixed, one of them is a constant and everything
//! computed from it folds. [`sides_on`] is the root on either side, and [`join`] writes the
//! two sides (once the engine has simplified each) as one expression again, the choice as
//! far down as the sides agree (see `Runner::strategy`).

use crate::expr::{Context, Node, OpCode};
use crate::facts::known::{
    bv_and, bv_lshr, bv_not, bv_or, bv_shl, bv_xor, count_ones, high_mask, leading_zeros, low_mask,
};
use crate::hash::IdMap;
use crate::ops::{BinOp, CmpOp, UnOp};
use crate::{BitVec, Error, Width};

/// Bits of a node a condition fixes across widths `1..=512`: node `x` has bits `mask` equal to
/// `value`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Fact {
    x: u32,
    mask: BitVec,
    value: BitVec,
    /// Whether partial-mask facts (`!mask.is_ones()`) wrap `x` as `(x & ~mask) | value`.
    /// Inequality bounds (`Ult`/`Ule`/`Slt`/`Sle`) use `false` so known bits propagate forward
    /// through consumers without wrapping unmasked uses of `x`.
    wrap: bool,
}

impl Fact {
    fn bit(x: u32, want: bool) -> Self {
        Fact {
            x,
            mask: BitVec::one(Width::W1),
            value: BitVec::from_bool(want),
            wrap: true,
        }
    }

    fn exact(x: u32, mask: BitVec, value: BitVec) -> Self {
        Fact {
            x,
            mask,
            value,
            wrap: true,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum RelOp {
    Equal,
    Xor(BitVec),
    Add(BitVec),
    SubFrom(BitVec),
    Affine { mul: BitVec, add: BitVec },
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum RelFact {
    /// The two operands have no common set bit.
    Disjoint { a: u32, b: u32 },
    /// Every set bit of `subset` is set in `superset`.
    Contained { subset: u32, superset: u32 },
    /// Full-width functional relation `hi == f(lo)` (`lo` is the preferred representative).
    Full { hi: u32, lo: u32, op: RelOp },
    /// Partial-mask congruence `(hi ^ lo) & mask == xor_diff` (`0 < mask < ones`).
    /// Never substitutes unmasked `hi`; only rewrites consumers whose demanded bits on `hi`
    /// lie inside `mask`.
    Slice {
        hi: u32,
        lo: u32,
        mask: BitVec,
        xor_diff: BitVec,
    },
}

#[derive(Clone, Debug, Default)]
struct GuardFacts {
    bits: Vec<Fact>,
    rels: Vec<RelFact>,
    nonzero: Vec<u32>,
    conflict: bool,
}

impl GuardFacts {
    fn is_empty(&self) -> bool {
        !self.conflict && self.bits.is_empty() && self.rels.is_empty() && self.nonzero.is_empty()
    }

    fn extend_from(&mut self, other: &GuardFacts) {
        self.conflict |= other.conflict;
        self.bits.extend_from_slice(&other.bits);
        self.rels.extend_from_slice(&other.rels);
        self.nonzero.extend_from_slice(&other.nonzero);
    }
}

/// Follow short chains of set-bit containment and propagate disjointness down them.
/// Larger guard sets still use all their direct facts.
fn implied_masks<E>(
    rels: &[RelFact],
    visit: &mut impl FnMut() -> Result<(), E>,
) -> Result<Vec<RelFact>, E> {
    const LIMIT: usize = 16;
    let mut extra = Vec::new();
    if !(2..=LIMIT).contains(&rels.len())
        || !rels.iter().any(|r| matches!(r, RelFact::Contained { .. }))
        || rels
            .iter()
            .filter(|r| matches!(r, RelFact::Contained { .. } | RelFact::Disjoint { .. }))
            .nth(1)
            .is_none()
    {
        return Ok(extra);
    }
    let mut i = 0;
    while i < rels.len() + extra.len() {
        for direct in rels {
            visit()?;
            let current = if i < rels.len() {
                &rels[i]
            } else {
                &extra[i - rels.len()]
            };
            let (subset, middle, other) = match (current, direct) {
                (RelFact::Contained { subset, superset }, other) => (*subset, *superset, other),
                (other @ RelFact::Disjoint { .. }, RelFact::Contained { subset, superset }) => {
                    (*subset, *superset, other)
                }
                _ => continue,
            };
            let fact = match other {
                RelFact::Contained {
                    subset: next,
                    superset,
                } if *next == middle && *superset != subset => RelFact::Contained {
                    subset,
                    superset: *superset,
                },
                RelFact::Disjoint { a, b } if middle == *a || middle == *b => {
                    let peer = if middle == *a { *b } else { *a };
                    RelFact::Disjoint {
                        a: subset.min(peer),
                        b: subset.max(peer),
                    }
                }
                _ => continue,
            };
            if !rels.contains(&fact) && !extra.contains(&fact) {
                extra.push(fact);
                if extra.len() == LIMIT {
                    return Ok(extra);
                }
            }
        }
        i += 1;
    }
    Ok(extra)
}

/// Outcome of inspecting `lhs == rhs` for a two-source bit-slice or full-width congruence.
pub(crate) enum SliceCheck {
    None,
    Conflict,
    FullEq(u32, u32),
    Slice {
        hi: u32,
        lo: u32,
        mask: BitVec,
        xor_diff: BitVec,
    },
}

fn orient_pair(cx: &Context, a: u32, b: u32) -> (u32, u32) {
    let key = |id: u32| (cx.node(id).op != OpCode::Sym, cx.meta[id as usize].tree);
    match key(a).cmp(&key(b)).then_with(|| cx.order(a, b)) {
        core::cmp::Ordering::Greater => (b, a),
        _ => (a, b),
    }
}

fn set_range_limbs(limbs: &mut [u64; 8], off: u16, len: u16) {
    if len == 0 {
        return;
    }
    let start = usize::from(off);
    let end = start + usize::from(len);
    let mut pos = start;
    while pos < end {
        let word = pos / 64;
        let bit = pos % 64;
        let chunk = (end - pos).min(64 - bit);
        let m = if chunk == 64 {
            u64::MAX
        } else {
            ((1u64 << chunk) - 1) << bit
        };
        limbs[word] |= m;
        pos += chunk;
    }
}

/// Extracts a 2-variable bit-slice congruence `(hi ^ lo) & mask == xor_diff` (or full-width
/// equality / conflict) from `lhs == rhs` via canonical bit-provenance runs (`1..=512` bits).
pub(crate) fn extract_slice_congruence(cx: &Context, lhs: u32, rhs: u32) -> SliceCheck {
    use super::shuffle::BitRun;
    if lhs == rhs {
        return SliceCheck::None;
    }
    let (Some(rl), Some(rr)) = (
        super::shuffle::bit_runs_of(cx, lhs, 16),
        super::shuffle::bit_runs_of(cx, rhs, 16),
    ) else {
        return SliceCheck::None;
    };
    let run_len = |r: BitRun| match r {
        BitRun::Const { len, .. } | BitRun::Slice { len, .. } => len,
    };
    let split = |r: BitRun, take: u16| -> (BitRun, BitRun) {
        match r {
            BitRun::Const { val, len } => (
                BitRun::Const { val, len: take },
                BitRun::Const {
                    val,
                    len: len - take,
                },
            ),
            BitRun::Slice { src, lo, len, inv } => (
                BitRun::Slice {
                    src,
                    lo,
                    len: take,
                    inv,
                },
                BitRun::Slice {
                    src,
                    lo: lo + take,
                    len: len - take,
                    inv,
                },
            ),
        }
    };

    let (mut il, mut ir) = (0usize, 0usize);
    let (Some(mut cl), Some(mut cr)) = (rl.first().copied(), rr.first().copied()) else {
        return SliceCheck::None;
    };
    let mut pair: Option<(u32, u32)> = None;
    let mut mask_limbs = [0u64; 8];
    let mut xor_limbs = [0u64; 8];
    let mut any_slice = false;

    loop {
        let step = run_len(cl).min(run_len(cr));
        let (hl, next_cl) = split(cl, step);
        let (hr, next_cr) = split(cr, step);
        match (hl, hr) {
            (BitRun::Const { val: vl, .. }, BitRun::Const { val: vr, .. }) => {
                if vl != vr {
                    return SliceCheck::Conflict;
                }
            }
            (
                BitRun::Slice {
                    src: sx,
                    lo: lx,
                    inv: ix,
                    ..
                },
                BitRun::Slice {
                    src: sy,
                    lo: ly,
                    inv: iy,
                    ..
                },
            ) => {
                if sx == sy && lx == ly {
                    if ix != iy {
                        return SliceCheck::Conflict;
                    }
                } else if lx == ly && cx.wid(sx) == cx.wid(sy) {
                    match pair {
                        None => pair = Some((sx, sy)),
                        Some((px, py)) if px == sx && py == sy => {}
                        _ => return SliceCheck::None,
                    }
                    set_range_limbs(&mut mask_limbs, lx, step);
                    if ix ^ iy {
                        set_range_limbs(&mut xor_limbs, lx, step);
                    }
                    any_slice = true;
                } else {
                    return SliceCheck::None;
                }
            }
            _ => return SliceCheck::None,
        }
        cl = if run_len(next_cl) == 0 {
            il += 1;
            if il == rl.len() {
                ir += usize::from(run_len(next_cr) == 0);
                if ir != rr.len() {
                    return SliceCheck::None;
                }
                break;
            }
            rl[il]
        } else {
            next_cl
        };
        cr = if run_len(next_cr) == 0 {
            ir += 1;
            if ir == rr.len() {
                return SliceCheck::None;
            }
            rr[ir]
        } else {
            next_cr
        };
    }

    if !any_slice {
        return SliceCheck::None;
    }
    let Some((sx, sy)) = pair else {
        return SliceCheck::None;
    };
    let w = cx.width_of(sx);
    let mask = BitVec::wrapping_from_limbs(w, &mask_limbs);
    let xor_diff = BitVec::wrapping_from_limbs(w, &xor_limbs);
    let (lo, hi) = orient_pair(cx, sx, sy);
    if mask.is_ones() && xor_diff.is_zero() {
        return SliceCheck::FullEq(lo, hi);
    }
    SliceCheck::Slice {
        hi,
        lo,
        mask,
        xor_diff,
    }
}

/// Exact modular inverse of an odd `BitVec` across `1..=512` bits via Newton-Raphson.
fn odd_inv(a: &BitVec) -> BitVec {
    let w = a.width();
    let two = BitVec::wrapping_from_u64(w, 2);
    let mut inv = *a;
    for _ in 0..8 {
        let prod = BitVec::bin_unchecked(BinOp::Mul, a, &inv);
        let factor = BitVec::bin_unchecked(BinOp::Sub, &two, &prod);
        inv = BitVec::bin_unchecked(BinOp::Mul, &inv, &factor);
    }
    inv
}

/// Unwrap full-width odd-affine/complement wrappers around a single variable:
/// `orig == base * scale + bias (mod 2^W)` with `scale` odd.
fn peel_affine_side(cx: &Context, mut id: u32) -> (u32, BitVec, BitVec) {
    let w = cx.width_of(id);
    let mut scale = BitVec::one(w);
    let mut bias = BitVec::zero(w);
    for _ in 0..6 {
        if cx.is_const(id) {
            break;
        }
        let n = cx.node(id);
        match n.op {
            OpCode::Add => match (cx.const_val(n.a), cx.const_val(n.b)) {
                (None, Some(k)) => {
                    let ks = BitVec::bin_unchecked(BinOp::Mul, &k, &scale);
                    bias = BitVec::bin_unchecked(BinOp::Add, &bias, &ks);
                    id = n.a;
                }
                (Some(k), None) => {
                    let ks = BitVec::bin_unchecked(BinOp::Mul, &k, &scale);
                    bias = BitVec::bin_unchecked(BinOp::Add, &bias, &ks);
                    id = n.b;
                }
                _ => break,
            },
            OpCode::Sub => match (cx.const_val(n.a), cx.const_val(n.b)) {
                (None, Some(k)) => {
                    let ks = BitVec::bin_unchecked(BinOp::Mul, &k, &scale);
                    bias = BitVec::bin_unchecked(BinOp::Sub, &bias, &ks);
                    id = n.a;
                }
                (Some(k), None) => {
                    let ks = BitVec::bin_unchecked(BinOp::Mul, &k, &scale);
                    bias = BitVec::bin_unchecked(BinOp::Add, &bias, &ks);
                    scale = BitVec::un_unchecked(UnOp::Neg, &scale);
                    id = n.b;
                }
                _ => break,
            },
            OpCode::Neg => {
                scale = BitVec::un_unchecked(UnOp::Neg, &scale);
                id = n.a;
            }
            OpCode::Not => {
                // `~u == -1 - u => (-1 - u) * scale + bias = u * (-scale) + (bias - scale)`
                bias = BitVec::bin_unchecked(BinOp::Sub, &bias, &scale);
                scale = BitVec::un_unchecked(UnOp::Neg, &scale);
                id = n.a;
            }
            OpCode::Mul => match (cx.const_val(n.a), cx.const_val(n.b)) {
                (None, Some(k)) if k.bit(0) == Some(true) => {
                    scale = BitVec::bin_unchecked(BinOp::Mul, &scale, &k);
                    id = n.a;
                }
                (Some(k), None) if k.bit(0) == Some(true) => {
                    scale = BitVec::bin_unchecked(BinOp::Mul, &scale, &k);
                    id = n.b;
                }
                _ => break,
            },
            _ => break,
        }
    }
    (id, scale, bias)
}

fn solve_affine_eq(
    cx: &Context,
    (bx, sx, ox): (u32, BitVec, BitVec),
    (by, sy, oy): (u32, BitVec, BitVec),
    out: &mut GuardFacts,
) {
    if cx.is_const(bx) || cx.is_const(by) {
        return;
    }
    if bx == by {
        let ds = BitVec::bin_unchecked(BinOp::Sub, &sx, &sy);
        let doff = BitVec::bin_unchecked(BinOp::Sub, &oy, &ox);
        if ds.is_zero() {
            if !doff.is_zero() {
                out.conflict = true;
            }
        } else {
            let tz_s = crate::facts::known::trailing_zeros(&ds);
            if !doff.is_zero() && crate::facts::known::trailing_zeros(&doff) < tz_s {
                out.conflict = true;
            } else if tz_s == 0 {
                let w = ds.width();
                let val = BitVec::bin_unchecked(BinOp::Mul, &doff, &odd_inv(&ds));
                masked(cx, bx, BitVec::ones(w), val, out, 1);
            }
        }
        return;
    }
    let (lo, hi) = orient_pair(cx, bx, by);
    let (s_lo, o_lo, s_hi, o_hi) = if lo == bx {
        (sx, ox, sy, oy)
    } else {
        (sy, oy, sx, ox)
    };
    let inv_hi = odd_inv(&s_hi);
    let mul = BitVec::bin_unchecked(BinOp::Mul, &s_lo, &inv_hi);
    let diff = BitVec::bin_unchecked(BinOp::Sub, &o_lo, &o_hi);
    let add = BitVec::bin_unchecked(BinOp::Mul, &diff, &inv_hi);
    let op = if mul == BitVec::one(mul.width()) {
        if add.is_zero() {
            RelOp::Equal
        } else {
            RelOp::Add(add)
        }
    } else if mul.width().bits() > 1 && mul.is_ones() {
        RelOp::SubFrom(add)
    } else {
        RelOp::Affine { mul, add }
    };
    out.rels.push(RelFact::Full { hi, lo, op });
}

/// The most conditions [`push`] reads facts from in one root.
const MAX_SITES: usize = 512;

/// What 1-bit node `c` being `want` fixes across widths `1..=512`, added to `out`.
fn fixes(cx: &Context, c: u32, want: bool, out: &mut GuardFacts, depth: u32) {
    fixes_with(cx, c, want, out, depth, &mut || {
        Ok::<_, core::convert::Infallible>(())
    })
    .unwrap();
}

fn fixes_with<E>(
    cx: &Context,
    c: u32,
    want: bool,
    out: &mut GuardFacts,
    depth: u32,
    visit: &mut impl FnMut() -> Result<(), E>,
) -> Result<(), E> {
    // Small guard trees need no table. Once a scan grows, shared conditions
    // only need another visit if the new path leaves more depth to explore.
    let mut small_visits = 0;
    let mut earliest = IdMap::default();
    fixes_at(cx, c, want, out, depth, &mut |id, polarity, level| {
        visit()?;
        if small_visits < 16 {
            small_visits += 1;
            return Ok(true);
        }
        let previous = earliest.entry((id, polarity)).or_insert(u32::MAX);
        if level >= *previous {
            return Ok(false);
        }
        *previous = level;
        Ok(true)
    })
}

fn fixes_at<E>(
    cx: &Context,
    c: u32,
    want: bool,
    out: &mut GuardFacts,
    depth: u32,
    visit: &mut impl FnMut(u32, bool, u32) -> Result<bool, E>,
) -> Result<(), E> {
    if !visit(c, want, depth)? || depth > 16 || cx.wid(c) != 1 || cx.is_const(c) {
        return Ok(());
    }
    let n = cx.node(c);
    match n.op {
        OpCode::Not => fixes_at(cx, n.a, !want, out, depth + 1, visit)?,
        OpCode::And if want => {
            // Flatten conjunction spines without burning `depth` per binary `&`, so deep
            // left-associative bit-slice guards (e.g. 16-term slice conjunctions) don't lose
            // their leftmost conjuncts past `depth > 16`.
            const MAX_SPINE_LEAVES: usize = 128;
            let mut stack = vec![n.b, n.a];
            let mut seen_leaves = 0usize;
            out.bits.push(Fact::bit(c, true));
            while let Some(cur) = stack.pop() {
                let cn = cx.node(cur);
                if cn.op == OpCode::And
                    && cn.width == 1
                    && seen_leaves + stack.len() + 2 <= MAX_SPINE_LEAVES
                {
                    if !visit(cur, true, depth)? {
                        continue;
                    }
                    out.bits.push(Fact::bit(cur, true));
                    stack.push(cn.b);
                    stack.push(cn.a);
                } else {
                    seen_leaves += 1;
                    fixes_at(cx, cur, true, out, depth, visit)?;
                }
            }
        }
        OpCode::Or if !want => {
            const MAX_SPINE_LEAVES: usize = 128;
            let mut stack = vec![n.b, n.a];
            let mut seen_leaves = 0usize;
            out.bits.push(Fact::bit(c, false));
            while let Some(cur) = stack.pop() {
                let cn = cx.node(cur);
                if cn.op == OpCode::Or
                    && cn.width == 1
                    && seen_leaves + stack.len() + 2 <= MAX_SPINE_LEAVES
                {
                    if !visit(cur, false, depth)? {
                        continue;
                    }
                    out.bits.push(Fact::bit(cur, false));
                    stack.push(cn.b);
                    stack.push(cn.a);
                } else {
                    seen_leaves += 1;
                    fixes_at(cx, cur, false, out, depth, visit)?;
                }
            }
        }
        OpCode::Select => {
            out.bits.push(Fact::bit(c, want));
            if cx
                .const_val(n.c)
                .is_some_and(|v| v.to_u64() == Some(u64::from(!want)))
            {
                fixes_at(cx, n.a, true, out, depth + 1, visit)?;
                fixes_at(cx, n.b, want, out, depth + 1, visit)?;
            } else if cx
                .const_val(n.b)
                .is_some_and(|v| v.to_u64() == Some(u64::from(!want)))
            {
                fixes_at(cx, n.a, false, out, depth + 1, visit)?;
                fixes_at(cx, n.c, want, out, depth + 1, visit)?;
            }
        }
        OpCode::Extract => {
            out.bits.push(Fact::bit(c, want));
            let src_w = cx.width_of(n.a);
            if n.b < u32::from(src_w.bits()) {
                let m = bv_shl(&BitVec::one(src_w), n.b);
                let v = if want { m } else { BitVec::zero(src_w) };
                masked(cx, n.a, m, v, out, depth + 1);
            }
        }
        OpCode::Eq | OpCode::Ne => {
            out.bits.push(Fact::bit(c, want));
            if (n.op == OpCode::Eq) != want {
                return Ok(());
            }
            for (side, other) in [(n.a, n.b), (n.b, n.a)] {
                let pair = cx.node(side);
                if pair.op == OpCode::And && cx.const_val(other).is_some_and(|v| v.is_zero()) {
                    out.rels.push(RelFact::Disjoint {
                        a: pair.a,
                        b: pair.b,
                    });
                } else if matches!(pair.op, OpCode::And | OpCode::Or)
                    && (pair.a == other || pair.b == other)
                {
                    let rest = if pair.a == other { pair.b } else { pair.a };
                    let (subset, superset) = if pair.op == OpCode::And {
                        (other, rest)
                    } else {
                        (rest, other)
                    };
                    out.rels.push(RelFact::Contained { subset, superset });
                }
            }
            match (cx.const_val(n.a), cx.const_val(n.b)) {
                (None, Some(k)) => {
                    let w = cx.width_of(n.a);
                    masked(cx, n.a, BitVec::ones(w), k, out, depth + 1);
                }
                (Some(k), None) => {
                    let w = cx.width_of(n.b);
                    masked(cx, n.b, BitVec::ones(w), k, out, depth + 1);
                }
                (None, None) => {
                    extract_relational_eq(cx, n.a, n.b, out);
                }
                (Some(ka), Some(kb)) => {
                    if ka != kb {
                        out.conflict = true;
                    }
                }
            }
        }
        OpCode::Ult | OpCode::Ule => {
            out.bits.push(Fact::bit(c, want));
            if let (Some(ka), Some(kb)) = (cx.const_val(n.a), cx.const_val(n.b)) {
                let cmp = if n.op == OpCode::Ult {
                    CmpOp::Ult
                } else {
                    CmpOp::Ule
                };
                if BitVec::cmp_unchecked(cmp, &ka, &kb) != want {
                    out.conflict = true;
                }
                return Ok(());
            }
            let (strict, x, y) = match (n.op, want) {
                (OpCode::Ult, true) => (true, n.a, n.b),
                (OpCode::Ule, false) => (true, n.b, n.a),
                (OpCode::Ule, true) => (false, n.a, n.b),
                (OpCode::Ult, false) => (false, n.b, n.a),
                _ => unreachable!(),
            };
            let w = cx.width_of(x);
            if strict {
                // x <u y implies y != 0, quotient zero and remainder x. Probe the
                // intern table so an unrelated guard does not trigger an arm walk.
                if let Some(q) = cx.find(&Node::new(OpCode::UDiv, w.bits(), x, y, 0)) {
                    out.bits
                        .push(Fact::exact(q, BitVec::ones(w), BitVec::zero(w)));
                }
                if let Some(r) = cx.find(&Node::new(OpCode::URem, w.bits(), x, y, 0)) {
                    out.rels.push(RelFact::Full {
                        hi: r,
                        lo: x,
                        op: RelOp::Equal,
                    });
                }
                record_nonzero(cx, y, out);
            }
            // Upper bound on `x`: `x <u C` (`x <=u C - 1`) or `x <=u C` forces every bit
            // strictly above the highest set bit of the inclusive upper bound to `0`.
            if let Some(k) = cx.const_val(y) {
                if strict && k.is_zero() {
                    out.conflict = true;
                    return Ok(());
                }
                let max_val = if strict {
                    BitVec::bin_unchecked(BinOp::Sub, &k, &BitVec::one(w))
                } else {
                    k
                };
                let lz = leading_zeros(&max_val);
                if lz > 0 {
                    masked_soft(cx, x, high_mask(w, lz), BitVec::zero(w), out, depth + 1);
                }
            }
            // Lower bound on `y`: `C <u y` (`C + 1 <=u y`) or `C <=u y` forces every leading
            // `1` bit of the inclusive lower bound to `1`, and implies `y != 0` when > 0.
            if let Some(k) = cx.const_val(x) {
                if strict && k.is_ones() {
                    out.conflict = true;
                    return Ok(());
                }
                let min_val = if strict {
                    BitVec::bin_unchecked(BinOp::Add, &k, &BitVec::one(w))
                } else {
                    k
                };
                let lo1 = leading_zeros(&bv_not(&min_val));
                if lo1 > 0 {
                    let m = high_mask(w, lo1);
                    masked_soft(cx, y, m, m, out, depth + 1);
                }
                if !strict && !min_val.is_zero() {
                    record_nonzero(cx, y, out);
                }
            }
        }
        OpCode::Slt | OpCode::Sle => {
            out.bits.push(Fact::bit(c, want));
            if let (Some(ka), Some(kb)) = (cx.const_val(n.a), cx.const_val(n.b)) {
                let cmp = if n.op == OpCode::Slt {
                    CmpOp::Slt
                } else {
                    CmpOp::Sle
                };
                if BitVec::cmp_unchecked(cmp, &ka, &kb) != want {
                    out.conflict = true;
                }
                return Ok(());
            }
            let (strict, x, y) = match (n.op, want) {
                (OpCode::Slt, true) => (true, n.a, n.b),
                (OpCode::Sle, false) => (true, n.b, n.a),
                (OpCode::Sle, true) => (false, n.a, n.b),
                (OpCode::Slt, false) => (false, n.b, n.a),
                _ => unreachable!(),
            };
            let w = cx.width_of(x);
            let smin = BitVec::smin(w);
            let smax = BitVec::smax(w);
            let is_neg = |v: &BitVec| !bv_and(v, &smin).is_zero();
            // Upper bound on `x`: `x <s C` or `x <=s C`.
            if let Some(k) = cx.const_val(y) {
                if strict && k == smin {
                    out.conflict = true;
                    return Ok(());
                }
                let hi_inc = if strict {
                    BitVec::bin_unchecked(BinOp::Sub, &k, &BitVec::one(w))
                } else {
                    k
                };
                if is_neg(&hi_inc) {
                    // `smin <=s x <=s hi_inc <=s -1`: sign bit is `1`, any leading zero bits
                    // below the sign bit in `hi_inc` are `0`, and `x != 0`.
                    let lz = leading_zeros(&bv_xor(&hi_inc, &smin));
                    let m = high_mask(w, lz);
                    masked_soft(cx, x, m, smin, out, depth + 1);
                    record_nonzero(cx, x, out);
                }
            }
            // Lower bound on `y`: `C <s y` or `C <=s y`.
            if let Some(k) = cx.const_val(x) {
                if strict && k == smax {
                    out.conflict = true;
                    return Ok(());
                }
                let lo_inc = if strict {
                    BitVec::bin_unchecked(BinOp::Add, &k, &BitVec::one(w))
                } else {
                    k
                };
                if !is_neg(&lo_inc) {
                    // `0 <=s lo_inc <=s y <=s smax`: sign bit is `0`, any leading one bits
                    // below the sign bit in `lo_inc` are `1`, and `y != 0` when `lo_inc > 0`.
                    let lz = leading_zeros(&bv_xor(&lo_inc, &smax));
                    let m = high_mask(w, lz);
                    let v = bv_and(&lo_inc, &m);
                    masked_soft(cx, y, m, v, out, depth + 1);
                    if !lo_inc.is_zero() {
                        record_nonzero(cx, y, out);
                    }
                }
            }
        }
        OpCode::FEq if want => {
            out.bits.push(Fact::bit(c, true));
            if let Some(d) = cx.fp_desc(c) {
                let f = d.format;
                let pair = match (cx.const_val(n.a), cx.const_val(n.b)) {
                    (None, Some(k)) => Some((n.a, k)),
                    (Some(k), None) => Some((n.b, k)),
                    _ => None,
                };
                if let Some((x, k)) = pair {
                    let w = f.width();
                    if f.test(crate::fp::FpTest::Nan, &k) == Ok(true) {
                        out.conflict = true;
                    } else if f.test(crate::fp::FpTest::Zero, &k) == Ok(true) {
                        // `fp.eq(x, ±0.0)` pins every magnitude bit of `x` to zero.
                        masked(cx, x, BitVec::smax(w), BitVec::zero(w), out, depth + 1);
                    } else {
                        // Every nonzero non-NaN IEEE value has a unique bit encoding.
                        masked(cx, x, BitVec::ones(w), k, out, depth + 1);
                    }
                }
            }
        }
        _ => out.bits.push(Fact::bit(c, want)),
    }
    Ok(())
}

fn extract_relational_eq(cx: &Context, lhs: u32, rhs: u32, out: &mut GuardFacts) {
    if lhs == rhs {
        return;
    }
    let mut eq_pair = (lhs, rhs);
    // 1. Check bit-slice / masked / XOR congruence (also peels `bswap(a) == bswap(b)`,
    //    `rotl(a, k) == rotl(b, k)`, and `x ^ c1 == y ^ c2`).
    match extract_slice_congruence(cx, lhs, rhs) {
        SliceCheck::Conflict => {
            out.conflict = true;
            return;
        }
        SliceCheck::FullEq(lo, hi) => {
            out.rels.push(RelFact::Full {
                hi,
                lo,
                op: RelOp::Equal,
            });
            // Continue into affine peeling on `(lo, hi)` so `y + 5 == x` (and even
            // `bswap(y + 5) == bswap(x)`) also extracts `y = x - 5`.
            eq_pair = (lo, hi);
        }
        SliceCheck::Slice {
            hi,
            lo,
            mask,
            xor_diff,
        } => {
            if mask.is_ones() {
                out.rels.push(RelFact::Full {
                    hi,
                    lo,
                    op: if xor_diff.is_zero() {
                        RelOp::Equal
                    } else {
                        RelOp::Xor(xor_diff)
                    },
                });
                if xor_diff.is_zero() {
                    eq_pair = (lo, hi);
                } else {
                    return;
                }
            } else {
                out.rels.push(RelFact::Slice {
                    hi,
                    lo,
                    mask,
                    xor_diff,
                });
                return;
            }
        }
        SliceCheck::None => {}
    }

    // 2. Check full-width odd-affine relation (`a * x + k1 == b * y + k2`, `x - y == k`, `x + y == k`).
    let (bx, sx, ox) = peel_affine_side(cx, eq_pair.0);
    let (by, sy, oy) = peel_affine_side(cx, eq_pair.1);
    let one_w = BitVec::one(sx.width());
    if (bx, by) == eq_pair && sx == one_w && sy == one_w && ox.is_zero() && oy.is_zero() {
        return;
    }
    solve_affine_eq(cx, (bx, sx, ox), (by, sy, oy), out);

    // Also record direct equality of the raw comparison operands `(lhs, rhs)` when distinct from `(bx, by)`.
    if (lhs, rhs) != (bx, by) && (rhs, lhs) != (bx, by) {
        let (r_lo, r_hi) = orient_pair(cx, lhs, rhs);
        out.rels.push(RelFact::Full {
            hi: r_hi,
            lo: r_lo,
            op: RelOp::Equal,
        });
    }
}

/// Record `x != 0`, probing interned `Eq(x, 0)` / `Ne(x, 0)` comparisons without allocating.
fn record_nonzero(cx: &Context, x: u32, out: &mut GuardFacts) {
    if let Some(v) = cx.const_val(x) {
        if v.is_zero() {
            out.conflict = true;
        }
        return;
    }
    if !out.nonzero.contains(&x) {
        out.nonzero.push(x);
    }
    let Some(z) = cx.find_const_u64(cx.wid(x), 0) else {
        return;
    };
    for (a, b) in [(x, z), (z, x)] {
        if let Some(eq_id) = cx.find(&Node::new(OpCode::Eq, 1, a, b, 0)) {
            out.bits.push(Fact::bit(eq_id, false));
        }
        if let Some(ne_id) = cx.find(&Node::new(OpCode::Ne, 1, a, b, 0)) {
            out.bits.push(Fact::bit(ne_id, true));
        }
    }
}

/// `x & mask == value`, read through shifts, rotations, extractions, extensions, complements,
/// XORs, and full-width constant offsets across widths `1..=512`.
fn masked(cx: &Context, x: u32, mask: BitVec, value: BitVec, out: &mut GuardFacts, depth: u32) {
    masked_with(cx, x, mask, value, out, depth, true);
}

fn masked_soft(
    cx: &Context,
    x: u32,
    mask: BitVec,
    value: BitVec,
    out: &mut GuardFacts,
    depth: u32,
) {
    masked_with(cx, x, mask, value, out, depth, false);
}

fn masked_with(
    cx: &Context,
    x: u32,
    mask: BitVec,
    value: BitVec,
    out: &mut GuardFacts,
    depth: u32,
    wrap: bool,
) {
    if mask.is_zero() || cx.is_const(x) {
        if let Some(cv) = cx.const_val(x)
            && bv_and(&cv, &mask) != bv_and(&value, &mask)
        {
            out.conflict = true;
        }
        return;
    }
    if !bv_and(&value, &bv_not(&mask)).is_zero() {
        out.conflict = true;
        return;
    }
    let n = cx.node(x);
    if depth < 16 {
        match n.op {
            OpCode::LShr | OpCode::Extract => {
                let by = match n.op {
                    OpCode::Extract => Some(n.b),
                    _ => cx
                        .const_val(n.b)
                        .and_then(|k| k.to_u64())
                        .and_then(|k| u32::try_from(k).ok()),
                };
                if let Some(by) = by {
                    let src_w = cx.width_of(n.a);
                    if by < u32::from(src_w.bits()) {
                        let m_wide = resize_bv(&mask, src_w);
                        let v_wide = resize_bv(&value, src_w);
                        let m_up = bv_shl(&m_wide, by);
                        if resize_bv(&bv_lshr(&m_up, by), mask.width()) == mask {
                            return masked_with(
                                cx,
                                n.a,
                                m_up,
                                bv_shl(&v_wide, by),
                                out,
                                depth + 1,
                                wrap,
                            );
                        }
                    }
                }
            }
            OpCode::Shl => {
                if let Some(by) = cx
                    .const_val(n.b)
                    .and_then(|k| k.to_u64())
                    .and_then(|k| u32::try_from(k).ok())
                    && by < u32::from(mask.width().bits())
                {
                    let low_zeros = low_mask(mask.width(), by);
                    if !bv_and(&value, &bv_and(&mask, &low_zeros)).is_zero() {
                        out.conflict = true;
                        return;
                    }
                    let m_down = bv_lshr(&mask, by);
                    let v_down = bv_lshr(&value, by);
                    return masked_with(cx, n.a, m_down, v_down, out, depth + 1, wrap);
                }
            }
            OpCode::RotL | OpCode::RotR => {
                if let Some(r_bv) = cx.const_val(n.b) {
                    let inv = if n.op == OpCode::RotL {
                        BinOp::RotR
                    } else {
                        BinOp::RotL
                    };
                    let rm = BitVec::bin_unchecked(inv, &mask, &r_bv);
                    let rv = BitVec::bin_unchecked(inv, &value, &r_bv);
                    return masked_with(cx, n.a, rm, rv, out, depth + 1, wrap);
                }
            }
            OpCode::Zext => {
                let iw = cx.width_of(n.a);
                let hi_bits = bv_not(&low_mask(mask.width(), u32::from(iw.bits())));
                if !bv_and(&value, &bv_and(&mask, &hi_bits)).is_zero() {
                    out.conflict = true;
                    return;
                }
                let m_in = resize_bv(&mask, iw);
                let v_in = resize_bv(&value, iw);
                return masked_with(cx, n.a, m_in, v_in, out, depth + 1, wrap);
            }
            OpCode::And => {
                let pair = match (cx.const_val(n.a), cx.const_val(n.b)) {
                    (None, Some(k)) => Some((n.a, k)),
                    (Some(k), None) => Some((n.b, k)),
                    _ => None,
                };
                if let Some((y, k)) = pair {
                    if !bv_and(&value, &bv_and(&mask, &bv_not(&k))).is_zero() {
                        out.conflict = true;
                        return;
                    }
                    return masked_with(
                        cx,
                        y,
                        bv_and(&mask, &k),
                        bv_and(&value, &k),
                        out,
                        depth + 1,
                        wrap,
                    );
                }
            }
            OpCode::Or => {
                let pair = match (cx.const_val(n.a), cx.const_val(n.b)) {
                    (None, Some(k)) => Some((n.a, k)),
                    (Some(k), None) => Some((n.b, k)),
                    _ => None,
                };
                if let Some((y, k)) = pair {
                    // Where `k` is 1, `(y | k)` is 1, so `value` on `mask & k` must be `mask & k`.
                    let must_one = bv_and(&mask, &k);
                    if bv_and(&value, &must_one) != must_one {
                        out.conflict = true;
                        return;
                    }
                    let rem_m = bv_and(&mask, &bv_not(&k));
                    return masked_with(cx, y, rem_m, bv_and(&value, &rem_m), out, depth + 1, wrap);
                }
            }
            OpCode::Not => {
                return masked_with(
                    cx,
                    n.a,
                    mask,
                    bv_and(&bv_not(&value), &mask),
                    out,
                    depth + 1,
                    wrap,
                );
            }
            OpCode::Xor => {
                let pair = match (cx.const_val(n.a), cx.const_val(n.b)) {
                    (None, Some(k)) => Some((n.a, k)),
                    (Some(k), None) => Some((n.b, k)),
                    _ => None,
                };
                if let Some((y, k)) = pair {
                    return masked_with(
                        cx,
                        y,
                        mask,
                        bv_and(&bv_xor(&value, &k), &mask),
                        out,
                        depth + 1,
                        wrap,
                    );
                }
            }
            OpCode::Add if mask.is_ones() => match (cx.const_val(n.a), cx.const_val(n.b)) {
                (None, Some(k)) => {
                    return masked_with(
                        cx,
                        n.a,
                        mask,
                        BitVec::bin_unchecked(BinOp::Sub, &value, &k),
                        out,
                        depth + 1,
                        wrap,
                    );
                }
                (Some(k), None) => {
                    return masked_with(
                        cx,
                        n.b,
                        mask,
                        BitVec::bin_unchecked(BinOp::Sub, &value, &k),
                        out,
                        depth + 1,
                        wrap,
                    );
                }
                (None, None) => {
                    let (bx, sx, ox) = peel_affine_side(cx, n.a);
                    let (by, sy, oy) = peel_affine_side(cx, n.b);
                    let neg_sy = BitVec::un_unchecked(UnOp::Neg, &sy);
                    let val_minus_oy = BitVec::bin_unchecked(BinOp::Sub, &value, &oy);
                    solve_affine_eq(cx, (bx, sx, ox), (by, neg_sy, val_minus_oy), out);
                }
                _ => {}
            },
            OpCode::Sub if mask.is_ones() => match (cx.const_val(n.a), cx.const_val(n.b)) {
                (None, Some(k)) => {
                    return masked_with(
                        cx,
                        n.a,
                        mask,
                        BitVec::bin_unchecked(BinOp::Add, &value, &k),
                        out,
                        depth + 1,
                        wrap,
                    );
                }
                (Some(k), None) => {
                    return masked_with(
                        cx,
                        n.b,
                        mask,
                        BitVec::bin_unchecked(BinOp::Sub, &k, &value),
                        out,
                        depth + 1,
                        wrap,
                    );
                }
                (None, None) if value.is_zero() => {
                    extract_relational_eq(cx, n.a, n.b, out);
                    return;
                }
                (None, None) => {
                    let (bx, sx, ox) = peel_affine_side(cx, n.a);
                    let (by, sy, oy) = peel_affine_side(cx, n.b);
                    let oy_plus_val = BitVec::bin_unchecked(BinOp::Add, &oy, &value);
                    solve_affine_eq(cx, (bx, sx, ox), (by, sy, oy_plus_val), out);
                }
                _ => {}
            },
            OpCode::Mul if mask.is_ones() => match (cx.const_val(n.a), cx.const_val(n.b)) {
                (None, Some(k)) if k.bit(0) == Some(true) => {
                    return masked_with(
                        cx,
                        n.a,
                        mask,
                        BitVec::bin_unchecked(BinOp::Mul, &value, &odd_inv(&k)),
                        out,
                        depth + 1,
                        wrap,
                    );
                }
                (Some(k), None) if k.bit(0) == Some(true) => {
                    return masked_with(
                        cx,
                        n.b,
                        mask,
                        BitVec::bin_unchecked(BinOp::Mul, &value, &odd_inv(&k)),
                        out,
                        depth + 1,
                        wrap,
                    );
                }
                _ => {}
            },
            OpCode::Pdep => {
                if let Some(m) = cx.const_val(n.b) {
                    if !bv_and(&value, &bv_and(&mask, &bv_not(&m))).is_zero() {
                        out.conflict = true;
                        return;
                    }
                    let pm = BitVec::bin_unchecked(BinOp::Pext, &mask, &m);
                    let pv = BitVec::bin_unchecked(BinOp::Pext, &value, &m);
                    return masked_with(cx, n.a, pm, pv, out, depth + 1, wrap);
                }
            }
            OpCode::Pext => {
                if let Some(m) = cx.const_val(n.b) {
                    let hi_zeros = bv_not(&low_mask(mask.width(), count_ones(&m)));
                    if !bv_and(&value, &bv_and(&mask, &hi_zeros)).is_zero() {
                        out.conflict = true;
                        return;
                    }
                    let pm = BitVec::bin_unchecked(BinOp::Pdep, &mask, &m);
                    let pv = BitVec::bin_unchecked(BinOp::Pdep, &value, &m);
                    return masked_with(cx, n.a, pm, pv, out, depth + 1, wrap);
                }
            }
            _ => {}
        }
        if mask.is_ones() && n.op == OpCode::Xor {
            if value.is_zero() {
                extract_relational_eq(cx, n.a, n.b, out);
                return;
            }
            if !cx.is_const(n.a) && !cx.is_const(n.b) && n.a != n.b {
                let (lo, hi) = orient_pair(cx, n.a, n.b);
                out.rels.push(RelFact::Full {
                    hi,
                    lo,
                    op: RelOp::Xor(value),
                });
            }
        }
    }
    out.bits.push(Fact {
        x,
        mask,
        value,
        wrap,
    });
}

fn resize_bv(v: &BitVec, w: Width) -> BitVec {
    match v.width().bits().cmp(&w.bits()) {
        core::cmp::Ordering::Equal => *v,
        core::cmp::Ordering::Less => v.zext(w).unwrap_or_else(|_| BitVec::zero(w)),
        core::cmp::Ordering::Greater => v.trunc(w).unwrap_or_else(|_| BitVec::zero(w)),
    }
}

/// Reads `(fixed_mask, fixed_val)` directly from a constant or a masked-constant wrapper
/// produced by [`put_in`] (`(x & keep) | val`, `x & keep`, `x | val`).
fn fixed_bits_shallow(cx: &Context, id: u32) -> Option<(BitVec, BitVec)> {
    let w = cx.width_of(id);
    if let Some(v) = cx.const_val(id) {
        return Some((BitVec::ones(w), v));
    }
    let n = cx.node(id);
    match n.op {
        OpCode::And => match (cx.const_val(n.a), cx.const_val(n.b)) {
            (None, Some(k)) | (Some(k), None) => Some((bv_not(&k), BitVec::zero(w))),
            _ => None,
        },
        OpCode::Or => {
            let (inner, val) = match (cx.const_val(n.a), cx.const_val(n.b)) {
                (None, Some(v)) => (n.a, v),
                (Some(v), None) => (n.b, v),
                _ => return None,
            };
            let in_n = cx.node(inner);
            if in_n.op == OpCode::And
                && let Some(keep) = match (cx.const_val(in_n.a), cx.const_val(in_n.b)) {
                    (None, Some(k)) | (Some(k), None) => Some(k),
                    _ => None,
                }
            {
                let fixed = bv_or(&bv_not(&keep), &val);
                return Some((fixed, val));
            }
            Some((val, val))
        }
        _ => None,
    }
}

/// Collapses multi-node affine (`Add`/`Sub`/`Neg`/`Not`) and `Xor` cancellations introduced by
/// relational substitution (e.g. `(x + -5) + 5 -> x`, `x - (x + -5) -> 5`, `(x ^ c1) ^ x -> c1`,
/// `(y + 7) - y != 7 -> false`) and folds bit-slices/masks/shifts over `(x & keep) | val`
/// bit-fact wrappers to constants in O(1) without waiting for later passes.
fn simplify_rebuilt(cx: &mut Context, id: u32) -> Result<u32, Error> {
    if cx.is_const(id) {
        return Ok(id);
    }
    let nd = cx.node(id);
    match nd.op {
        OpCode::Extract => {
            if let Some((fixed, val)) = fixed_bits_shallow(cx, nd.a) {
                let target_w = cx.width_of(id);
                let lo = nd.b as u16;
                if let (Ok(fm), Ok(fv)) = (fixed.extract(lo, target_w), val.extract(lo, target_w))
                    && fm.is_ones()
                {
                    return cx.mk_const(&fv);
                }
            }
        }
        OpCode::And => {
            let pair = match (cx.const_val(nd.a), cx.const_val(nd.b)) {
                (None, Some(m)) => Some((nd.a, m)),
                (Some(m), None) => Some((nd.b, m)),
                _ => None,
            };
            if let Some((a, m)) = pair
                && let Some((fixed, val)) = fixed_bits_shallow(cx, a)
                && bv_and(&fixed, &m) == m
            {
                return cx.mk_const(&bv_and(&val, &m));
            }
        }
        OpCode::Or => {
            let pair = match (cx.const_val(nd.a), cx.const_val(nd.b)) {
                (None, Some(m)) => Some((nd.a, m)),
                (Some(m), None) => Some((nd.b, m)),
                _ => None,
            };
            if let Some((a, m)) = pair
                && let Some((fixed, val)) = fixed_bits_shallow(cx, a)
                && bv_or(&fixed, &m).is_ones()
            {
                return cx.mk_const(&bv_or(&val, &m));
            }
        }
        OpCode::LShr | OpCode::Shl => {
            if let Some(s) = cx.const_val(nd.b).and_then(|v| v.to_u64())
                && s < u64::from(nd.width)
                && let Some((fixed, val)) = fixed_bits_shallow(cx, nd.a)
            {
                let s32 = s as u32;
                let w = cx.width_of(id);
                let (fm, fv) = if nd.op == OpCode::LShr {
                    let hi_zeros = bv_not(&low_mask(w, u32::from(nd.width) - s32));
                    (bv_or(&bv_lshr(&fixed, s32), &hi_zeros), bv_lshr(&val, s32))
                } else {
                    let lo_zeros = low_mask(w, s32);
                    (bv_or(&bv_shl(&fixed, s32), &lo_zeros), bv_shl(&val, s32))
                };
                if fm.is_ones() {
                    return cx.mk_const(&fv);
                }
            }
        }
        OpCode::Add | OpCode::Sub => {
            let (bx, sx, ox) = peel_affine_side(cx, nd.a);
            let (by, sy, oy) = peel_affine_side(cx, nd.b);
            let cancels = if nd.op == OpCode::Sub {
                bx == by && sx == sy
            } else {
                bx == by && BitVec::bin_unchecked(BinOp::Add, &sx, &sy).is_zero()
            };
            if cancels {
                let val = if nd.op == OpCode::Sub {
                    BitVec::bin_unchecked(BinOp::Sub, &ox, &oy)
                } else {
                    BitVec::bin_unchecked(BinOp::Add, &ox, &oy)
                };
                return cx.mk_const(&val);
            }
            let (b, scale, off) = peel_affine_side(cx, id);
            if b != id && !cx.is_const(b) {
                let cand_opt = if scale == BitVec::one(scale.width()) {
                    Some(if off.is_zero() {
                        b
                    } else {
                        let kc = cx.mk_const(&off)?;
                        cx.c_bin(BinOp::Add, b, kc)?
                    })
                } else if scale.width().bits() > 1 && scale.is_ones() {
                    Some(if off.is_zero() {
                        cx.c_un(UnOp::Neg, b)?
                    } else {
                        let kc = cx.mk_const(&off)?;
                        cx.c_bin(BinOp::Sub, kc, b)?
                    })
                } else {
                    None
                };
                if let Some(cand) = cand_opt
                    && cx.meta[cand as usize].tree < cx.meta[id as usize].tree
                {
                    return Ok(cand);
                }
            }
        }
        OpCode::Xor => {
            let peel_xor = |cx: &Context, mut x: u32| -> (u32, BitVec) {
                let w = cx.width_of(x);
                let mut mask = BitVec::zero(w);
                for _ in 0..4 {
                    if cx.is_const(x) {
                        break;
                    }
                    let n = cx.node(x);
                    match n.op {
                        OpCode::Not => {
                            mask = bv_not(&mask);
                            x = n.a;
                        }
                        OpCode::Xor => match (cx.const_val(n.a), cx.const_val(n.b)) {
                            (None, Some(k)) => {
                                mask = bv_xor(&mask, &k);
                                x = n.a;
                            }
                            (Some(k), None) => {
                                mask = bv_xor(&mask, &k);
                                x = n.b;
                            }
                            _ => break,
                        },
                        _ => break,
                    }
                }
                (x, mask)
            };
            let (bx, mx) = peel_xor(cx, nd.a);
            let (by, my) = peel_xor(cx, nd.b);
            if bx == by {
                return cx.mk_const(&bv_xor(&mx, &my));
            }
            let (b, m) = peel_xor(cx, id);
            if b != id && !cx.is_const(b) {
                let cand = if m.is_zero() {
                    b
                } else if m.is_ones() {
                    cx.c_un(UnOp::Not, b)?
                } else {
                    let kc = cx.mk_const(&m)?;
                    cx.c_bin(BinOp::Xor, b, kc)?
                };
                if cx.meta[cand as usize].tree < cx.meta[id as usize].tree {
                    return Ok(cand);
                }
            }
        }
        OpCode::Eq | OpCode::Ne => {
            let (bx, sx, ox) = peel_affine_side(cx, nd.a);
            let (by, sy, oy) = peel_affine_side(cx, nd.b);
            if bx == by && sx == sy {
                let eq = ox == oy;
                let res = if nd.op == OpCode::Eq { eq } else { !eq };
                return cx.mk_const_u64(1, u64::from(res));
            }
        }
        _ => {}
    }
    Ok(id)
}

/// Merge bit-facts and detect contradictions (`true` when contradictory).
fn merge_bit_facts(facts: &[Fact]) -> Result<Vec<Fact>, ()> {
    let mut merged: Vec<Fact> = Vec::new();
    let index_large = facts.len() > 8;
    let mut indices = IdMap::default();
    for f in facts {
        let index = if index_large {
            indices.get(&f.x).copied()
        } else {
            merged.iter().position(|m| m.x == f.x)
        };
        match index {
            Some(i) => {
                let m = &mut merged[i];
                let shared = bv_and(&m.mask, &f.mask);
                if !bv_and(&bv_xor(&m.value, &f.value), &shared).is_zero() {
                    return Err(());
                }
                m.value = bv_or(&m.value, &f.value);
                m.mask = bv_or(&m.mask, &f.mask);
                m.wrap |= f.wrap;
            }
            None => {
                if index_large {
                    indices.insert(f.x, merged.len());
                }
                merged.push(f.clone());
            }
        }
    }
    Ok(merged)
}

fn has_nonzero_conflict(merged: &[Fact], nonzero: &[u32]) -> bool {
    !nonzero.is_empty()
        && merged
            .iter()
            .any(|f| f.mask.is_ones() && f.value.is_zero() && nonzero.contains(&f.x))
}

fn merge_known(map: &mut IdMap<u32, (BitVec, BitVec)>, id: u32, mask: BitVec, value: BitVec) {
    if mask.is_zero() {
        return;
    }
    match map.entry(id) {
        std::collections::hash_map::Entry::Occupied(mut e) => {
            let (m, v) = e.get_mut();
            let shared = bv_and(m, &mask);
            if bv_and(&bv_xor(v, &value), &shared).is_zero() {
                *v = bv_or(v, &value);
                *m = bv_or(m, &mask);
            }
        }
        std::collections::hash_map::Entry::Vacant(e) => {
            e.insert((mask, value));
        }
    }
}

type KnownUpdate = (Option<u32>, Option<(BitVec, BitVec)>);

/// Propagates forward known bit-facts (and `nonzero` witnesses) through `id`, returning
/// `(Some(folded_id), None)` when `id` collapses directly to a constant or simpler operand,
/// or `(None, Some((mask, value)))` when `id` carries derived known bits for its parents.
fn fold_known_node(
    cx: &mut Context,
    id: u32,
    known: &IdMap<u32, (BitVec, BitVec)>,
    nonzero: &[u32],
) -> Result<KnownUpdate, Error> {
    if cx.is_const(id) {
        return Ok((None, None));
    }
    let nd = cx.node(id);
    let touches_known = nd.children().any(|c| known.contains_key(&c));
    let touches_nz = matches!(nd.op, OpCode::Eq | OpCode::Ne)
        && !nonzero.is_empty()
        && (nonzero.contains(&nd.a) || nonzero.contains(&nd.b));
    if !touches_known && !touches_nz {
        return Ok((None, None));
    }
    let kb_of = |cx: &Context, x: u32| -> Option<(BitVec, BitVec)> {
        if let Some(v) = cx.const_val(x) {
            Some((BitVec::ones(v.width()), v))
        } else {
            known.get(&x).copied()
        }
    };
    let w = cx.width_of(id);
    match nd.op {
        OpCode::Extract => {
            if let Some((fm, fv)) = kb_of(cx, nd.a) {
                let lo = nd.b as u16;
                if let (Ok(em), Ok(ev)) = (fm.extract(lo, w), fv.extract(lo, w)) {
                    if em.is_ones() {
                        return Ok((Some(cx.mk_const(&ev)?), None));
                    }
                    if !em.is_zero() {
                        return Ok((None, Some((em, ev))));
                    }
                }
            }
        }
        OpCode::RotL | OpCode::RotR => {
            if let Some(r_bv) = cx.const_val(nd.b)
                && let Some((fm, fv)) = kb_of(cx, nd.a)
            {
                let bin = if nd.op == OpCode::RotL {
                    BinOp::RotL
                } else {
                    BinOp::RotR
                };
                let rm = BitVec::bin_unchecked(bin, &fm, &r_bv);
                let rv = BitVec::bin_unchecked(bin, &fv, &r_bv);
                if rm.is_ones() {
                    return Ok((Some(cx.mk_const(&rv)?), None));
                }
                if !rm.is_zero() {
                    return Ok((None, Some((rm, rv))));
                }
            }
        }
        OpCode::LShr => {
            if let Some(s) = cx.const_val(nd.b).and_then(|v| v.to_u64())
                && s < u64::from(nd.width)
                && let Some((fm, fv)) = kb_of(cx, nd.a)
            {
                let s32 = s as u32;
                let sm = bv_or(&bv_lshr(&fm, s32), &high_mask(w, s32));
                let sv = bv_lshr(&fv, s32);
                if sm.is_ones() {
                    return Ok((Some(cx.mk_const(&sv)?), None));
                }
                if !sm.is_zero() {
                    return Ok((None, Some((sm, sv))));
                }
            }
        }
        OpCode::Shl => {
            if let Some(s) = cx.const_val(nd.b).and_then(|v| v.to_u64())
                && s < u64::from(nd.width)
                && let Some((fm, fv)) = kb_of(cx, nd.a)
            {
                let s32 = s as u32;
                let sm = bv_or(&bv_shl(&fm, s32), &low_mask(w, s32));
                let sv = bv_shl(&fv, s32);
                if sm.is_ones() {
                    return Ok((Some(cx.mk_const(&sv)?), None));
                }
                if !sm.is_zero() {
                    return Ok((None, Some((sm, sv))));
                }
            }
        }
        OpCode::AShr => {
            if let Some(s_bv) = cx.const_val(nd.b)
                && let Some((fm, fv)) = kb_of(cx, nd.a)
            {
                let max_s = u64::from(nd.width) - 1;
                let s32 = s_bv.to_u64().map_or(max_s, |v| v.min(max_s)) as u32;
                let sign_idx = nd.width - 1;
                let sign_known = fm.bit(sign_idx) == Some(true);
                let sign_one = fv.bit(sign_idx) == Some(true);
                let hi = high_mask(w, s32);
                let sm = if sign_known {
                    bv_or(&bv_lshr(&fm, s32), &hi)
                } else {
                    bv_lshr(&fm, s32)
                };
                let sv = if sign_known && sign_one {
                    bv_or(&bv_lshr(&fv, s32), &hi)
                } else {
                    bv_lshr(&fv, s32)
                };
                if sm.is_ones() {
                    return Ok((Some(cx.mk_const(&sv)?), None));
                }
                if !sm.is_zero() {
                    return Ok((None, Some((sm, sv))));
                }
            }
        }
        OpCode::Not => {
            if let Some((fm, fv)) = kb_of(cx, nd.a) {
                let ov = bv_and(&bv_not(&fv), &fm);
                if fm.is_ones() {
                    return Ok((Some(cx.mk_const(&ov)?), None));
                }
                return Ok((None, Some((fm, ov))));
            }
        }
        OpCode::And => {
            let const_pair = match (cx.const_val(nd.a), cx.const_val(nd.b)) {
                (None, Some(m)) => Some((nd.a, m)),
                (Some(m), None) => Some((nd.b, m)),
                _ => None,
            };
            if let Some((x, m)) = const_pair {
                if let Some((fm, fv)) = kb_of(cx, x) {
                    let not_m = bv_not(&m);
                    let om = bv_or(&fm, &not_m);
                    let ov = bv_and(&fv, &m);
                    if om.is_ones() {
                        return Ok((Some(cx.mk_const(&ov)?), None));
                    }
                    let known_zero = bv_and(&fm, &bv_not(&fv));
                    if bv_and(&known_zero, &not_m) == not_m {
                        return Ok((Some(x), None));
                    }
                    return Ok((None, Some((om, ov))));
                }
            } else {
                let zero = BitVec::zero(w);
                let (ma, va) = kb_of(cx, nd.a).unwrap_or((zero, zero));
                let (mb, vb) = kb_of(cx, nd.b).unwrap_or((zero, zero));
                let z0 = bv_or(&bv_and(&ma, &bv_not(&va)), &bv_and(&mb, &bv_not(&vb)));
                let o1 = bv_and(&va, &vb);
                let om = bv_or(&z0, &o1);
                if om.is_ones() {
                    return Ok((Some(cx.mk_const(&o1)?), None));
                }
                if !om.is_zero() {
                    return Ok((None, Some((om, o1))));
                }
            }
        }
        OpCode::Or => {
            let const_pair = match (cx.const_val(nd.a), cx.const_val(nd.b)) {
                (None, Some(m)) => Some((nd.a, m)),
                (Some(m), None) => Some((nd.b, m)),
                _ => None,
            };
            if let Some((x, m)) = const_pair {
                if let Some((fm, fv)) = kb_of(cx, x) {
                    let om = bv_or(&fm, &m);
                    let ov = bv_or(&fv, &m);
                    if om.is_ones() {
                        return Ok((Some(cx.mk_const(&ov)?), None));
                    }
                    if bv_and(&fv, &m) == m {
                        return Ok((Some(x), None));
                    }
                    return Ok((None, Some((om, ov))));
                }
            } else {
                let zero = BitVec::zero(w);
                let (ma, va) = kb_of(cx, nd.a).unwrap_or((zero, zero));
                let (mb, vb) = kb_of(cx, nd.b).unwrap_or((zero, zero));
                let o1 = bv_or(&va, &vb);
                let z0 = bv_and(&bv_and(&ma, &bv_not(&va)), &bv_and(&mb, &bv_not(&vb)));
                let om = bv_or(&z0, &o1);
                if om.is_ones() {
                    return Ok((Some(cx.mk_const(&o1)?), None));
                }
                if !om.is_zero() {
                    return Ok((None, Some((om, o1))));
                }
            }
        }
        OpCode::Xor => {
            if let (Some((ma, va)), Some((mb, vb))) = (kb_of(cx, nd.a), kb_of(cx, nd.b)) {
                let om = bv_and(&ma, &mb);
                let ov = bv_and(&bv_xor(&va, &vb), &om);
                if om.is_ones() {
                    return Ok((Some(cx.mk_const(&ov)?), None));
                }
                if !om.is_zero() {
                    return Ok((None, Some((om, ov))));
                }
            }
        }
        OpCode::Zext => {
            if let Some((fm, fv)) = kb_of(cx, nd.a) {
                let hi = bv_not(&low_mask(w, u32::from(cx.wid(nd.a))));
                let om = bv_or(&resize_bv(&fm, w), &hi);
                let ov = resize_bv(&fv, w);
                if om.is_ones() {
                    return Ok((Some(cx.mk_const(&ov)?), None));
                }
                if !om.is_zero() {
                    return Ok((None, Some((om, ov))));
                }
            }
        }
        OpCode::Sext => {
            if let Some((fm, fv)) = kb_of(cx, nd.a) {
                let iw = cx.wid(nd.a);
                let sign_known = fm.bit(iw - 1) == Some(true);
                let sign_one = fv.bit(iw - 1) == Some(true);
                let hi = bv_not(&low_mask(w, u32::from(iw)));
                let om = if sign_known {
                    bv_or(&resize_bv(&fm, w), &hi)
                } else {
                    resize_bv(&fm, w)
                };
                let ov = if sign_known && sign_one {
                    bv_or(&resize_bv(&fv, w), &hi)
                } else {
                    resize_bv(&fv, w)
                };
                if om.is_ones() {
                    return Ok((Some(cx.mk_const(&ov)?), None));
                }
                if !om.is_zero() {
                    return Ok((None, Some((om, ov))));
                }
            }
        }
        OpCode::Select => {
            if let Some((mc, vc)) = kb_of(cx, nd.a)
                && mc.is_ones()
            {
                return Ok((Some(if vc.is_zero() { nd.c } else { nd.b }), None));
            }
            if let (Some((mt, vt)), Some((mf, vf))) = (kb_of(cx, nd.b), kb_of(cx, nd.c)) {
                let agree = bv_not(&bv_xor(&vt, &vf));
                let om = bv_and(&bv_and(&mt, &mf), &agree);
                let ov = bv_and(&vt, &om);
                if om.is_ones() {
                    return Ok((Some(cx.mk_const(&ov)?), None));
                }
                if !om.is_zero() {
                    return Ok((None, Some((om, ov))));
                }
            }
        }
        OpCode::Eq | OpCode::Ne => {
            let is_ne = nd.op == OpCode::Ne;
            if (nonzero.contains(&nd.a) && cx.const_val(nd.b).is_some_and(|v| v.is_zero()))
                || (nonzero.contains(&nd.b) && cx.const_val(nd.a).is_some_and(|v| v.is_zero()))
            {
                return Ok((Some(cx.mk_const_u64(1, u64::from(is_ne))?), None));
            }
            if let (Some((ma, va)), Some((mb, vb))) = (kb_of(cx, nd.a), kb_of(cx, nd.b)) {
                let shared = bv_and(&ma, &mb);
                if !bv_and(&bv_xor(&va, &vb), &shared).is_zero() {
                    return Ok((Some(cx.mk_const_u64(1, u64::from(is_ne))?), None));
                }
            }
        }
        OpCode::Ult | OpCode::Ule => {
            if let (Some((ma, va)), Some((mb, vb))) = (kb_of(cx, nd.a), kb_of(cx, nd.b)) {
                let a_min = va;
                let a_max = bv_or(&va, &bv_not(&ma));
                let b_min = vb;
                let b_max = bv_or(&vb, &bv_not(&mb));
                let res = if nd.op == OpCode::Ult {
                    if BitVec::cmp_unchecked(CmpOp::Ult, &a_max, &b_min) {
                        Some(true)
                    } else if BitVec::cmp_unchecked(CmpOp::Ule, &b_max, &a_min) {
                        Some(false)
                    } else {
                        None
                    }
                } else if BitVec::cmp_unchecked(CmpOp::Ule, &a_max, &b_min) {
                    Some(true)
                } else if BitVec::cmp_unchecked(CmpOp::Ult, &b_max, &a_min) {
                    Some(false)
                } else {
                    None
                };
                if let Some(b) = res {
                    return Ok((Some(cx.mk_const_u64(1, u64::from(b))?), None));
                }
            }
        }
        OpCode::Slt | OpCode::Sle => {
            if let (Some((ma, va)), Some((mb, vb))) = (kb_of(cx, nd.a), kb_of(cx, nd.b)) {
                let ow = cx.width_of(nd.a);
                let smin = BitVec::smin(ow);
                let smax = BitVec::smax(ow);
                let a_smin = bv_or(&va, &bv_and(&bv_not(&ma), &smin));
                let a_smax = bv_or(&va, &bv_and(&bv_not(&ma), &smax));
                let b_smin = bv_or(&vb, &bv_and(&bv_not(&mb), &smin));
                let b_smax = bv_or(&vb, &bv_and(&bv_not(&mb), &smax));
                let res = if nd.op == OpCode::Slt {
                    if BitVec::cmp_unchecked(CmpOp::Slt, &a_smax, &b_smin) {
                        Some(true)
                    } else if BitVec::cmp_unchecked(CmpOp::Sle, &b_smax, &a_smin) {
                        Some(false)
                    } else {
                        None
                    }
                } else if BitVec::cmp_unchecked(CmpOp::Sle, &a_smax, &b_smin) {
                    Some(true)
                } else if BitVec::cmp_unchecked(CmpOp::Slt, &b_smax, &a_smin) {
                    Some(false)
                } else {
                    None
                };
                if let Some(b) = res {
                    return Ok((Some(cx.mk_const_u64(1, u64::from(b))?), None));
                }
            }
        }
        _ => {}
    }
    Ok((None, None))
}

/// `e` with each node `gf` fixes bits or relations of specialized soundly.
fn put(cx: &mut Context, e: u32, gf: &GuardFacts) -> Result<u32, Error> {
    put_with(cx, e, gf, false)
}

fn put_with(
    cx: &mut Context,
    e: u32,
    gf: &GuardFacts,
    allow_unseen_lo: bool,
) -> Result<u32, Error> {
    put_in(cx, e, gf, allow_unseen_lo, &mut None, &mut || Ok(()))
}

struct Cone {
    order: Vec<u32>,
    members: IdMap<u32, ()>,
}

// The caller may reuse the same arm's cone across different guard facts.
fn put_in<E: From<Error>>(
    cx: &mut Context,
    e: u32,
    gf: &GuardFacts,
    allow_unseen_lo: bool,
    cache: &mut Option<Cone>,
    visit: &mut impl FnMut() -> Result<(), E>,
) -> Result<u32, E> {
    if gf.conflict || gf.is_empty() {
        return Ok(e);
    }
    // When `e` is small (`tree <= 64`), walk its cone first if `gf` is large so unrelated
    // outer conjuncts don't sort hundreds of facts or hash-probe `Context`.
    if gf.bits.len() > 8 && cache.is_none() && cx.meta[e as usize].tree <= 64 {
        use crate::engine::dispatch::bit;
        const CMP_BITS: u128 = bit(OpCode::Eq)
            | bit(OpCode::Ne)
            | bit(OpCode::Ult)
            | bit(OpCode::Ule)
            | bit(OpCode::Slt)
            | bit(OpCode::Sle);
        let order = cx.try_simplification_order(&[e], visit)?;
        let mut members = IdMap::default();
        for &id in &order {
            visit()?;
            members.insert(id, ());
        }
        let has_cmp = cx.meta[e as usize].ops & CMP_BITS != 0;
        let touches = gf.bits.iter().any(|f| {
            members.contains_key(&f.x)
                || (has_cmp && {
                    let n = cx.node(f.x);
                    n.width == 1
                        && matches!(
                            n.op,
                            OpCode::Eq
                                | OpCode::Ne
                                | OpCode::Ult
                                | OpCode::Ule
                                | OpCode::Slt
                                | OpCode::Sle
                        )
                        && members.contains_key(&n.a)
                        && members.contains_key(&n.b)
                })
        }) || gf.nonzero.iter().any(|x| members.contains_key(x))
            || gf.rels.iter().any(|rel| match rel {
                RelFact::Disjoint { a, b } => members.contains_key(a) || members.contains_key(b),
                RelFact::Contained { subset, superset } => {
                    members.contains_key(subset) || members.contains_key(superset)
                }
                RelFact::Full { hi, .. } | RelFact::Slice { hi, .. } => members.contains_key(hi),
            });
        if !touches {
            return Ok(e);
        }
        *cache = Some(Cone { order, members });
    }
    let Ok(mut merged) = merge_bit_facts(&gf.bits) else {
        // Contradictory guard: unreachable branch, leave `e` unchanged.
        return Ok(e);
    };
    if has_nonzero_conflict(&merged, &gf.nonzero) {
        return Ok(e);
    }
    let fact_ids: Option<crate::hash::IdSet<u32>> =
        (merged.len() > 8).then(|| merged.iter().map(|f| f.x).collect());
    let mut more = Vec::new();
    for f in &merged {
        visit()?;
        let n = cx.node(f.x);
        if n.width == 1 && f.mask.is_ones() {
            let flipped = match n.op {
                OpCode::Eq => Some((OpCode::Ne, n.a, n.b, true)),
                OpCode::Ne => Some((OpCode::Eq, n.a, n.b, true)),
                OpCode::Ult => Some((OpCode::Ule, n.b, n.a, false)),
                OpCode::Ule => Some((OpCode::Ult, n.b, n.a, false)),
                OpCode::Slt => Some((OpCode::Sle, n.b, n.a, false)),
                OpCode::Sle => Some((OpCode::Slt, n.b, n.a, false)),
                _ => None,
            };
            if let Some((other_op, oa, ob, sym)) = flipped
                && let Some(c) = cx.find(&Node::new(other_op, 1, oa, ob, 0)).or_else(|| {
                    sym.then(|| cx.find(&Node::new(other_op, 1, ob, oa, 0)))
                        .flatten()
                })
                && c != f.x
                && !fact_ids
                    .as_ref()
                    .map_or_else(|| merged.iter().any(|m| m.x == c), |ids| ids.contains(&c))
                && cx.wid(c) == 1
                && !cx.is_const(c)
            {
                more.push(Fact::bit(c, f.value.is_zero()));
            }
        }
    }
    merged.extend(more);

    // Every child precedes its parent in the arena. A later fact cannot occur in this arm.
    use crate::engine::dispatch::bit;
    const MASK_SITES: u128 =
        bit(OpCode::And) | bit(OpCode::Or) | bit(OpCode::Xor) | bit(OpCode::Add) | bit(OpCode::Sub);
    let has_mask_site = cx.meta[e as usize].ops & MASK_SITES != 0;
    let implied = if has_mask_site {
        implied_masks(&gf.rels, visit)?
    } else {
        Vec::new()
    };
    let relations = gf.rels.iter().chain(&implied);
    let may_apply = merged.iter().any(|f| f.x <= e)
        || gf.nonzero.iter().any(|&x| x <= e)
        || relations.clone().any(|rel| match rel {
            RelFact::Disjoint { a, b } => has_mask_site && *a <= e && *b <= e,
            RelFact::Contained { subset, superset } => {
                has_mask_site && *subset <= e && *superset <= e
            }
            RelFact::Full { hi, .. } | RelFact::Slice { hi, .. } => *hi <= e,
        });
    if !may_apply {
        return Ok(e);
    }
    let cone = match cache {
        Some(cone) => cone,
        None => {
            let order = cx.try_simplification_order(&[e], visit)?;
            let mut members = IdMap::default();
            for &id in &order {
                visit()?;
                members.insert(id, ());
            }
            cache.insert(Cone { order, members })
        }
    };
    let in_cone = &cone.members;

    let mut repl: IdMap<u32, u32> = IdMap::default();
    let mut known: IdMap<u32, (BitVec, BitVec)> = IdMap::default();
    for f in merged {
        visit()?;
        if !in_cone.contains_key(&f.x) {
            continue;
        }
        if f.mask.is_ones() {
            let v = cx.mk_const(&f.value)?;
            repl.insert(f.x, v);
        } else if f.wrap {
            let v = cx.mk_const(&f.value)?;
            let keep = cx.mk_const(&bv_not(&f.mask))?;
            let rest = cx.c_bin(BinOp::And, f.x, keep)?;
            let r = cx.c_bin(BinOp::Or, rest, v)?;
            repl.insert(f.x, r);
            merge_known(&mut known, r, f.mask, f.value);
        } else {
            merge_known(&mut known, f.x, f.mask, f.value);
        }
    }

    let mut slice_rels: Vec<(u32, u32, BitVec, BitVec)> = Vec::new();
    for rel in relations {
        visit()?;
        match rel {
            RelFact::Disjoint { a, b }
            | RelFact::Contained {
                subset: a,
                superset: b,
            } => {
                if !in_cone.contains_key(a) || !in_cone.contains_key(b) {
                    continue;
                }
                let (l, r) = if cx.order(*a, *b).is_gt() {
                    (*b, *a)
                } else {
                    (*a, *b)
                };
                // Removing a subset of the set bits needs no borrow. Subtraction is
                // directional, unlike the commutative operations below.
                if matches!(rel, RelFact::Contained { .. })
                    && let Some(site) = cx.find(&Node::new(OpCode::Sub, cx.wid(*b), *b, *a, 0))
                    && in_cone.contains_key(&site)
                    && !repl.contains_key(&site)
                {
                    repl.insert(site, cx.c_bin(BinOp::Xor, *b, *a)?);
                }
                for op in [OpCode::And, OpCode::Or, OpCode::Xor, OpCode::Add] {
                    let Some(site) = cx
                        .find(&Node::new(op, cx.wid(l), l, r, 0))
                        .filter(|s| in_cone.contains_key(s) && !repl.contains_key(s))
                    else {
                        continue;
                    };
                    let replacement = match (rel, op) {
                        (RelFact::Contained { subset, .. }, OpCode::And) => *subset,
                        (RelFact::Contained { superset, .. }, OpCode::Or) => *superset,
                        (RelFact::Disjoint { .. }, OpCode::And) => {
                            cx.mk_const(&BitVec::zero(cx.width_of(l)))?
                        }
                        (RelFact::Disjoint { .. }, OpCode::Add | OpCode::Xor) => {
                            cx.c_bin(BinOp::Or, l, r)?
                        }
                        _ => continue,
                    };
                    repl.insert(site, replacement);
                }
            }
            RelFact::Full { hi, lo, op } => {
                if !in_cone.contains_key(hi) || repl.contains_key(hi) {
                    continue;
                }
                let r = match op {
                    RelOp::Equal => *lo,
                    RelOp::Xor(c) if c.is_ones() => cx.c_un(UnOp::Not, *lo)?,
                    RelOp::Xor(c) => {
                        if !allow_unseen_lo && !in_cone.contains_key(lo) {
                            continue;
                        }
                        let kc = cx.mk_const(c)?;
                        cx.c_bin(BinOp::Xor, *lo, kc)?
                    }
                    RelOp::Add(c) => {
                        if !allow_unseen_lo && !in_cone.contains_key(lo) {
                            continue;
                        }
                        let kc = cx.mk_const(c)?;
                        cx.c_bin(BinOp::Add, *lo, kc)?
                    }
                    RelOp::SubFrom(c) => {
                        if !allow_unseen_lo && !in_cone.contains_key(lo) {
                            continue;
                        }
                        let kc = cx.mk_const(c)?;
                        cx.c_bin(BinOp::Sub, kc, *lo)?
                    }
                    RelOp::Affine { mul, add } => {
                        if !allow_unseen_lo && !in_cone.contains_key(lo) {
                            continue;
                        }
                        let mc = cx.mk_const(mul)?;
                        let p = cx.c_bin(BinOp::Mul, *lo, mc)?;
                        if add.is_zero() {
                            p
                        } else {
                            let ac = cx.mk_const(add)?;
                            cx.c_bin(BinOp::Add, p, ac)?
                        }
                    }
                };
                if let Some((km, kv)) = known.get(hi).copied()
                    && !cx.is_const(r)
                {
                    merge_known(&mut known, r, km, kv);
                }
                repl.insert(*hi, r);
            }
            RelFact::Slice {
                hi,
                lo,
                mask,
                xor_diff,
            } => {
                if in_cone.contains_key(hi) {
                    slice_rels.push((*hi, *lo, *mask, *xor_diff));
                }
            }
        }
    }

    let mut nonzero_set: Vec<u32> = Vec::new();
    for &x in &gf.nonzero {
        if in_cone.contains_key(&x) {
            let target = repl.get(&x).copied().unwrap_or(x);
            if !cx.is_const(target) && !nonzero_set.contains(&target) {
                nonzero_set.push(target);
            }
        }
    }

    if repl.is_empty() && known.is_empty() && slice_rels.is_empty() && nonzero_set.is_empty() {
        return Ok(e);
    }

    // Bottom-up cone rebuild that applies full-node `repl`, local ring/xor simplification of
    // substituted terms, forward known-bit/nonzero folding, AND site-scoped `slice_rels` (only
    // rewriting `hi` inside consumers `u` whose demanded mask on `hi` lies inside `mask`, leaving
    // any unmasked reads of `hi` completely untouched!).
    let mut map: IdMap<u32, u32> = repl;
    for &u in &cone.order {
        visit()?;
        if map.contains_key(&u) {
            continue;
        }
        let nd = cx.node(u);
        let arity = nd.op.arity();
        // A shared argument may have been specialized through another consumer.
        if arity == 0 || cx.is_opaque_call(u) {
            continue;
        }
        let mut kids = [nd.a, nd.b, nd.c];
        let mut changed = false;
        for k in kids.iter_mut().take(arity) {
            if let Some(&m) = map.get(k) {
                changed |= m != *k;
                *k = m;
            }
        }
        let u_rebuilt = if changed {
            let r = cx.rebuild(u, kids)?;
            simplify_rebuilt(cx, r)?
        } else {
            u
        };
        let mut final_u = u_rebuilt;
        if !known.is_empty() || !nonzero_set.is_empty() {
            let (folded, out_kb) = fold_known_node(cx, final_u, &known, &nonzero_set)?;
            if let Some(f_id) = folded {
                final_u = f_id;
            } else if let Some((km, kv)) = out_kb {
                merge_known(&mut known, final_u, km, kv);
            }
        }
        if !slice_rels.is_empty()
            && let Some((operand, dem_mask)) = super::demanded::observed(cx, u_rebuilt)
        {
            for &(hi, lo, ref mask, ref xor_diff) in &slice_rels {
                visit()?;
                if operand == hi && bv_and(&dem_mask, &bv_not(mask)).is_zero() {
                    let lo_cur = map.get(&lo).copied().unwrap_or(lo);
                    let sub_xor = bv_and(xor_diff, &dem_mask);
                    let repl_op = if sub_xor.is_zero() {
                        lo_cur
                    } else if sub_xor == dem_mask {
                        cx.c_un(UnOp::Not, lo_cur)?
                    } else {
                        let kc = cx.mk_const(&sub_xor)?;
                        cx.c_bin(BinOp::Xor, lo_cur, kc)?
                    };
                    let und = cx.node(u_rebuilt);
                    let mut ukids = [und.a, und.b, und.c];
                    for k in ukids.iter_mut().take(und.op.arity()) {
                        if *k == operand {
                            *k = repl_op;
                        }
                    }
                    let r2 = cx.rebuild(u_rebuilt, ukids)?;
                    final_u = simplify_rebuilt(cx, r2)?;
                    break;
                }
            }
        }
        if final_u != u {
            map.insert(u, final_u);
        }
    }
    Ok(map.get(&e).copied().unwrap_or(e))
}

/// Specialize `arm` assuming 1-bit condition `cond == want` (for `Select` arms in `compares`).
pub(super) fn specialize_arm(
    cx: &mut Context,
    arm: u32,
    cond: u32,
    want: bool,
) -> Result<u32, Error> {
    let mut gf = GuardFacts::default();
    fixes(cx, cond, want, &mut gf, 0);
    if gf.conflict || gf.is_empty() {
        return Ok(arm);
    }
    put(cx, arm, &gf)
}

/// Specialize both `(t, f)` assuming `cond == want` (substituting relational representatives even
/// when `lo` was absent from one arm) to test whether `t` and `f` agree on the guarded branch.
pub(super) fn specialize_pair_under(
    cx: &mut Context,
    t: u32,
    f: u32,
    cond: u32,
    want: bool,
) -> Result<Option<(u32, u32)>, Error> {
    let mut gf = GuardFacts::default();
    fixes(cx, cond, want, &mut gf, 0);
    if gf.conflict || gf.is_empty() {
        return Ok(None);
    }
    if merge_bit_facts(&gf.bits).is_err() {
        return Ok(None);
    }
    let t_s = put_with(cx, t, &gf, true)?;
    let f_s = put_with(cx, f, &gf, true)?;
    Ok(Some((t_s, f_s)))
}

/// Specialize a 1-bit `And` (`want = true`) or `Or` (`want = false`) binary node by propagating
/// each side's bit/relational facts into its sibling (and detecting contradictory conjuncts/tautologous disjuncts).
pub(super) fn specialize_bool_bin(cx: &mut Context, n: u32) -> Result<Option<u32>, Error> {
    let nd = cx.node(n);
    let want = match nd.op {
        OpCode::And if nd.width == 1 => true,
        OpCode::Or if nd.width == 1 => false,
        _ => return Ok(None),
    };
    let mut terms: Vec<u32> = Vec::with_capacity(4);
    let mut stack = vec![nd.b, nd.a];
    while let Some(i) = stack.pop() {
        let m = cx.node(i);
        if m.op == nd.op && terms.len() + stack.len() < 8 {
            stack.push(m.b);
            stack.push(m.a);
        } else if !terms.contains(&i) {
            terms.push(i);
        }
    }
    if terms.len() < 2 {
        return Ok(None);
    }
    let mut per_term: Vec<GuardFacts> = Vec::with_capacity(terms.len());
    let mut all = GuardFacts::default();
    for &t in &terms {
        let mut gf = GuardFacts::default();
        fixes(cx, t, want, &mut gf, 0);
        if gf.conflict {
            return cx.mk_const_u64(1, u64::from(!want)).map(Some);
        }
        all.extend_from(&gf);
        per_term.push(gf);
    }
    if all.is_empty() {
        return Ok(None);
    }
    if merge_bit_facts(&all.bits).map_or(true, |m| has_nonzero_conflict(&m, &all.nonzero)) {
        return cx.mk_const_u64(1, u64::from(!want)).map(Some);
    }
    let op = if want { BinOp::And } else { BinOp::Or };
    // Specialize heavier terms first under the combined facts of all remaining terms.
    let mut order: Vec<usize> = (0..terms.len()).collect();
    order.sort_by_key(|&idx| core::cmp::Reverse(cx.meta[terms[idx] as usize].tree));
    let mut changed = false;
    let mut small_cones: Vec<Option<IdMap<u32, ()>>> = vec![None; terms.len()];
    let mut small_cmps: Vec<bool> = vec![false; terms.len()];
    if terms.len() > 8 {
        for (idx, &t) in terms.iter().enumerate() {
            if cx.meta[t as usize].tree <= 64 {
                use crate::engine::dispatch::bit;
                const CMP_BITS: u128 = bit(OpCode::Eq)
                    | bit(OpCode::Ne)
                    | bit(OpCode::Ult)
                    | bit(OpCode::Ule)
                    | bit(OpCode::Slt)
                    | bit(OpCode::Sle);
                let mut members = IdMap::default();
                let mut stack = vec![t];
                while let Some(id) = stack.pop() {
                    if members.insert(id, ()).is_some() {
                        continue;
                    }
                    stack.extend(cx.node(id).children());
                }
                small_cmps[idx] = cx.meta[t as usize].ops & CMP_BITS != 0;
                small_cones[idx] = Some(members);
            }
        }
    }
    let gf_touches = |cx: &Context, gf: &GuardFacts, members: &IdMap<u32, ()>, has_cmp: bool| {
        gf.bits.iter().any(|f| {
            members.contains_key(&f.x)
                || (has_cmp && {
                    let n = cx.node(f.x);
                    n.width == 1
                        && matches!(
                            n.op,
                            OpCode::Eq
                                | OpCode::Ne
                                | OpCode::Ult
                                | OpCode::Ule
                                | OpCode::Slt
                                | OpCode::Sle
                        )
                        && members.contains_key(&n.a)
                        && members.contains_key(&n.b)
                })
        }) || gf.nonzero.iter().any(|x| members.contains_key(x))
            || gf.rels.iter().any(|rel| match rel {
                RelFact::Disjoint { a, b } => members.contains_key(a) || members.contains_key(b),
                RelFact::Contained { subset, superset } => {
                    members.contains_key(subset) || members.contains_key(superset)
                }
                RelFact::Full { hi, .. } | RelFact::Slice { hi, .. } => members.contains_key(hi),
            })
    };
    for &idx in &order {
        if let Some(members) = &small_cones[idx]
            && !per_term
                .iter()
                .enumerate()
                .any(|(j, gf)| j != idx && gf_touches(cx, gf, members, small_cmps[idx]))
        {
            continue;
        }
        let mut others = GuardFacts::default();
        for (j, gf) in per_term.iter().enumerate() {
            if j != idx {
                others.extend_from(gf);
            }
        }
        if others.is_empty() {
            continue;
        }
        let t2 = put(cx, terms[idx], &others)?;
        if t2 != terms[idx] {
            terms[idx] = t2;
            let mut updated = GuardFacts::default();
            fixes(cx, t2, want, &mut updated, 0);
            if updated.conflict {
                return cx.mk_const_u64(1, u64::from(!want)).map(Some);
            }
            per_term[idx] = updated;
            small_cones[idx] = None;
            changed = true;
        }
    }
    if !changed {
        return Ok(None);
    }
    let mut out = terms[0];
    for &t in &terms[1..] {
        out = cx.c_bin(op, out, t)?;
    }
    Ok((out != n).then_some(out))
}

/// Specializes `e` under a set of 1-bit `guards` (and any symbol bit-facts deduced by `eff`)
/// that are known to hold. Returns:
/// - `Ok(Some(0_id))` when the guards/facts are contradictory (making any conjunction with `e` false),
/// - `Ok(Some(new_e))` when specialization rewrote `e`,
/// - `Ok(None)` when nothing changed or the visit cap was hit.
#[cfg(feature = "prove")]
pub(crate) fn specialize_under_guards(
    cx: &mut Context,
    e: u32,
    guards: &[u32],
    eff: &crate::Assumptions,
) -> Result<Option<u32>, Error> {
    let mut gf = GuardFacts::default();
    for &g in guards {
        fixes(cx, g, true, &mut gf, 0);
        if gf.conflict {
            return cx.mk_const_u64(1, 0).map(Some);
        }
    }
    // Also inject any symbol bit-facts that `eff` deduced (e.g. from external assumptions or
    // backward propagation through arithmetic/comparisons), so structural passes and opaque sweep
    // observe the pinned bits inside `e` directly.
    for &(expr, facts, _) in &eff.store.entries {
        if let Ok(id) = cx.id(expr)
            && cx.node(id).op == OpCode::Sym
        {
            let known = facts.known();
            let mask = bv_or(&known.known_zero(), &known.known_one());
            if !mask.is_zero() {
                gf.bits.push(Fact::exact(id, mask, known.known_one()));
            }
        }
    }
    if gf.is_empty() {
        return Ok(None);
    }
    if merge_bit_facts(&gf.bits).map_or(true, |m| has_nonzero_conflict(&m, &gf.nonzero)) {
        return cx.mk_const_u64(1, 0).map(Some);
    }
    enum SpecErr {
        Cap,
        Err(Error),
    }
    impl From<Error> for SpecErr {
        fn from(e: Error) -> Self {
            SpecErr::Err(e)
        }
    }
    let mut budget = 0usize;
    let mut cache = None;
    let res = put_in(cx, e, &gf, false, &mut cache, &mut || {
        budget += 1;
        if budget > 32768 {
            Err(SpecErr::Cap)
        } else {
            Ok(())
        }
    });
    match res {
        Ok(out) => Ok((out != e).then_some(out)),
        Err(SpecErr::Cap) => Ok(None),
        Err(SpecErr::Err(err)) => Err(err),
    }
}

/// Fast rejection before measuring or walking the root. Guarded products require a zero extension.
pub(in crate::engine) fn may_push(cx: &Context, root: u32) -> bool {
    use crate::engine::dispatch::bit;
    let ops = cx.meta[root as usize].ops;
    ops & (bit(OpCode::Select) | bit(OpCode::And)) != 0
        || (ops & bit(OpCode::Mul) != 0 && ops & bit(OpCode::Zext) != 0)
}

/// `root` with what each condition fixes put into the operands it guards (see the module),
/// or `None` when no condition fixes anything, or the root would grow past `max_new` nodes.
#[cfg_attr(not(feature = "mba"), allow(dead_code))]
pub(super) fn push(
    cx: &mut Context,
    root: u32,
    max_new: u32,
    visit: &mut impl FnMut() -> Result<(), super::Stop>,
) -> Result<Option<u32>, super::Stop> {
    const MAX_SPINE: usize = 128;
    let start = cx.len() as u32;
    let order = cx.try_simplification_order(&[root], visit)?;
    if !order.iter().any(|&id| {
        let nd = cx.node(id);
        nd.op == OpCode::Select || (nd.op == OpCode::And && nd.width == 1) || nd.op == OpCode::Mul
    }) {
        return Ok(None);
    }
    let mut and_uses: IdMap<u32, u32> = IdMap::default();
    let mut and_child_of_and: IdMap<u32, ()> = IdMap::default();
    if cx.node(root).op == OpCode::And && cx.wid(root) == 1 {
        *and_uses.entry(root).or_default() += 1;
    }
    for &id in &order {
        visit()?;
        if cx.is_opaque_call(id) {
            continue;
        }
        let nd = cx.node(id);
        let parent_is_and1 = nd.op == OpCode::And && nd.width == 1;
        for c in nd.children() {
            if cx.node(c).op == OpCode::And && cx.wid(c) == 1 {
                *and_uses.entry(c).or_default() += 1;
                if parent_is_and1 {
                    and_child_of_and.insert(c, ());
                }
            }
        }
    }
    let is_interior_and1 = |id: u32| -> bool {
        and_uses.get(&id).copied() == Some(1) && and_child_of_and.contains_key(&id)
    };

    let mut pushed: IdMap<u32, u32> = IdMap::default();
    let mut sites = 0usize;
    for i in order {
        visit()?;
        if cx.len() as u32 - start > max_new {
            return Ok(None);
        }
        if is_interior_and1(i) {
            continue;
        }
        let n = cx.node(i);
        let new = match n.op {
            OpCode::And if n.width == 1 => {
                // Flatten single-use 1-bit `And` spines so all sibling guards are merged once
                // and applied in a single substitution pass over heavy conjuncts instead of
                // re-substituting the sibling DAG at every binary `&` along the spine.
                let mut raw_leaves = Vec::new();
                let mut st = vec![n.b, n.a];
                while let Some(cur) = st.pop() {
                    if is_interior_and1(cur) && raw_leaves.len() + st.len() + 2 <= MAX_SPINE {
                        let cn = cx.node(cur);
                        st.push(cn.b);
                        st.push(cn.a);
                    } else {
                        raw_leaves.push(cur);
                    }
                }
                let mut leaves = Vec::with_capacity(raw_leaves.len());
                let mut folded_zero = false;
                for raw in raw_leaves {
                    let cur = cx.try_substitute_visible_ids(&[raw], &pushed, visit)?[0];
                    if let Some(cv) = cx.const_val(cur) {
                        if cv.is_zero() {
                            folded_zero = true;
                            break;
                        }
                        continue;
                    }
                    if !leaves.contains(&cur) {
                        leaves.push(cur);
                    }
                }
                if folded_zero {
                    cx.mk_const_u64(1, 0)?
                } else if leaves.is_empty() {
                    cx.mk_const_u64(1, 1)?
                } else if leaves.len() == 1 {
                    leaves[0]
                } else {
                    let mut leaf_facts: Vec<GuardFacts> = Vec::with_capacity(leaves.len());
                    let mut any_facts = false;
                    let mut conflict = false;
                    for &l in &leaves {
                        let mut lf = GuardFacts::default();
                        fixes_with(cx, l, true, &mut lf, 0, visit)?;
                        conflict |= lf.conflict;
                        any_facts |= !lf.is_empty();
                        leaf_facts.push(lf);
                    }
                    if conflict {
                        cx.mk_const_u64(1, 0)?
                    } else if !any_facts {
                        let mut iter = leaves.iter().copied();
                        let mut acc = iter.next().unwrap();
                        for l in iter {
                            acc = cx.c_bin(BinOp::And, acc, l)?;
                        }
                        if acc == i {
                            continue;
                        }
                        acc
                    } else {
                        let mut all_bits: Vec<Fact> = Vec::new();
                        let mut all_nonzero: Vec<u32> = Vec::new();
                        for lf in &leaf_facts {
                            all_bits.extend_from_slice(&lf.bits);
                            all_nonzero.extend_from_slice(&lf.nonzero);
                        }
                        if merge_bit_facts(&all_bits)
                            .map_or(true, |m| has_nonzero_conflict(&m, &all_nonzero))
                        {
                            cx.mk_const_u64(1, 0)?
                        } else {
                            let tier = |idx: usize| -> u8 {
                                let l = leaves[idx];
                                let lf = &leaf_facts[idx];
                                let fixes_sym =
                                    lf.bits
                                        .iter()
                                        .any(|f| f.x != l && cx.node(f.x).op == OpCode::Sym)
                                        || lf.rels.iter().any(|r| match r {
                                            RelFact::Disjoint { .. }
                                            | RelFact::Contained { .. } => false,
                                            RelFact::Full { hi, lo, .. }
                                            | RelFact::Slice { hi, lo, .. } => {
                                                cx.node(*hi).op == OpCode::Sym
                                                    || cx.node(*lo).op == OpCode::Sym
                                            }
                                        });
                                if fixes_sym {
                                    0
                                } else if lf.bits.iter().any(|f| f.x != l) || !lf.rels.is_empty() {
                                    1
                                } else {
                                    2
                                }
                            };
                            let mut perm: Vec<usize> = (0..leaves.len()).collect();
                            perm.sort_by_key(|&idx| {
                                let l = leaves[idx] as usize;
                                (tier(idx), cx.meta[l].height, cx.meta[l].tree, idx)
                            });
                            let mut rewritten = leaves.clone();
                            let mut prefix_facts = GuardFacts::default();
                            let mut any_changed = false;
                            for &idx in &perm {
                                if cx.len() as u32 - start > max_new {
                                    return Ok(None);
                                }
                                if !prefix_facts.is_empty() {
                                    let l2 = put_in(
                                        cx,
                                        leaves[idx],
                                        &prefix_facts,
                                        false,
                                        &mut None,
                                        visit,
                                    )?;
                                    if l2 != leaves[idx] {
                                        rewritten[idx] = l2;
                                        any_changed = true;
                                    }
                                }
                                prefix_facts.extend_from(&leaf_facts[idx]);
                            }
                            if !any_changed && perm.len() >= 2 {
                                let mut suffix_facts = GuardFacts::default();
                                for &idx in &perm[1..] {
                                    suffix_facts.extend_from(&leaf_facts[idx]);
                                }
                                let first = perm[0];
                                let l2 = put_in(
                                    cx,
                                    leaves[first],
                                    &suffix_facts,
                                    false,
                                    &mut None,
                                    visit,
                                )?;
                                if l2 != leaves[first] {
                                    rewritten[first] = l2;
                                    any_changed = true;
                                }
                            }
                            if !any_changed
                                && leaves.len() == 2
                                && leaves[0] == n.a
                                && leaves[1] == n.b
                            {
                                continue;
                            }
                            let mut iter = rewritten.into_iter();
                            let mut acc = iter.next().unwrap();
                            for l in iter {
                                acc = cx.c_bin(BinOp::And, acc, l)?;
                            }
                            if acc == i {
                                continue;
                            }
                            acc
                        }
                    }
                }
            }
            OpCode::Select => {
                let (mut ft, mut ff) = (GuardFacts::default(), GuardFacts::default());
                fixes_with(cx, n.a, true, &mut ft, 0, visit)?;
                fixes_with(cx, n.a, false, &mut ff, 0, visit)?;
                if ft.is_empty() && ff.is_empty() {
                    continue;
                }
                let c = cx.try_substitute_visible_ids(&[n.a], &pushed, visit)?[0];
                let (t, f) = (
                    cx.try_substitute_visible_ids(&[n.b], &pushed, visit)?[0],
                    cx.try_substitute_visible_ids(&[n.c], &pushed, visit)?[0],
                );
                let (mut t_cone, mut f_cone) = (None, None);
                let t2 = put_in(cx, t, &ft, false, &mut t_cone, visit)?;
                let f2 = put_in(cx, f, &ff, false, &mut f_cone, visit)?;
                if !ft.conflict
                    && !ft.is_empty()
                    && merge_bit_facts(&ft.bits).is_ok()
                    && put_in(cx, t, &ft, true, &mut t_cone, visit)?
                        == put_in(cx, f, &ft, true, &mut f_cone, visit)?
                {
                    f
                } else if !ff.conflict
                    && !ff.is_empty()
                    && merge_bit_facts(&ff.bits).is_ok()
                    && put_in(cx, t, &ff, true, &mut t_cone, visit)?
                        == put_in(cx, f, &ff, true, &mut f_cone, visit)?
                {
                    t
                } else if (t2, f2) == (t, f) {
                    continue;
                } else {
                    cx.c_select(c, t2, f2)?
                }
            }
            OpCode::Mul => {
                let zext_of = |e: u32| {
                    let m = cx.node(e);
                    (m.op == OpCode::Zext && cx.wid(m.a) == 1).then_some(m.a)
                };
                let (c, t) = match (zext_of(n.a), zext_of(n.b)) {
                    (Some(c), _) => (c, n.b),
                    (None, Some(c)) => (c, n.a),
                    _ => continue,
                };
                let mut fc = GuardFacts::default();
                fixes_with(cx, c, true, &mut fc, 0, visit)?;
                if fc.is_empty() {
                    continue;
                }
                let t1 = cx.try_substitute_visible_ids(&[t], &pushed, visit)?[0];
                let t2 = put_in(cx, t1, &fc, false, &mut None, visit)?;
                if t2 == t1 {
                    continue;
                }
                let z = if t == n.b { n.a } else { n.b };
                let z = cx.try_substitute_visible_ids(&[z], &pushed, visit)?[0];
                cx.c_bin(BinOp::Mul, z, t2)?
            }
            _ => continue,
        };
        pushed.insert(i, new);
        sites += 1;
        if sites >= MAX_SITES {
            break;
        }
    }
    if pushed.is_empty() {
        return Ok(None);
    }
    let r = cx.try_substitute_visible_ids(&[root], &pushed, visit)?[0];
    Ok((r != root).then_some(r))
}

/// The condition `root` is split on by [`sides`]: the one most of its selects (and `zext(c)`
/// factors) test, a condition and its complement counted as one, when one is tested twice.
#[cfg_attr(not(feature = "mba"), allow(dead_code))]
pub(super) fn most_tested(cx: &mut Context, root: u32) -> Result<Option<u32>, Error> {
    let order = cx.simplification_order(&[root]);
    let is_bool_root = cx.wid(root) == 1;
    let mut node_uses: IdMap<u32, u32> = IdMap::default();
    if is_bool_root {
        *node_uses.entry(root).or_default() += 1;
        for &id in &order {
            if cx.is_opaque_call(id) {
                continue;
            }
            for ch in cx.node(id).children() {
                *node_uses.entry(ch).or_default() += 1;
            }
        }
    }
    let mut uses: IdMap<u32, (u32, u32)> = IdMap::default();
    for &i in &order {
        let n = cx.node(i);
        let c = match n.op {
            OpCode::Select => n.a,
            OpCode::Zext if cx.wid(n.a) == 1 => n.a,
            _ => continue,
        };
        if cx.is_const(c) {
            continue;
        }
        // A comparison and its complement are one condition: the one with the smaller id.
        let c = match cx.node(c).op.as_cmp() {
            Some(_) => c.min(cx.c_un(UnOp::Not, c)?),
            None => c,
        };
        let fan = if is_bool_root {
            node_uses.get(&i).copied().unwrap_or(1).max(1)
        } else {
            1
        };
        let entry = uses.entry(c).or_default();
        entry.0 += 1;
        entry.1 += fan;
    }
    let sym_bits = |cx: &Context, c: u32| -> u32 {
        let mut ft = GuardFacts::default();
        fixes(cx, c, true, &mut ft, 0);
        if ft
            .bits
            .iter()
            .all(|f| cx.node(f.x).op != OpCode::Sym || count_ones(&f.mask) < 2)
        {
            ft = GuardFacts::default();
            fixes(cx, c, false, &mut ft, 0);
        }
        ft.bits
            .into_iter()
            .filter(|f| cx.node(f.x).op == OpCode::Sym && count_ones(&f.mask) >= 2)
            .map(|f| count_ones(&f.mask))
            .max()
            .unwrap_or(0)
    };
    Ok(uses
        .into_iter()
        .filter(|&(c, (sites, fan))| {
            sites >= 2 || (is_bool_root && fan >= 2 && sym_bits(cx, c) >= 2)
        })
        .max_by_key(|&(c, (sites, fan))| (sym_bits(cx, c) >= 2, sites, fan, std::cmp::Reverse(c)))
        .map(|(c, _)| c))
}

/// Whether `root` has at least two `select` sites — or a shared multi-reader `select` (`uses >= 2`)
/// after hoisting — guarded by a condition (or its complement) that fixes at least 2 bits of an
/// input symbol (`OpCode::Sym`).
#[cfg_attr(not(feature = "mba"), allow(dead_code))]
pub(super) fn has_sym_select_guard(cx: &mut Context, root: u32) -> bool {
    let order = cx.simplification_order(&[root]);
    let mut node_uses: IdMap<u32, u32> = IdMap::default();
    *node_uses.entry(root).or_default() += 1;
    for &id in &order {
        if cx.is_opaque_call(id) {
            continue;
        }
        for ch in cx.node(id).children() {
            *node_uses.entry(ch).or_default() += 1;
        }
    }
    let mut conds: Vec<(u32, u32)> = Vec::new();
    for &i in &order {
        let n = cx.node(i);
        if n.op != OpCode::Select || cx.is_const(n.a) {
            continue;
        }
        let c = n.a;
        let key = if cx.node(c).op == OpCode::Not {
            cx.node(c).a
        } else {
            c
        };
        let fan = node_uses.get(&i).copied().unwrap_or(1).max(1);
        if let Some(slot) = conds
            .iter_mut()
            .find(|(k, _)| *k == key || super::bitwise::complementary_conds(cx, *k, key))
        {
            slot.1 += fan;
        } else {
            conds.push((key, fan));
        }
    }
    conds.into_iter().any(|(c, count)| {
        if count < 2 {
            return false;
        }
        let mut f = GuardFacts::default();
        fixes(cx, c, true, &mut f, 0);
        if f.bits
            .iter()
            .any(|fx| cx.node(fx.x).op == OpCode::Sym && count_ones(&fx.mask) >= 2)
        {
            return true;
        }
        f = GuardFacts::default();
        fixes(cx, c, false, &mut f, 0);
        f.bits
            .iter()
            .any(|fx| cx.node(fx.x).op == OpCode::Sym && count_ones(&fx.mask) >= 2)
    })
}

/// `root` on either side of the condition [`most_tested`] picks: the condition, `root` with what
/// it fixes put in, and `root` with what its complement fixes put in (see [`put`]);
/// `select(c, t, f)` is `root`. `None` when no condition is tested twice, or neither side
/// changes.
#[cfg_attr(not(feature = "mba"), allow(dead_code))]
pub(super) fn sides(cx: &mut Context, root: u32) -> Result<Option<(u32, u32, u32)>, Error> {
    let Some(c) = most_tested(cx, root)? else {
        return Ok(None);
    };
    Ok(sides_on(cx, root, c)?.map(|(t, f)| (c, t, f)))
}

/// [`sides`] on the condition `c`: `root` where `c` holds and where it does not, at an input
/// where `c` holds the first is `root`'s value, at any other the second. `None` when neither
/// differs from `root`.
#[cfg_attr(not(feature = "mba"), allow(dead_code))]
pub(super) fn sides_on(cx: &mut Context, root: u32, c: u32) -> Result<Option<(u32, u32)>, Error> {
    let (mut ft, mut ff) = (GuardFacts::default(), GuardFacts::default());
    fixes(cx, c, true, &mut ft, 0);
    fixes(cx, c, false, &mut ff, 0);
    let (t, f) = (put(cx, root, &ft)?, put(cx, root, &ff)?);
    Ok((t != root || f != root).then_some((t, f)))
}

/// The most conditions a piece [`cut`] reads as a table may depend on.
const MAX_CASES: usize = 2;

/// What a node's value depends on, for [`cut`].
#[derive(Clone, Debug, PartialEq, Eq)]
enum Dep {
    /// An input other than a condition, or more than [`MAX_CASES`] conditions.
    Open,
    /// A condition: a 1-bit node of an open operand, named by its variable (see [`cut`]).
    Cond(u32),
    /// A function of these condition variables (sorted, none for a constant).
    Of(Vec<u32>),
}

impl Dep {
    /// The condition variables a parent reading this node depends on, or `None` when open.
    fn vars(&self) -> Option<&[u32]> {
        match self {
            Dep::Open => None,
            Dep::Cond(v) => Some(std::slice::from_ref(v)),
            Dep::Of(s) => Some(s),
        }
    }
}

/// `root` with every piece that depends on at most [`MAX_CASES`] conditions written as the
/// table of its values (see the module), or `None` when no piece is worth writing so. The
/// pieces' evaluations walk at most `fuel` nodes.
///
/// A condition is a 1-bit node with an operand that is not itself such a function. It and its
/// complement (`a != b` beside `a == b`) are one variable: the spelling met first, with the
/// other's value its negation. A piece is evaluated with the variables written as constants, which
/// the context folds to a constant for each case: the table is exact, at every input.
#[cfg_attr(not(feature = "mba"), allow(dead_code))]
pub(super) fn cut(cx: &mut Context, root: u32, fuel: u64) -> Result<Option<u32>, Error> {
    let order = cx.simplification_order(&[root]);
    let mut dep: IdMap<u32, Dep> = IdMap::default();
    // Each variable's complement spelling, and the variable such a spelling negates.
    let mut other: IdMap<u32, u32> = IdMap::default();
    let mut var_of: IdMap<u32, u32> = IdMap::default();
    for &i in &order {
        let n = cx.node(i);
        if cx.is_const(i) {
            dep.insert(i, Dep::Of(Vec::new()));
            continue;
        }
        if cx.is_opaque_call(i) {
            dep.insert(
                i,
                if n.width == 1 {
                    Dep::Cond(i)
                } else {
                    Dep::Open
                },
            );
            continue;
        }
        // Inputs, extension calls and floating point are not folded on constants: open.
        let mut d = if n.op == OpCode::Sym || n.op as u8 > OpCode::Select as u8 {
            None
        } else {
            Some(Vec::new())
        };
        for c in n.children() {
            match (&mut d, dep[&c].vars()) {
                (Some(s), Some(t)) => {
                    for &v in t {
                        if let Err(at) = s.binary_search(&v) {
                            s.insert(at, v);
                        }
                    }
                    if s.len() > MAX_CASES {
                        d = None;
                    }
                }
                _ => d = None,
            }
        }
        let d = match d {
            Some(s) => Dep::Of(s),
            None if n.width == 1 => match var_of.get(&i) {
                Some(&v) => Dep::Cond(v),
                None => {
                    if n.op.as_cmp().is_some() {
                        let not = cx.c_un(UnOp::Not, i)?;
                        if not != i {
                            other.insert(i, not);
                            var_of.insert(not, i);
                        }
                    }
                    Dep::Cond(i)
                }
            },
            None => Dep::Open,
        };
        dep.insert(i, d);
    }
    // The outermost pieces: functions of conditions read by the root or by a node that is not.
    let piece = |dep: &IdMap<u32, Dep>, i: u32| matches!(&dep[&i], Dep::Of(s) if !s.is_empty());
    let mut outer: Vec<u32> = Vec::new();
    for &i in &order {
        if piece(&dep, i) || cx.is_opaque_call(i) {
            continue;
        }
        for c in cx.node(i).children() {
            if piece(&dep, c) && !outer.contains(&c) {
                outer.push(c);
            }
        }
    }
    if piece(&dep, root) {
        outer.push(root);
    }
    // Pieces by the variables they depend on; each group is evaluated once per case.
    let mut groups: Vec<(Vec<u32>, Vec<u32>)> = Vec::new();
    for &i in &outer {
        let Dep::Of(s) = &dep[&i] else { continue };
        match groups.iter_mut().find(|(g, _)| g == s) {
            Some((_, ps)) => ps.push(i),
            None => groups.push((s.clone(), vec![i])),
        }
    }
    let mut repl: IdMap<u32, u32> = IdMap::default();
    let mut walked = 0u64;
    for (vars, pieces) in groups {
        let cases = 1usize << vars.len();
        // A piece is written as its table only when that is smaller by a margin: a table has
        // at most `cases - 1` selects, and a small piece is the plainer spelling.
        let inner = interior(cx, &dep, &pieces);
        let size: usize = inner.iter().map(|&(n, _)| n).sum();
        walked += (size * cases) as u64;
        if walked > fuel {
            break;
        }
        let (pieces, noisy): (Vec<u32>, Vec<bool>) = pieces
            .into_iter()
            .zip(inner)
            .filter(|&(_, (n, _))| n >= cases + 2)
            .map(|(p, (_, noisy))| (p, noisy))
            .unzip();
        if pieces.is_empty() {
            continue;
        }
        let mut values: Vec<Vec<u32>> = Vec::with_capacity(cases);
        let (zero, one) = (cx.mk_const_u64(1, 0)?, cx.mk_const_u64(1, 1)?);
        for case in 0..cases {
            let mut at: IdMap<u32, u32> = IdMap::default();
            for (j, &v) in vars.iter().enumerate() {
                let set = case >> j & 1 == 1;
                at.insert(v, if set { one } else { zero });
                if let Some(&o) = other.get(&v) {
                    at.insert(o, if set { zero } else { one });
                }
            }
            values.push(cx.substitute_visible_ids(&pieces, &at)?);
        }
        for (k, &p) in pieces.iter().enumerate() {
            if values.iter().any(|vs| !cx.is_const(vs[k])) {
                continue;
            }
            // Bits placed by conditions (`zext(c1) << 2 | zext(c2) << 6`, a flags word) are
            // the form the MBA phase reads best: kept, unless every case is one value.
            if !noisy[k] && values.iter().any(|vs| vs[k] != values[0][k]) {
                continue;
            }
            let t = table(cx, &vars, |case| values[case][k], 0, 0)?;
            if t != p {
                repl.insert(p, t);
            }
        }
    }
    if repl.is_empty() {
        return Ok(None);
    }
    let r = cx.substitute_visible_ids(&[root], &repl)?[0];
    Ok((r != root).then_some(r))
}

/// Per piece, the nodes it is made of above its conditions (constants left out), and whether
/// any of them does more than place bits: arithmetic, a rotate, or a shift by a variable.
fn interior(cx: &Context, dep: &IdMap<u32, Dep>, pieces: &[u32]) -> Vec<(usize, bool)> {
    let mut seen: IdMap<u32, ()> = IdMap::default();
    pieces
        .iter()
        .map(|&p| {
            seen.clear();
            let mut noisy = false;
            let mut stack = vec![p];
            while let Some(i) = stack.pop() {
                if cx.is_const(i)
                    || !matches!(dep.get(&i), Some(Dep::Of(_)))
                    || seen.insert(i, ()).is_some()
                {
                    continue;
                }
                let n = cx.node(i);
                noisy |= match n.op {
                    OpCode::Not
                    | OpCode::And
                    | OpCode::Or
                    | OpCode::Xor
                    | OpCode::Zext
                    | OpCode::Sext
                    | OpCode::Extract
                    | OpCode::Concat
                    | OpCode::Select => false,
                    OpCode::Shl | OpCode::LShr => !cx.is_const(n.b),
                    op => op.as_cmp().is_none(),
                };
                stack.extend(n.children());
            }
            (seen.len(), noisy)
        })
        .collect()
}

/// The table of `value` (by case: variable `j` set is bit `j`) over `vars` from variable
/// `j` on, in the case `case` so far.
fn table(
    cx: &mut Context,
    vars: &[u32],
    value: impl Fn(usize) -> u32 + Copy,
    j: usize,
    case: usize,
) -> Result<u32, Error> {
    if j == vars.len() {
        return Ok(value(case));
    }
    let set = table(cx, vars, value, j + 1, case | 1 << j)?;
    let unset = table(cx, vars, value, j + 1, case)?;
    cx.c_select(vars[j], set, unset)
}

/// The most pairs of nodes [`join`] merges.
const MAX_JOINED: usize = 4096;

/// The deepest [`join`] follows two sides.
const MAX_JOIN_DEPTH: u32 = 512;

/// `select(c, t, f)` with the choice written as far down as the two sides are one operator
/// over operands of the same widths: `select(c, a * k1 + b, a * k2 + b)` is
/// `a * select(c, k1, k2) + b`. Equal to the select at every input: where `c` holds every
/// merged operand is `t`'s, elsewhere `f`'s. A shift or a rotation keeps its amount (two
/// amounts are two operations), and at most [`MAX_JOINED`] pairs of nodes are merged; past
/// that, and where the sides differ in operator, the select is written.
#[cfg_attr(not(feature = "mba"), allow(dead_code))]
pub(super) fn join(cx: &mut Context, c: u32, t: u32, f: u32) -> Result<u32, Error> {
    fn go(
        cx: &mut Context,
        c: u32,
        (x, y): (u32, u32),
        memo: &mut std::collections::HashMap<(u32, u32), u32>,
        depth: u32,
    ) -> Result<u32, Error> {
        if x == y {
            return Ok(x);
        }
        if let Some(&m) = memo.get(&(x, y)) {
            return Ok(m);
        }
        let (nx, ny) = (cx.node(x), cx.node(y));
        let plain = nx.op.as_un().is_some()
            || nx.op.as_bin().is_some()
            || nx.op.as_cmp().is_some()
            || matches!(
                nx.op,
                OpCode::Zext | OpCode::Sext | OpCode::Extract | OpCode::Concat | OpCode::Select
            );
        let kx: Vec<u32> = nx.children().collect();
        let mut ky: Vec<u32> = ny.children().collect();
        // A commutative operator's operands, paired so that equal ones meet.
        if nx.op.as_bin().is_some_and(BinOp::is_commutative)
            && ky.len() == 2
            && kx[0] != ky[0]
            && kx[1] != ky[1]
            && (kx[0] == ky[1] || kx[1] == ky[0])
        {
            ky.swap(0, 1);
        }
        let amount = matches!(
            nx.op,
            OpCode::Shl | OpCode::LShr | OpCode::AShr | OpCode::RotL | OpCode::RotR
        );
        let same = plain
            && nx.op == ny.op
            && nx.width == ny.width
            && nx.aux == ny.aux
            && kx.len() == ky.len()
            && (nx.op != OpCode::Extract || nx.b == ny.b)
            && (!amount || kx[1] == ky[1])
            && kx.iter().zip(&ky).all(|(&a, &b)| cx.wid(a) == cx.wid(b))
            && memo.len() < MAX_JOINED
            && depth < MAX_JOIN_DEPTH;
        let out = if same {
            // (An extract keeps its offset in the second field.)
            let mut kids = [nx.a, nx.b, nx.c];
            for (k, (&a, &b)) in kx.iter().zip(&ky).enumerate() {
                kids[k] = go(cx, c, (a, b), memo, depth + 1)?;
            }
            cx.rebuild(x, kids)?
        } else {
            cx.c_select(c, x, y)?
        };
        memo.insert((x, y), out);
        Ok(out)
    }
    let mut memo = std::collections::HashMap::new();
    go(cx, c, (t, f), &mut memo, 0)
}

#[cfg(test)]
mod budget_tests {
    use super::*;
    use crate::engine::{Budget, End, Engine, Exhausted, Run, Strategy};

    #[test]
    fn shared_guard_scans_revisit_only_for_a_shorter_path_or_a_different_polarity() {
        let mut cx = Context::new();
        let x = cx.symbol("x", Width::W1).unwrap().index();
        let y = cx.symbol("y", Width::W1).unwrap().index();
        let (mut prev, mut cur) = (x, y);
        for _ in 0..21 {
            let next = cx.mk(Node::new(OpCode::And, 1, cur, prev, 0)).unwrap();
            (prev, cur) = (cur, next);
        }
        let mut calls = 0;
        let mut facts = GuardFacts::default();
        fixes_with(&cx, cur, true, &mut facts, 0, &mut || {
            calls += 1;
            Ok::<_, ()>(())
        })
        .unwrap();
        // The unfolded traversal visits over 50,000 nodes, including its depth cutoffs.
        assert!(calls < 400, "{calls} guard visits");
        assert!(facts.bits.iter().any(|f| f.x == x && !f.value.is_zero()));
        assert!(facts.bits.iter().any(|f| f.x == y && !f.value.is_zero()));

        // After the shared subtree has been scanned under true, !x must still
        // contribute x = 0 so the contradictory conjunction can be recognized.
        let not_x = cx.c_un(UnOp::Not, x).unwrap();
        let conflict = cx.mk(Node::new(OpCode::And, 1, cur, not_x, 0)).unwrap();
        let mut facts = GuardFacts::default();
        fixes(&cx, conflict, true, &mut facts, 0);
        assert!(merge_bit_facts(&facts.bits).is_err());
    }

    #[test]
    fn context_push_charges_nested_selects_even_when_every_guard_misses() {
        let engine = Engine::builder()
            .strategy(Strategy::new("context", vec![]).with_context_push(true))
            .build()
            .unwrap();
        let mut cx = Context::new();
        let zero = cx.zero(Width::W8).unwrap();
        let mut guards = Vec::new();
        for i in 0..64 {
            let g = cx.symbol(format!("g{i}"), Width::W8).unwrap();
            guards.push(cx.eq(g, zero).unwrap());
            cx.ne(g, zero).unwrap();
        }
        let mut root = cx.symbol("x", Width::W8).unwrap();
        for (i, guard) in guards.into_iter().enumerate() {
            let arm = cx.symbol(format!("a{i}"), Width::W8).unwrap();
            root = cx.select(guard, root, arm).unwrap();
        }
        cx.dag_size(&[root], u32::MAX).unwrap();
        for cap in [0, 7, 3500] {
            let budget = Budget::UNLIMITED.with_new_nodes(0).with_pass_work(cap);
            let out = engine
                .run(&mut cx, &[root], Run::default().with_per_call(budget))
                .unwrap();
            assert_eq!(out.roots[0].end, End::BudgetTerminated(Exhausted::PassWork));
            assert_eq!(out.roots[0].expr, root);
            assert_eq!(out.stats.pass_work, cap);
        }
        let out = engine
            .run(
                &mut cx,
                &[root],
                Run::default().with_per_call(Budget::UNLIMITED),
            )
            .unwrap();
        assert_eq!(out.roots[0].end, End::Completed);
        assert_eq!(out.roots[0].expr, root);
        assert!(out.stats.pass_work > 3500);
    }

    #[test]
    fn context_bound_facts_fold_extract_rotl_and_nonzero_select() {
        use crate::ParseOptions;

        let opt = ParseOptions::width(Width::W64);
        let engine = Engine::builder()
            .builtin()
            .strategy(Strategy::deobfuscate())
            .build()
            .unwrap();

        for (src, expected) in [
            (
                "select(x <u 0x100000000, extract<32, 1>(x), y:1)",
                "select(x <u 0x100000000, 0, y)",
            ),
            (
                "select(0 <=s x, ~(rotl(x, 51) & 0x4000000000000), 0)",
                "sext<64>(0 <=s x)",
            ),
            (
                "select(x <s 1, 0, select(x == 0, 1, x))",
                "select(x <s 1, 0, x)",
            ),
            (
                "select(x <=u 0xffffffff, extract<32, 8>(x), y:8)",
                "select(0xffffffff <u x, y, 0)",
            ),
            (
                "select(x <s 0, ~(rotl(x, 51) & 0x4000000000000), 0)",
                "select(x <s 0, 0xfffbffffffffffff:64, 0)",
            ),
            (
                "select(1 <=s x, select(x == 0, 1, x), 0)",
                "select(1 <=s x, x, 0)",
            ),
        ] {
            let mut cx = Context::new();
            let e = cx.parse(src, &opt).unwrap();
            let out = engine
                .run(
                    &mut cx,
                    &[e],
                    Run::default().with_per_call(Budget::fuel(1 << 14)),
                )
                .unwrap();
            let got = cx.display(out.roots[0].expr).to_string();
            assert_eq!(got, expected, "input: {src}");
        }

        // Direct `specialize_arm` check: `~(rotl(x, 51) & 0x4000000000000)` folds to `-1` under `0 <=s x`.
        {
            let mut cx = Context::new();
            let sel = cx
                .parse("select(0 <=s x, ~(rotl(x, 51) & 0x4000000000000), 0)", &opt)
                .unwrap()
                .index();
            let sn = cx.node(sel);
            let arm = specialize_arm(&mut cx, sn.b, sn.a, true).unwrap();
            assert_eq!(cx.const_val(arm), Some(BitVec::ones(Width::W64)));
        }

        // Soundness check: `x <u 0x100000000` must NOT fold bit 31, and `x <s 1` (true arm)
        // includes `x == 0`, so `select(x == 0, 1, x)` must NOT drop the `x == 0` guard there.
        for (src, forbidden) in [
            (
                "select(x <u 0x100000000, extract<31, 1>(x), y:1)",
                "select(x <u 0x100000000, 0, y)",
            ),
            (
                "select(x <s 1, select(x == 0, 1, x), 0)",
                "select(x <s 1, x, 0)",
            ),
        ] {
            let mut cx = Context::new();
            let e = cx.parse(src, &opt).unwrap();
            let out = engine
                .run(
                    &mut cx,
                    &[e],
                    Run::default().with_per_call(Budget::fuel(1 << 14)),
                )
                .unwrap();
            let got = cx.display(out.roots[0].expr).to_string();
            assert_ne!(got, forbidden, "unsound fold on {src}: got {got}");
        }
    }
}
