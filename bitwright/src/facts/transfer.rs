//! Transfer functions: facts of an operator's result from facts of its operands.
//!
//! Every function here must be sound: for every concrete operand tuple inside the operands'
//! facts, the concrete result must be inside the returned facts. The suite in `tests.rs`
//! checks this exhaustively at small widths against the reference evaluator. Precision is
//! best-effort; `Facts::top` is always a correct answer.

use super::Facts;
use super::known;
use super::known::{
    KnownBits, bv_add, bv_and, bv_lshr, bv_not, bv_or, bv_shl, bv_xor, count_ones, high_mask,
    leading_zeros, low_mask, trailing_zeros,
};
use super::range::{SRange, URange, gcd, rem, sle, slt, ule, ult};
use crate::ops::{BinOp, CmpOp, UnOp};
use crate::{BitVec, Width};

/// The operator whose result facts are being computed.
#[derive(Clone, Copy, Debug)]
pub(crate) enum TOp {
    Const(BitVec),
    /// A value about which nothing is known (a symbol).
    Top(Width),
    Un(UnOp),
    Bin(BinOp),
    Cmp(CmpOp),
    Zext(Width),
    Sext(Width),
    Extract {
        lo: u16,
        width: Width,
    },
    Concat,
    Select,
    /// A floating-point operation.
    Fp(crate::fp::node::Desc),
}

fn small(w: Width, v: u64) -> BitVec {
    BitVec::wrapping_from_u64(w, v)
}

// ----- strides ---------------------------------------------------------------------------------

/// A stride dividing `g` that fits in 64 bits: `g` itself, or its largest power of two that fits.
fn fit(g: u128) -> u64 {
    u64::try_from(g).unwrap_or(1 << g.trailing_zeros().min(63))
}

fn gcd128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// A stride of `stride · 2^c` (0 stays 0).
fn stride_shl(stride: u64, c: u32) -> u64 {
    if stride == 0 {
        0
    } else if c < 64 && u128::from(stride) << c <= u128::from(u64::MAX) {
        stride << c
    } else {
        1 << (stride.trailing_zeros() + c).min(63)
    }
}

/// `2^c mod m` (`m >= 1`).
fn pow2_mod(c: u32, m: u64) -> u64 {
    let m = u128::from(m);
    let mut r = 1 % m;
    for _ in 0..c {
        r = (r * 2) % m;
    }
    r as u64
}

/// `[lo, hi]` by `stride`, or the plain interval if that is not a strided interval.
fn strided(lo: BitVec, hi: BitVec, stride: u64, full: URange) -> URange {
    URange::strided(lo, hi, stride)
        .or_else(|| URange::new(lo, hi))
        .unwrap_or(full)
}

/// The facts of a value in `[lo, hi]` (unsigned), with known bits from the common prefix.
fn from_urange(lo: BitVec, hi: BitVec) -> Facts {
    let w = lo.width();
    Facts::reduce(
        KnownBits::unknown(w),
        URange::new(lo, hi).unwrap_or(URange::full(w)),
        SRange::full(w),
    )
    .unwrap_or_else(|| Facts::top(w))
}

// ----- known-bits helpers ----------------------------------------------------------------------

/// Known bits of `a + b + carry_in` (LLVM's computeForAddCarry, width-generic).
/// The mask of a word-sized width (1 to 64 bits).
#[inline]
fn wmask(w: Width) -> u64 {
    u64::MAX >> (64 - w.bits())
}

/// The value of a `BitVec` of at most 64 bits, as a word.
#[inline]
fn word(v: &BitVec) -> u64 {
    v.limbs()[0]
}

/// A word as a `BitVec` of `w` (at most 64) bits; `v` already fits.
#[inline]
fn bv(w: Width, v: u64) -> BitVec {
    BitVec::from_canonical_u64(w, v)
}

/// Known bits from word masks (disjoint, within the width).
#[inline]
fn kb(w: Width, zero: u64, one: u64) -> KnownBits {
    KnownBits::from_masks(bv(w, zero), bv(w, one))
}

/// [`kb_add_carry_wide`] on the words of widths up to 64 (known zero and one bits of each
/// operand): the same formula, masked to the width.
#[inline]
fn add_carry_words(a: (u64, u64), b: (u64, u64), carry_one: bool, m: u64) -> (u64, u64) {
    let ((az, ao), (bz, bo)) = (a, b);
    let carry = u64::from(carry_one);
    let possible_sum_zero = (!az & m).wrapping_add(!bz & m).wrapping_add(carry) & m;
    let possible_sum_one = ao.wrapping_add(bo).wrapping_add(carry) & m;
    let carry_known_zero = !(possible_sum_zero ^ az ^ bz) & m;
    let carry_known_one = possible_sum_one ^ ao ^ bo;
    let known = (az | ao) & (bz | bo) & (carry_known_zero | carry_known_one);
    (!possible_sum_zero & known, possible_sum_one & known)
}

/// [`add_carry_words`] of known bits.
fn kb_add_carry_word(a: &KnownBits, b: &KnownBits, carry_one: bool, m: u64) -> (u64, u64) {
    let w = |k: &KnownBits| (word(&k.known_zero()), word(&k.known_one()));
    add_carry_words(w(a), w(b), carry_one, m)
}

fn kb_add_carry(a: &KnownBits, b: &KnownBits, carry_one: bool) -> KnownBits {
    let w = a.width();
    if w.bits() <= 64 {
        let (z, o) = kb_add_carry_word(a, b, carry_one, wmask(w));
        return kb(w, z, o);
    }
    kb_add_carry_wide(a, b, carry_one)
}

/// Returns `(carry_known_zero, carry_known_one)` bit masks for `a + b + carry_one` at any width
/// `1..=512`. Bit `j` of `carry_known_zero` (resp. `carry_known_one`) is `1` iff the carry into
/// bit `j` is guaranteed `0` (resp. `1`) for all values compatible with `a` and `b`.
pub(crate) fn add_carry_known(a: &KnownBits, b: &KnownBits, carry_one: bool) -> (BitVec, BitVec) {
    let w = a.width();
    let carry = if carry_one {
        BitVec::one(w)
    } else {
        BitVec::zero(w)
    };
    let possible_sum_zero = bv_add(&bv_add(&a.umax(), &b.umax()), &carry);
    let possible_sum_one = bv_add(&bv_add(&a.umin(), &b.umin()), &carry);
    let carry_known_zero = bv_not(&bv_xor(
        &bv_xor(&possible_sum_zero, &a.known_zero()),
        &b.known_zero(),
    ));
    let carry_known_one = bv_xor(&bv_xor(&possible_sum_one, &a.known_one()), &b.known_one());
    (carry_known_zero, carry_known_one)
}

fn kb_add_carry_wide(a: &KnownBits, b: &KnownBits, carry_one: bool) -> KnownBits {
    let w = a.width();
    let carry = if carry_one {
        BitVec::one(w)
    } else {
        BitVec::zero(w)
    };
    let possible_sum_zero = bv_add(&bv_add(&a.umax(), &b.umax()), &carry);
    let possible_sum_one = bv_add(&bv_add(&a.umin(), &b.umin()), &carry);
    let (carry_known_zero, carry_known_one) = add_carry_known(a, b, carry_one);
    let known = bv_and(
        &bv_and(&a.known(), &b.known()),
        &bv_or(&carry_known_zero, &carry_known_one),
    );
    KnownBits::from_masks(
        bv_and(&bv_not(&possible_sum_zero), &known),
        bv_and(&possible_sum_one, &known),
    )
}

fn kb_not(a: &KnownBits) -> KnownBits {
    KnownBits::from_masks(a.known_one(), a.known_zero())
}

fn kb_mul_word(a: (u64, u64), b: (u64, u64), w: Width) -> (u64, u64) {
    let ((az, ao), (bz, bo)) = (a, b);
    let wb = u32::from(w.bits());
    let m = wmask(w);
    let may_a = !az & m;
    let may_b = !bz & m;
    let tza = if may_a == 0 {
        wb
    } else {
        may_a.trailing_zeros()
    };
    let tzb = if may_b == 0 {
        wb
    } else {
        may_b.trailing_zeros()
    };
    let tz = (tza + tzb).min(wb);
    let unk_a = !(az | ao) & m;
    let unk_b = !(bz | bo) & m;
    let ka = if unk_a == 0 {
        wb
    } else {
        unk_a.trailing_zeros()
    };
    let kb_len = if unk_b == 0 {
        wb
    } else {
        unk_b.trailing_zeros()
    };
    let k = ka.min(kb_len);
    let low = if k == 0 {
        0
    } else if k >= 64 {
        u64::MAX
    } else {
        (1u64 << k) - 1
    };
    let p = (ao & low).wrapping_mul(bo & low) & m;
    let low_tz = if tz == 0 {
        0
    } else if tz >= 64 {
        u64::MAX
    } else {
        (1u64 << tz) - 1
    };
    let mut one = p & low;
    let mut zero = (low_tz | (!p & low)) & !one & m;

    let ca = may_a.count_ones();
    let cb = may_b.count_ones();
    let ((lz, lo_one), ro_one, mut may_rhs, cnt) = if cb <= ca {
        ((az, ao), bo, may_b, cb)
    } else {
        ((bz, bo), ao, may_a, ca)
    };
    if (1..=8).contains(&cnt) {
        let mut acc = (m, 0u64);
        while may_rhs != 0 {
            let shift = may_rhs.trailing_zeros();
            may_rhs &= may_rhs - 1;
            let low_s = if shift == 0 { 0 } else { (1u64 << shift) - 1 };
            let sz = ((lz << shift) & m) | low_s;
            let so = if (ro_one >> shift) & 1 != 0 {
                (lo_one << shift) & m
            } else {
                0
            };
            acc = add_carry_words(acc, (sz, so), false, m);
        }
        let mz = zero | acc.0;
        let mo = one | acc.1;
        if mz & mo == 0 {
            (zero, one) = (mz, mo);
        }
    }
    (zero, one)
}

fn kb_mul_wide(a: &KnownBits, b: &KnownBits) -> KnownBits {
    let w = a.width();
    let wb = u32::from(w.bits());
    let tz = (a.trailing_known_zeros() + b.trailing_known_zeros()).min(wb);
    let k = a.known_low_prefix().min(b.known_low_prefix());
    let low = low_mask(w, k);
    let p = BitVec::bin_unchecked(
        BinOp::Mul,
        &bv_and(&a.known_one(), &low),
        &bv_and(&b.known_one(), &low),
    );
    let zero = bv_or(&low_mask(w, tz), &bv_and(&bv_not(&p), &low));
    let one = bv_and(&p, &low);
    // Bits below `tz` are zero in both descriptions, so they agree.
    let base = KnownBits::from_masks(bv_and(&zero, &bv_not(&one)), one);

    // Sparse shift-and-add refinement: when either factor has at most 8 possible-one bits
    // (`may_rhs = ~rhs.known_zero()`), `lhs * rhs = sum_{j in may_rhs} (rhs[j] ? lhs << j : 0)`.
    // Summing those partial products via `kb_add_carry` preserves interior known-zero gaps and
    // non-overlapping partial-product bits across all widths.
    let may_a = a.maybe_one();
    let may_b = b.maybe_one();
    let ca = count_ones(&may_a);
    let cb = count_ones(&may_b);
    let (lhs, rhs, may_rhs, cnt) = if cb <= ca {
        (a, b, may_b, cb)
    } else {
        (b, a, may_a, ca)
    };
    if (1..=8).contains(&cnt) {
        let mut acc = KnownBits::constant(&BitVec::zero(w));
        for (li, &limb) in may_rhs.limbs().iter().enumerate() {
            let mut m = limb;
            while m != 0 {
                let bit = m.trailing_zeros();
                m &= m - 1;
                let shift = (li as u32) * 64 + bit;
                if shift >= wb {
                    break;
                }
                let shifted = kb_shift_const_wide(BinOp::Shl, lhs, shift);
                let term = if rhs.known_one().bit(shift as u16) == Some(true) {
                    shifted
                } else {
                    KnownBits::from_masks(shifted.known_zero(), BitVec::zero(w))
                };
                acc = kb_add_carry_wide(&acc, &term, false);
            }
        }
        return base.meet(&acc).unwrap_or(base);
    }
    base
}

fn kb_shift_const_word(op: BinOp, (az, ao): (u64, u64), w: Width, c: u32) -> (u64, u64) {
    let wb = u32::from(w.bits());
    let m = wmask(w);
    match op {
        BinOp::Shl => {
            if c >= wb {
                return (m, 0);
            }
            let low_c = if c == 0 { 0 } else { (1u64 << c) - 1 };
            (((az << c) & m) | low_c, (ao << c) & m)
        }
        BinOp::LShr => {
            if c >= wb {
                return (m, 0);
            }
            let high_c = if c == 0 { 0 } else { !(m >> c) & m };
            ((az >> c) | high_c, ao >> c)
        }
        BinOp::AShr => {
            let c = c.min(wb - 1);
            let sign = 1u64 << (wb - 1);
            let high_c = if c == 0 { 0 } else { !(m >> c) & m };
            let (mut zero, mut one) = (az >> c, ao >> c);
            if az & sign != 0 {
                zero |= high_c;
            } else if ao & sign != 0 {
                one |= high_c;
            }
            (zero, one)
        }
        BinOp::RotL | BinOp::RotR => {
            let r = c % wb;
            let k = if op == BinOp::RotL { r } else { (wb - r) % wb };
            if k == 0 {
                (az, ao)
            } else {
                let rot = |v: u64| ((v << k) | (v >> (wb - k))) & m;
                (rot(az), rot(ao))
            }
        }
        _ => (0, 0),
    }
}

fn kb_shift_const(op: BinOp, a: &KnownBits, c: u32) -> KnownBits {
    let w = a.width();
    if w.bits() <= 64 {
        let (z, o) = kb_shift_const_word(op, (word(&a.known_zero()), word(&a.known_one())), w, c);
        return kb(w, z, o);
    }
    kb_shift_const_wide(op, a, c)
}

fn kb_shift_const_wide(op: BinOp, a: &KnownBits, c: u32) -> KnownBits {
    let w = a.width();
    let wb = u32::from(w.bits());
    match op {
        BinOp::Shl => {
            if c >= wb {
                return KnownBits::constant(&BitVec::zero(w));
            }
            KnownBits::from_masks(
                bv_or(&bv_shl(&a.known_zero(), c), &low_mask(w, c)),
                bv_shl(&a.known_one(), c),
            )
        }
        BinOp::LShr => {
            if c >= wb {
                return KnownBits::constant(&BitVec::zero(w));
            }
            KnownBits::from_masks(
                bv_or(&bv_lshr(&a.known_zero(), c), &high_mask(w, c)),
                bv_lshr(&a.known_one(), c),
            )
        }
        BinOp::AShr => {
            let c = c.min(wb - 1);
            let sign = a.bit(w.bits() - 1);
            let (mut zero, mut one) = (bv_lshr(&a.known_zero(), c), bv_lshr(&a.known_one(), c));
            match sign {
                Some(false) => zero = bv_or(&zero, &high_mask(w, c)),
                Some(true) => one = bv_or(&one, &high_mask(w, c)),
                None => {}
            }
            KnownBits::from_masks(zero, one)
        }
        BinOp::RotL | BinOp::RotR => {
            let r = c % wb;
            let k = if op == BinOp::RotL { r } else { (wb - r) % wb };
            let rot = |m: &BitVec| BitVec::bin_unchecked(BinOp::RotL, m, &small(w, u64::from(k)));
            KnownBits::from_masks(rot(&a.known_zero()), rot(&a.known_one()))
        }
        _ => KnownBits::unknown(w),
    }
}

// ----- per-operator transfers ------------------------------------------------------------------

fn unary(op: UnOp, a: &Facts) -> Facts {
    let w = a.width();
    let wb = u64::from(w.bits());
    match op {
        UnOp::Not => {
            // ~x = ones − x: the order reverses, the spacing stays.
            let u = URange::strided(
                bv_not(&a.urange.hi()),
                bv_not(&a.urange.lo()),
                a.urange.stride(),
            );
            let s = SRange::new(bv_not(&a.srange.hi()), bv_not(&a.srange.lo()));
            Facts::reduce(
                kb_not(&a.known),
                u.unwrap_or(URange::full(w)),
                s.unwrap_or(SRange::full(w)),
            )
            .unwrap_or_else(|| Facts::top(w))
        }
        UnOp::Neg => {
            let known = kb_add_carry(
                &kb_not(&a.known),
                &KnownBits::constant(&BitVec::zero(w)),
                true,
            );
            let neg = |v: &BitVec| BitVec::un_unchecked(UnOp::Neg, v);
            let u = if a.urange.lo().is_zero() && a.urange.hi().is_zero() {
                URange::constant(&BitVec::zero(w))
            } else if !a.urange.lo().is_zero() {
                // −x = 2^W − x for x ≠ 0: the order reverses, the spacing stays.
                strided(
                    neg(&a.urange.hi()),
                    neg(&a.urange.lo()),
                    a.urange.stride(),
                    URange::full(w),
                )
            } else {
                URange::full(w)
            };
            let s = if a.srange.lo() != BitVec::smin(w) {
                SRange::new(neg(&a.srange.hi()), neg(&a.srange.lo())).unwrap_or(SRange::full(w))
            } else {
                SRange::full(w)
            };
            Facts::reduce(known, u, s).unwrap_or_else(|| Facts::top(w))
        }
        UnOp::Popcnt => {
            let mut lo = u64::from(count_ones(&a.known.known_one()));
            if !a.urange.lo().is_zero() {
                lo = lo.max(1);
            }
            let hi_kb = wb - u64::from(count_ones(&a.known.known_zero()));
            let hi_u = u64::from(max_popcnt_le(&a.urange.hi()));
            let hi = hi_kb.min(hi_u);
            from_urange(small(w, lo), small(w, hi.max(lo)))
        }
        UnOp::Clz => {
            // `clz` is antitone on unsigned integers: `x <=u y => clz(x) >= clz(y)`.
            let lo = u64::from(a.known.leading_known_zeros())
                .max(u64::from(leading_zeros(&a.urange.hi())));
            let one = a.known.known_one();
            let hi_kb = if one.is_zero() {
                wb
            } else {
                u64::from(leading_zeros(&one))
            };
            let hi = hi_kb.min(u64::from(leading_zeros(&a.urange.lo())));
            from_urange(small(w, lo), small(w, hi.max(lo)))
        }
        UnOp::Ctz => {
            let lo = u64::from(a.known.trailing_known_zeros());
            let one = a.known.known_one();
            let mut hi = if one.is_zero() {
                wb
            } else {
                u64::from(trailing_zeros(&one))
            };
            // A nonzero value has a set bit at or below the highest set bit of `urange.hi()`.
            if !a.urange.lo().is_zero() {
                let top_bit = wb - 1 - u64::from(leading_zeros(&a.urange.hi()));
                hi = hi.min(top_bit);
            }
            from_urange(small(w, lo), small(w, hi.max(lo)))
        }
        UnOp::Bswap | UnOp::BitRev => {
            let p = |m: &BitVec| BitVec::un_unchecked(op, m);
            let known = KnownBits::from_masks(p(&a.known.known_zero()), p(&a.known.known_one()));
            let lo = if !a.contains(&BitVec::zero(w)) {
                BitVec::one(w)
            } else {
                BitVec::zero(w)
            };
            let hi = if !a.contains(&BitVec::ones(w)) {
                BitVec::bin_unchecked(BinOp::Sub, &BitVec::ones(w), &BitVec::one(w))
            } else {
                BitVec::ones(w)
            };
            let u = URange::new(lo, hi).unwrap_or(URange::full(w));
            Facts::reduce(known, u, SRange::full(w)).unwrap_or_else(|| Facts::top(w))
        }
    }
}

/// The members of `x` between the encodings `lo` and `hi` (unsigned, within one sign half), as
/// their least and greatest, if any.
pub(super) fn span(
    x: &Facts,
    lo: &BitVec,
    hi: &BitVec,
    negative_half: bool,
) -> Option<(BitVec, BitVec)> {
    let w = x.width();
    let (u, s) = (x.urange, x.srange);
    let mut lo = if ult(lo, &u.lo()) { u.lo() } else { *lo };
    let mut hi = if ult(&u.hi(), hi) { u.hi() } else { *hi };
    // The signed range, restricted to this half, in unsigned terms.
    let zero = BitVec::zero(w);
    let (slo, shi) = if negative_half {
        if !slt(&s.lo(), &zero) {
            return None;
        }
        let top = if slt(&s.hi(), &zero) {
            s.hi()
        } else {
            BitVec::ones(w)
        };
        (s.lo(), top)
    } else {
        if slt(&s.hi(), &zero) {
            return None;
        }
        let bottom = if slt(&s.lo(), &zero) { zero } else { s.lo() };
        (bottom, s.hi())
    };
    if ult(&lo, &slo) {
        lo = slo;
    }
    if ult(&shi, &hi) {
        hi = shi;
    }
    if ult(&hi, &lo) {
        return None;
    }
    let k = &x.known;
    let lo = k.next_member(&lo)?;
    let hi = k.prev_member(&hi)?;
    (!ult(&hi, &lo)).then_some((lo, hi))
}

/// `x ^ smin` and `x & smax` (and the same with the constant first), exactly: flipping the top
/// bit maps unsigned order onto signed order and back, so the ranges trade places; clearing it
/// keeps the non-negative half and moves the negative half down. (A float's negation and
/// absolute value.)
///
/// `bc` is `b`'s value if it is a constant. Most operations are neither, so they are turned
/// away on the known top bit an operand needs before anything is built.
fn top_bit(op: BinOp, a: &Facts, b: &Facts, bc: Option<&BitVec>) -> Option<Facts> {
    let w = a.width();
    if w.bits() == 1 {
        return None;
    }
    // smin has its top bit set, smax clear.
    let top = op == BinOp::Xor;
    let (x, c) = if b.known.msb() == Some(top)
        && let Some(c) = bc
    {
        (a, *c)
    } else if a.known.msb() == Some(top)
        && let Some(c) = a.known.as_constant()
    {
        (b, c)
    } else {
        return None;
    };
    if c != if top {
        BitVec::smin(w)
    } else {
        BitVec::smax(w)
    } {
        return None;
    }
    top_bit_exact(top, x)
}

/// `x ^ smin` (`flip`) or `x & smax`, out of line so that the common transfers stay compact.
#[inline(never)]
fn top_bit_exact(flip: bool, x: &Facts) -> Option<Facts> {
    let w = x.width();
    let (smin, smax) = (BitVec::smin(w), BitVec::smax(w));
    let (kz, ko) = (x.known.known_zero(), x.known.known_one());
    match flip {
        true => {
            let flip = |v: &BitVec| bv_xor(v, &smin);
            let known = KnownBits::from_masks(
                bv_or(&bv_and(&kz, &smax), &bv_and(&ko, &smin)),
                bv_or(&bv_and(&ko, &smax), &bv_and(&kz, &smin)),
            );
            let u = URange::new(flip(&x.srange.lo()), flip(&x.srange.hi()))?;
            let s = SRange::new(flip(&x.urange.lo()), flip(&x.urange.hi()))?;
            Facts::reduce(known, u, s)
        }
        false => {
            let zero = BitVec::zero(w);
            let below = |v: &BitVec| bv_and(v, &smax);
            let pos = span(x, &zero, &smax, false);
            let neg = span(x, &smin, &BitVec::ones(w), true).map(|(l, h)| (below(&l), below(&h)));
            let (lo, hi) = match (pos, neg) {
                (Some((pl, ph)), Some((nl, nh))) => (
                    if ult(&pl, &nl) { pl } else { nl },
                    if ult(&ph, &nh) { nh } else { ph },
                ),
                (Some(p), None) | (None, Some(p)) => p,
                (None, None) => return None,
            };
            let known = KnownBits::from_masks(bv_or(&kz, &smin), bv_and(&ko, &smax));
            let u = URange::new(lo, hi)?;
            let s = SRange::new(lo, hi)?;
            Facts::reduce(known, u, s)
        }
    }
}

// When a bit operation is an identity under its operands' known bits, retain
// the full interval and stride facts rather than rebuilding them from masks.
// The overlay records both operands' reliance before calling this transfer.
fn bitwise_identity(op: BinOp, a: &Facts, b: &Facts) -> Option<Facts> {
    let (keep_a, keep_b) = if a.width().bits() <= 64 {
        let m = wmask(a.width());
        let az = word(&a.known.known_zero());
        let ao = word(&a.known.known_one());
        let bz = word(&b.known.known_zero());
        let bo = word(&b.known.known_one());
        match op {
            BinOp::And => ((!az & !bo & m) == 0, (!bz & !ao & m) == 0),
            BinOp::Or => ((!ao & !bz & m) == 0, (!bo & !az & m) == 0),
            BinOp::Xor => (bz == m, az == m),
            _ => return None,
        }
    } else {
        match op {
            BinOp::And => (
                bv_and(&a.known.maybe_one(), &bv_not(&b.known.known_one())).is_zero(),
                bv_and(&b.known.maybe_one(), &bv_not(&a.known.known_one())).is_zero(),
            ),
            BinOp::Or => (
                bv_and(
                    &bv_not(&a.known.known_one()),
                    &bv_not(&b.known.known_zero()),
                )
                .is_zero(),
                bv_and(
                    &bv_not(&b.known.known_one()),
                    &bv_not(&a.known.known_zero()),
                )
                .is_zero(),
            ),
            BinOp::Xor => (
                b.known.known_zero().is_ones(),
                a.known.known_zero().is_ones(),
            ),
            _ => return None,
        }
    };
    if keep_a {
        Some(*a)
    } else if keep_b {
        Some(*b)
    } else {
        None
    }
}

fn binary(op: BinOp, a: &Facts, b: &Facts) -> Facts {
    let w = a.width();
    // Built only where a path needs it.
    let top = || Facts::top(w);
    let full_u = URange::full(w);
    let full_s = SRange::full(w);
    let bin = |x: &BitVec, y: &BitVec| BitVec::bin_unchecked(op, x, y);
    let bc = b.known.as_constant();
    let reduce = |k: KnownBits, u: URange, s: SRange| Facts::reduce(k, u, s).unwrap_or_else(top);
    if matches!(op, BinOp::And | BinOp::Or | BinOp::Xor)
        && let Some(f) = bitwise_identity(op, a, b)
    {
        return f;
    }
    if matches!(op, BinOp::Xor | BinOp::And)
        && let Some(f) = top_bit(op, a, b, bc.as_ref())
    {
        return f;
    }
    match op {
        BinOp::Add | BinOp::Sub if w.bits() <= 64 => add_sub_word(op, a, b),
        BinOp::Add | BinOp::Sub => add_sub_wide(op, a, b),
        BinOp::Mul if w.bits() <= 64 => mul_word(a, b),
        BinOp::Mul => mul_wide(a, b),
        BinOp::UMulHi => {
            let (au, bu) = (a.urange, b.urange);
            let mut f = from_urange(bin(&au.lo(), &bu.lo()), bin(&au.hi(), &bu.hi()));
            // `umulhi(x, 2^k) == x >>u (W - k)`.
            let wb = u32::from(w.bits());
            let pow2_shift = |other: &Facts, c: Option<BitVec>| -> Option<Facts> {
                let c = c?;
                if count_ones(&c) == 1 {
                    let k = trailing_zeros(&c);
                    Some(shift_const_wide(BinOp::LShr, other, wb - k))
                } else {
                    None
                }
            };
            if let Some(g) = pow2_shift(a, bc).or_else(|| pow2_shift(b, a.known.as_constant())) {
                f = f.meet(&g).unwrap_or(f);
            }
            f
        }
        BinOp::SMulHi => {
            // `smulhi(x, y) = floor((x * y) / 2^W)` is monotone in each operand separately and
            // never overflows the signed W-bit range, so its extremes lie at the four corners.
            let xs = [a.srange.lo(), a.srange.hi()];
            let ys = [b.srange.lo(), b.srange.hi()];
            let mut lo = bin(&xs[0], &ys[0]);
            let mut hi = lo;
            for x in &xs {
                for y in &ys {
                    let v = bin(x, y);
                    if slt(&v, &lo) {
                        lo = v;
                    }
                    if slt(&hi, &v) {
                        hi = v;
                    }
                }
            }
            let s = SRange::new(lo, hi).unwrap_or(full_s);
            reduce(KnownBits::unknown(w), full_u, s)
        }
        BinOp::UDiv => {
            let (au, bu) = (a.urange, b.urange);
            if bu.hi().is_zero() {
                return Facts::constant(&BitVec::ones(w));
            }
            let lo = bin(&au.lo(), &bu.hi());
            let hi = if bu.lo().is_zero() {
                BitVec::ones(w)
            } else {
                bin(&au.hi(), &bu.lo())
            };
            let mut f = from_urange(lo, hi);
            // Members spaced by a multiple of the divisor divide to members spaced by the
            // quotient: (lo + i·s) / d = lo / d + i·(s / d) when d divides s.
            if let Some(d) = b.known.as_constant().and_then(|d| d.to_u64())
                && d > 0
                && au.stride().is_multiple_of(d)
                && let Some(u) = URange::strided(lo, hi, au.stride() / d)
            {
                f = f.meet_urange(&u).unwrap_or(f);
            }
            // Division by a known power of two is a right shift.
            if let Some(c) = b.known.as_constant()
                && count_ones(&c) == 1
            {
                let k = kb_shift_const(BinOp::LShr, &a.known, trailing_zeros(&c));
                f = f.meet_known(&k).unwrap_or(f);
            }
            f
        }
        BinOp::URem => {
            let (au, bu) = (a.urange, b.urange);
            // If `a <u b` for every pair (with `b != 0`), `urem(a, b) == a`.
            if !bu.lo().is_zero() && ult(&au.hi(), &bu.lo()) {
                return *a;
            }
            // The remainder never exceeds the dividend (for b = 0 it is the dividend).
            let mut hi = au.hi();
            if !bu.lo().is_zero() {
                let bm1 = BitVec::bin_unchecked(BinOp::Sub, &bu.hi(), &BitVec::one(w));
                if ult(&bm1, &hi) {
                    hi = bm1;
                }
            }
            let mut f = from_urange(BitVec::zero(w), hi);
            // Common trailing zeros of dividend and divisor divide the remainder.
            let tz = a
                .known
                .trailing_known_zeros()
                .min(b.known.trailing_known_zeros());
            if tz > 0 {
                let k = KnownBits::from_masks(low_mask(w, tz), BitVec::zero(w));
                f = f.meet_known(&k).unwrap_or(f);
            }
            // Every remainder by d is congruent to `lo` modulo gcd(stride, d).
            if let Some(d) = b.known.as_constant().and_then(|d| d.to_u64())
                && d > 0
            {
                let g = gcd(au.stride(), d);
                if let Some(u) = f.urange.meet_class(rem(&au.lo(), g), g) {
                    f = f.meet_urange(&u).unwrap_or(f);
                }
            }
            if let Some(c) = b.known.as_constant()
                && count_ones(&c) == 1
            {
                let mask = BitVec::bin_unchecked(BinOp::Sub, &c, &BitVec::one(w));
                let k = KnownBits::from_masks(
                    bv_or(&a.known.known_zero(), &bv_not(&mask)),
                    bv_and(&a.known.known_one(), &mask),
                );
                f = f.meet_known(&k).unwrap_or(f);
            }
            f
        }
        BinOp::SDiv => {
            // Non-negative dividend with strictly positive divisor matches unsigned division.
            let (d_lo, d_hi) = (b.srange.lo(), b.srange.hi());
            let zero = BitVec::zero(w);
            if !a.srange.lo().msb() && slt(&zero, &d_lo) {
                return binary(BinOp::UDiv, a, b);
            }
            // Truncating division is monotone in each argument within one divisor sign (provided
            // the wrapping corner `(smin, -1)` is excluded), so extremes lie at the four corners.
            let one_sided = slt(&zero, &d_lo) || slt(&d_hi, &zero);
            let neg_one = BitVec::ones(w);
            let hits_smin_neg1 =
                a.srange.lo() == BitVec::smin(w) && sle(&d_lo, &neg_one) && sle(&neg_one, &d_hi);
            if one_sided && !hits_smin_neg1 {
                let xs = [a.srange.lo(), a.srange.hi()];
                let ys = [d_lo, d_hi];
                let mut lo = bin(&xs[0], &ys[0]);
                let mut hi = lo;
                for x in &xs {
                    for y in &ys {
                        let v = bin(x, y);
                        if slt(&v, &lo) {
                            lo = v;
                        }
                        if slt(&hi, &v) {
                            hi = v;
                        }
                    }
                }
                if let Some(s) = SRange::new(lo, hi) {
                    return reduce(KnownBits::unknown(w), full_u, s);
                }
            }
            top()
        }
        BinOp::SRem => {
            // |r| < |d|, sign follows the dividend, and common trailing zeros are preserved.
            let (d_lo, d_hi) = (b.srange.lo(), b.srange.hi());
            let (alo, ahi) = (a.srange.lo(), a.srange.hi());
            let zero = BitVec::zero(w);
            let one = BitVec::one(w);
            let smin = BitVec::smin(w);
            let neg = |v: &BitVec| BitVec::un_unchecked(UnOp::Neg, v);
            // If `|a| < |b|` for every pair (with `b != 0`), `srem(a, b) == a`.
            if slt(&zero, &d_lo) && slt(&neg(&d_lo), &alo) && slt(&ahi, &d_lo) {
                return *a;
            }
            if slt(&d_hi, &zero) && d_hi != smin && slt(&d_hi, &alo) && slt(&ahi, &neg(&d_hi)) {
                return *a;
            }
            let lim = if slt(&zero, &d_lo) {
                Some(BitVec::bin_unchecked(BinOp::Sub, &d_hi, &one))
            } else if slt(&d_hi, &zero) {
                if d_lo == smin {
                    Some(BitVec::smax(w))
                } else {
                    Some(BitVec::bin_unchecked(BinOp::Sub, &neg(&d_lo), &one))
                }
            } else {
                None
            };
            let tz = a
                .known
                .trailing_known_zeros()
                .min(b.known.trailing_known_zeros());
            let known = if tz > 0 {
                KnownBits::from_masks(low_mask(w, tz), zero)
            } else {
                KnownBits::unknown(w)
            };
            let s = if let Some(lim) = lim {
                let neg_lim = neg(&lim);
                let min_s = |x: BitVec, y: BitVec| if slt(&x, &y) { x } else { y };
                let max_s = |x: BitVec, y: BitVec| if slt(&x, &y) { y } else { x };
                let (lo, hi) = if !alo.msb() {
                    (zero, min_s(ahi, lim))
                } else if sle(&ahi, &zero) {
                    (max_s(alo, neg_lim), zero)
                } else {
                    (max_s(alo, neg_lim), min_s(ahi, lim))
                };
                SRange::new(lo, hi).unwrap_or(full_s)
            } else {
                full_s
            };
            reduce(known, full_u, s)
        }
        BinOp::And | BinOp::Or | BinOp::Xor if w.bits() <= 64 => bitwise_word(op, a, b),
        BinOp::And | BinOp::Or | BinOp::Xor => bitwise_wide(op, a, b),
        BinOp::Shl | BinOp::LShr | BinOp::AShr | BinOp::RotL | BinOp::RotR => {
            let rotate = matches!(op, BinOp::RotL | BinOp::RotR);
            let width = u64::from(w.bits());
            let at = |v: &BitVec| {
                let c = if rotate {
                    rem(v, width) as u32
                } else {
                    v.to_u64().unwrap_or(width).min(width) as u32
                };
                if c == 0 {
                    *a
                } else if !rotate && w.bits() <= 64 {
                    shift_const_word(op, a, c)
                } else {
                    shift_const_wide(op, a, c)
                }
            };
            if let Some(c) = bc {
                return at(&c);
            }
            // Rotations observe only the count modulo W. All members of this
            // progression have the same residue, however many members it has.
            if rotate && b.urange.stride().is_multiple_of(width) {
                return at(&b.urange.lo());
            }
            if !rotate && b.urange.lo().to_u64().unwrap_or(width) >= width {
                return at(&b.urange.lo());
            }
            // A large stride or a narrow interval can leave just a few counts
            // even when many bit positions are unknown.
            let counts = b
                .known
                .enumerate_where(4, 16, |v| b.contains(v))
                .or_else(|| {
                    let small_range = b.urange.cardinality().is_some_and(|n| n <= 16)
                        || b.srange.cardinality().is_some_and(|n| n <= 16);
                    small_range.then(|| b.enumerate_values(16)).flatten()
                });
            if let Some(f) = counts.and_then(|values| {
                values
                    .iter()
                    .map(at)
                    .reduce(|left, right| left.hull(&right))
            }) {
                return f;
            }
            shift_symbolic(op, a, b)
        }
        BinOp::Pdep | BinOp::Pext => bit_permute(op, a, b),
    }
}

/// Addition and subtraction: known bits through the carries, strided unsigned ranges without
/// wrap-around, signed ranges without overflow at either end.
fn add_sub_wide(op: BinOp, a: &Facts, b: &Facts) -> Facts {
    let w = a.width();
    let top = Facts::top(w);
    let full_u = URange::full(w);
    let full_s = SRange::full(w);
    let bin = |x: &BitVec, y: &BitVec| BitVec::bin_unchecked(op, x, y);
    let reduce = |k: KnownBits, u: URange, s: SRange| Facts::reduce(k, u, s).unwrap_or(top);

    let known = if op == BinOp::Add {
        kb_add_carry_wide(&a.known, &b.known, false)
    } else {
        kb_add_carry_wide(&a.known, &kb_not(&b.known), true)
    };
    let (au, bu, as_, bs) = (a.urange, b.urange, a.srange, b.srange);
    // Without wrap-around, or when both endpoints wrap uniformly, a sum or difference stays a
    // single strided unsigned interval stepping by the strides' gcd.
    let stride = gcd(au.stride(), bu.stride());
    let u = if op == BinOp::Add {
        let lo = bin(&au.lo(), &bu.lo());
        let hi = bin(&au.hi(), &bu.hi());
        // No wrap (`ahi + bhi < 2^W` <=> `ahi <= hi`) or uniform wrap (`alo + blo >= 2^W` <=> `lo < alo`).
        if ule(&au.hi(), &hi) || ult(&lo, &au.lo()) {
            strided(lo, hi, stride, full_u)
        } else {
            full_u
        }
    } else if ule(&bu.hi(), &au.lo()) || ult(&au.hi(), &bu.lo()) {
        // No borrow (`alo >= bhi`) or uniform borrow (`ahi < blo`).
        strided(
            bin(&au.lo(), &bu.hi()),
            bin(&au.hi(), &bu.lo()),
            stride,
            full_u,
        )
    } else {
        full_u
    };
    let s = {
        // Same signed overflow region at both ends means monotone wrap across the whole interval.
        let (lo, hi) = if op == BinOp::Add {
            ((as_.lo(), bs.lo()), (as_.hi(), bs.hi()))
        } else {
            ((as_.lo(), bs.hi()), (as_.hi(), bs.lo()))
        };
        let (l, lt) = signed_classify(op, &lo.0, &lo.1);
        let (h, ht) = signed_classify(op, &hi.0, &hi.1);
        if lt == ht {
            SRange::new(l, h).unwrap_or(full_s)
        } else {
            full_s
        }
    };
    reduce(known, u, s)
}

/// Word-sized facts as words: `[known zero, known one, ulo, uhi, stride, slo, shi]`.
#[inline]
fn words(f: &Facts) -> [u64; 7] {
    super::to_words(f)
}

/// The unsigned interval `URange::strided(lo, hi, stride)` makes, else `URange::new(lo, hi)`,
/// else every value, as words (the `strided` helper on words).
#[inline]
fn u_strided(lo: u64, hi: u64, stride: u64, m: u64) -> super::narrow::U<u64> {
    if lo > hi {
        (0, m, 1)
    } else if lo == hi {
        (lo, lo, 0)
    } else if stride >= 1 && (hi - lo).is_multiple_of(stride) {
        (lo, hi, stride)
    } else {
        (lo, hi, 1)
    }
}

/// The signed interval `SRange::new(lo, hi)` makes, else every value, as words.
#[inline]
fn s_new(lo: u64, hi: u64, w: Width) -> (u64, u64) {
    let sign = 1u64 << (w.bits() - 1);
    if (lo ^ sign) <= (hi ^ sign) {
        (lo, hi)
    } else {
        (sign, sign.wrapping_sub(1) & wmask(w))
    }
}

/// `Facts::reduce` of word components, or nothing known if they contradict.
#[inline]
fn reduce_words(w: Width, z: u64, o: u64, u: super::narrow::U<u64>, s: (u64, u64)) -> Facts {
    super::narrow::reduce_raw::<u64>(w, z, o, u, s.0, s.1).unwrap_or_else(|| Facts::top(w))
}

/// [`add_sub_wide`] on the words of widths up to 64: the same steps, masked to the width, so
/// the same facts (a test compares them).
fn add_sub_word(op: BinOp, a: &Facts, b: &Facts) -> Facts {
    let w = a.width();
    let m = wmask(w);
    let add = op == BinOp::Add;
    let [az, ao, alo, ahi, astride, aslo, ashi] = words(a);
    let [bz, bo, blo, bhi, bstride, bslo, bshi] = words(b);
    // Subtraction adds the complement and a carry.
    let (z, o) = if add {
        add_carry_words((az, ao), (bz, bo), false, m)
    } else {
        add_carry_words((az, ao), (bo, bz), true, m)
    };
    let stride = gcd(astride, bstride);
    let u = if add {
        let lo = alo.wrapping_add(blo) & m;
        let hi = ahi.wrapping_add(bhi) & m;
        if ahi <= hi || lo < alo {
            u_strided(lo, hi, stride, m)
        } else {
            (0, m, 1)
        }
    } else if bhi <= alo || ahi < blo {
        u_strided(
            alo.wrapping_sub(bhi) & m,
            ahi.wrapping_sub(blo) & m,
            stride,
            m,
        )
    } else {
        (0, m, 1)
    };
    // Signed bounds as integers; uniform signed wrap preserves order on the wrapped interval.
    let shift = 64 - u32::from(w.bits());
    let signed = |v: u64| i128::from(((v << shift) as i64) >> shift);
    let (smin, smax) = (-(1i128 << (w.bits() - 1)), (1i128 << (w.bits() - 1)) - 1);
    let classify = |x: u64, y: u64| -> (u64, i8) {
        let (x, y) = (signed(x), signed(y));
        let r = if add { x + y } else { x - y };
        let tag = if r > smax {
            1
        } else if r < smin {
            -1
        } else {
            0
        };
        ((r as u64) & m, tag)
    };
    let ((l, lt), (h, ht)) = if add {
        (classify(aslo, bslo), classify(ashi, bshi))
    } else {
        (classify(aslo, bshi), classify(ashi, bslo))
    };
    let s = if lt == ht {
        s_new(l, h, w)
    } else {
        s_new(
            1 << (w.bits() - 1),
            (1u64 << (w.bits() - 1)).wrapping_sub(1) & m,
            w,
        )
    };
    reduce_words(w, z, o, u, s)
}

/// And, or and xor (after `top_bit`): known bits bit by bit, and for `&` and `|` a bound from
/// the operands' unsigned ranges.
fn bitwise_wide(op: BinOp, a: &Facts, b: &Facts) -> Facts {
    let w = a.width();
    let top = Facts::top(w);
    let full_u = URange::full(w);
    let full_s = SRange::full(w);
    let reduce = |k: KnownBits, u: URange, s: SRange| Facts::reduce(k, u, s).unwrap_or(top);
    match op {
        BinOp::And => {
            let known = KnownBits::from_masks(
                bv_or(&a.known.known_zero(), &b.known.known_zero()),
                bv_and(&a.known.known_one(), &b.known.known_one()),
            );
            let is_align = |mask: &BitVec| {
                let inv = bv_not(mask);
                bv_and(&inv, &bv_add(&inv, &BitVec::one(w))).is_zero()
            };
            // An alignment mask `~low_mask(k)` is monotone in both unsigned and signed orders.
            let align = if let Some(mask) = b.known.as_constant()
                && is_align(&mask)
            {
                Some((a, mask))
            } else if let Some(mask) = a.known.as_constant()
                && is_align(&mask)
            {
                Some((b, mask))
            } else {
                None
            };
            if let Some((x, mask)) = align {
                let u = URange::new(bv_and(&x.urange.lo(), &mask), bv_and(&x.urange.hi(), &mask))
                    .unwrap_or(full_u);
                let s = SRange::new(bv_and(&x.srange.lo(), &mask), bv_and(&x.srange.hi(), &mask))
                    .unwrap_or(full_s);
                return reduce(known, u, s);
            }
            let hi = if ult(&a.urange.hi(), &b.urange.hi()) {
                a.urange.hi()
            } else {
                b.urange.hi()
            };
            reduce(
                known,
                URange::new(BitVec::zero(w), hi).unwrap_or(full_u),
                full_s,
            )
        }
        BinOp::Or => {
            // Disjoint operands have no carries, so `a | b == a + b` without unsigned wrap.
            if bv_and(&a.known.maybe_one(), &b.known.maybe_one()).is_zero() {
                return add_sub_wide(BinOp::Add, a, b);
            }
            let known = KnownBits::from_masks(
                bv_and(&a.known.known_zero(), &b.known.known_zero()),
                bv_or(&a.known.known_one(), &b.known.known_one()),
            );
            let lo = if ult(&a.urange.lo(), &b.urange.lo()) {
                b.urange.lo()
            } else {
                a.urange.lo()
            };
            reduce(
                known,
                URange::new(lo, BitVec::ones(w)).unwrap_or(full_u),
                full_s,
            )
        }
        BinOp::Xor => {
            if bv_and(&a.known.maybe_one(), &b.known.maybe_one()).is_zero() {
                return add_sub_wide(BinOp::Add, a, b);
            }
            let (az, ao, bz, bo) = (
                a.known.known_zero(),
                a.known.known_one(),
                b.known.known_zero(),
                b.known.known_one(),
            );
            Facts::from_known(KnownBits::from_masks(
                bv_or(&bv_and(&az, &bz), &bv_and(&ao, &bo)),
                bv_or(&bv_and(&az, &bo), &bv_and(&ao, &bz)),
            ))
        }
        _ => top,
    }
}

/// [`bitwise_wide`] on the words of widths up to 64: the same steps, so the same facts.
fn bitwise_word(op: BinOp, a: &Facts, b: &Facts) -> Facts {
    let w = a.width();
    let m = wmask(w);
    let [az, ao, alo, ahi, _, aslo, ashi] = words(a);
    let [bz, bo, blo, bhi, _, bslo, bshi] = words(b);
    let sign = 1u64 << (w.bits() - 1);
    let full_s = (sign, sign.wrapping_sub(1) & m);
    // `URange::new(lo, hi)`, else every value.
    let interval = |lo: u64, hi: u64| {
        if lo <= hi {
            (lo, hi, u64::from(lo != hi))
        } else {
            (0, m, 1)
        }
    };
    let is_align = |mask: u64| {
        let inv = !mask & m;
        (inv & inv.wrapping_add(1)) == 0
    };
    match op {
        BinOp::And => {
            if (bz | bo) == m && is_align(bo) {
                return reduce_words(
                    w,
                    az | bz,
                    ao & bo,
                    interval(alo & bo, ahi & bo),
                    s_new(aslo & bo, ashi & bo, w),
                );
            }
            if (az | ao) == m && is_align(ao) {
                return reduce_words(
                    w,
                    az | bz,
                    ao & bo,
                    interval(blo & ao, bhi & ao),
                    s_new(bslo & ao, bshi & ao, w),
                );
            }
            reduce_words(w, az | bz, ao & bo, interval(0, ahi.min(bhi)), full_s)
        }
        BinOp::Or => {
            if (!az & !bz & m) == 0 {
                return add_sub_word(BinOp::Add, a, b);
            }
            reduce_words(w, az & bz, ao | bo, interval(alo.max(blo), m), full_s)
        }
        _ => {
            if (!az & !bz & m) == 0 {
                return add_sub_word(BinOp::Add, a, b);
            }
            reduce_words(
                w,
                (az & bz) | (ao & bo),
                (az & bo) | (ao & bz),
                (0, m, 1),
                full_s,
            )
        }
    }
}

/// `x op y` and its signed overflow region (`-1` negative wrap, `0` exact, `+1` positive wrap).
fn signed_classify(op: BinOp, x: &BitVec, y: &BitVec) -> (BitVec, i8) {
    let r = BitVec::bin_unchecked(op, x, y);
    let (sx, sy, sr) = (x.msb(), y.msb(), r.msb());
    let tag = match op {
        BinOp::Add => {
            if !sx && !sy && sr {
                1
            } else if sx && sy && !sr {
                -1
            } else {
                0
            }
        }
        BinOp::Sub => {
            if !sx && sy && sr {
                1
            } else if sx && !sy && !sr {
                -1
            } else {
                0
            }
        }
        _ => 0,
    };
    (r, tag)
}

/// Maximum `popcnt(x)` over all unsigned `x <=u hi`.
fn max_popcnt_le(hi: &BitVec) -> u32 {
    let mut best = count_ones(hi);
    let mut prefix_ones = 0u32;
    let wb = hi.width().bits();
    for i in (0..wb).rev() {
        if hi.bit(i) == Some(true) {
            best = best.max(prefix_ones + u32::from(i));
            prefix_ones += 1;
        }
    }
    best
}

fn min_signed(w: Width) -> i128 {
    -(1i128 << (w.bits() - 1))
}

/// The signed interval of `f(x, y)` over the corners of `a`'s and `b`'s signed ranges, for
/// operations whose extremes lie at the corners. Narrow widths only (at most 64 bits);
/// `None` if any corner is undefined for `f` or does not fit the width.
fn signed_corners(
    w: Width,
    a: &Facts,
    b: &Facts,
    f: impl Fn(i128, i128) -> Option<i128>,
) -> Option<SRange> {
    if w.bits() > 64 {
        return None;
    }
    let (min, max) = (min_signed(w), -min_signed(w) - 1);
    let xs = [a.srange.lo().to_i128()?, a.srange.hi().to_i128()?];
    let ys = [b.srange.lo().to_i128()?, b.srange.hi().to_i128()?];
    let mut lo = i128::MAX;
    let mut hi = i128::MIN;
    for x in xs {
        for y in ys {
            let v = f(x, y)?;
            if v < min || v > max {
                return None;
            }
            lo = lo.min(v);
            hi = hi.max(v);
        }
    }
    SRange::new(
        BitVec::wrapping_from_i128(w, lo),
        BitVec::wrapping_from_i128(w, hi),
    )
}

fn shift_ranges(op: BinOp, a: &Facts, c: u32) -> (URange, SRange) {
    let w = a.width();
    let wb = u32::from(w.bits());
    let (fu, fs) = (URange::full(w), SRange::full(w));
    if c >= wb && op != BinOp::AShr {
        return (fu, fs);
    }
    let cc = small(w, u64::from(c.min(wb - 1)));
    let sh = |v: &BitVec| BitVec::bin_unchecked(op, v, &cc);
    match op {
        BinOp::LShr => {
            // Members spaced by a multiple of 2^c keep their low c bits, so they shift apart
            // evenly.
            let s = a.urange.stride();
            let stride = if s != 0 && s.trailing_zeros() >= c {
                s >> c
            } else {
                1
            };
            (
                strided(sh(&a.urange.lo()), sh(&a.urange.hi()), stride, fu),
                fs,
            )
        }
        BinOp::AShr => (
            fu,
            SRange::new(sh(&a.srange.lo()), sh(&a.srange.hi())).unwrap_or(fs),
        ),
        BinOp::Shl => {
            // Monotone while the largest value does not lose bits.
            let hi = sh(&a.urange.hi());
            let u = if bv_lshr(&hi, c) == a.urange.hi() {
                let stride = stride_shl(a.urange.stride(), c);
                strided(sh(&a.urange.lo()), hi, stride, fu)
            } else {
                fu
            };
            // Signed monotone while neither endpoint loses significant signed bits.
            let slo = sh(&a.srange.lo());
            let shi = sh(&a.srange.hi());
            let s = if BitVec::bin_unchecked(BinOp::AShr, &slo, &cc) == a.srange.lo()
                && BitVec::bin_unchecked(BinOp::AShr, &shi, &cc) == a.srange.hi()
            {
                SRange::new(slo, shi).unwrap_or(fs)
            } else {
                fs
            };
            (u, s)
        }
        BinOp::RotL | BinOp::RotR => {
            let lo = if !a.contains(&BitVec::zero(w)) {
                BitVec::one(w)
            } else {
                BitVec::zero(w)
            };
            let hi = if !a.contains(&BitVec::ones(w)) {
                BitVec::bin_unchecked(BinOp::Sub, &BitVec::ones(w), &BitVec::one(w))
            } else {
                BitVec::ones(w)
            };
            (URange::new(lo, hi).unwrap_or(fu), fs)
        }
        _ => (fu, fs),
    }
}

pub(super) fn shift_const_wide(op: BinOp, a: &Facts, c: u32) -> Facts {
    let w = a.width();
    let known = kb_shift_const_wide(op, &a.known, c);
    let (u, s) = shift_ranges(op, a, c);
    Facts::reduce(known, u, s).unwrap_or_else(|| Facts::top(w))
}

pub(super) fn shift_const_word(op: BinOp, a: &Facts, c: u32) -> Facts {
    let w = a.width();
    let wb = u32::from(w.bits());
    let m = wmask(w);
    if c >= wb && op != BinOp::AShr {
        return Facts::constant(&bv(w, 0));
    }
    let [az, ao, alo, ahi, astride, aslo, ashi] = words(a);
    let sign = 1u64 << (wb - 1);
    let full_u = (0, m, 1);
    let full_s = (sign, sign.wrapping_sub(1) & m);
    let (kz, ko) = kb_shift_const_word(op, (az, ao), w, c);
    match op {
        BinOp::Shl => {
            let hi = (ahi << c) & m;
            let u = if (hi >> c) == ahi {
                u_strided((alo << c) & m, hi, stride_shl(astride, c), m)
            } else {
                full_u
            };
            let high_c = if c == 0 { 0 } else { !(m >> c) & m };
            let ashr = |v: u64| {
                if v & sign != 0 {
                    (v >> c) | high_c
                } else {
                    v >> c
                }
            };
            let slo = (aslo << c) & m;
            let shi = (ashi << c) & m;
            let s = if ashr(slo) == aslo && ashr(shi) == ashi {
                s_new(slo, shi, w)
            } else {
                full_s
            };
            reduce_words(w, kz, ko, u, s)
        }
        BinOp::LShr => {
            let stride = if astride != 0 && astride.trailing_zeros() >= c {
                astride >> c
            } else {
                1
            };
            let u = u_strided(alo >> c, ahi >> c, stride, m);
            reduce_words(w, kz, ko, u, full_s)
        }
        BinOp::AShr => {
            let c = c.min(wb - 1);
            let high_c = if c == 0 { 0 } else { !(m >> c) & m };
            let ashr = |v: u64| {
                if v & sign != 0 {
                    (v >> c) | high_c
                } else {
                    v >> c
                }
            };
            let s = s_new(ashr(aslo), ashr(ashi), w);
            reduce_words(w, kz, ko, full_u, s)
        }
        _ => Facts::top(w),
    }
}

pub(super) fn mul_wide(a: &Facts, b: &Facts) -> Facts {
    let w = a.width();
    let full_u = URange::full(w);
    let full_s = SRange::full(w);
    let bin = |x: &BitVec, y: &BitVec| BitVec::bin_unchecked(BinOp::Mul, x, y);
    let known = kb_mul_wide(&a.known, &b.known);
    let (au, bu) = (a.urange, b.urange);
    let mut u = if BitVec::bin_unchecked(BinOp::UMulHi, &au.hi(), &bu.hi()).is_zero() {
        // (la + i·sa)(lb + j·sb) − la·lb is a multiple of gcd(la·sb, lb·sa, sa·sb).
        let (sa, sb) = (u128::from(au.stride()), u128::from(bu.stride()));
        let stride = match (au.lo().to_u64(), bu.lo().to_u64()) {
            (Some(la), Some(lb)) => fit(gcd128(
                gcd128(u128::from(la) * sb, u128::from(lb) * sa),
                sa * sb,
            )),
            _ => 1,
        };
        strided(
            bin(&au.lo(), &bu.lo()),
            bin(&au.hi(), &bu.hi()),
            stride,
            full_u,
        )
    } else {
        full_u
    };
    let s = signed_corners(w, a, b, |x, y| x.checked_mul(y)).unwrap_or(full_s);
    // An odd factor is a unit modulo 2^w, even when it is variable.
    // Wrapping can lose interval bounds, but cannot map a nonzero
    // operand to zero. Intersect rather than resetting the lower
    // endpoint: an existing stride must retain its residue class.
    if u.lo().is_zero()
        && known.known_one().is_zero()
        && ((a.known.known_one().bit(0) == Some(true) && !b.contains(&BitVec::zero(w)))
            || (b.known.known_one().bit(0) == Some(true) && !a.contains(&BitVec::zero(w))))
    {
        u = u
            .meet(&URange::new(BitVec::one(w), BitVec::ones(w)).unwrap())
            .unwrap_or(u);
    }
    Facts::reduce(known, u, s).unwrap_or_else(|| Facts::top(w))
}

pub(super) fn mul_word(a: &Facts, b: &Facts) -> Facts {
    let w = a.width();
    let wb = u32::from(w.bits());
    let m = wmask(w);
    let sign = 1u64 << (wb - 1);
    let [az, ao, alo, ahi, astride, aslo, ashi] = words(a);
    let [bz, bo, blo, bhi, bstride, bslo, bshi] = words(b);
    let (kz, ko) = kb_mul_word((az, ao), (bz, bo), w);

    let prod_hi = u128::from(ahi) * u128::from(bhi);
    let mut u = if prod_hi <= u128::from(m) {
        let prod_lo = (u128::from(alo) * u128::from(blo)) as u64;
        let (sa, sb) = (u128::from(astride), u128::from(bstride));
        let stride = fit(gcd128(
            gcd128(u128::from(alo) * sb, u128::from(blo) * sa),
            sa * sb,
        ));
        u_strided(prod_lo, prod_hi as u64, stride, m)
    } else {
        (0, m, 1)
    };

    let shift = 64 - wb;
    let signed = |v: u64| i128::from(((v << shift) as i64) >> shift);
    let (ax0, ax1) = (signed(aslo), signed(ashi));
    let (by0, by1) = (signed(bslo), signed(bshi));
    let corners = [ax0 * by0, ax0 * by1, ax1 * by0, ax1 * by1];
    let slo_i = corners[0].min(corners[1]).min(corners[2]).min(corners[3]);
    let shi_i = corners[0].max(corners[1]).max(corners[2]).max(corners[3]);
    let (smin, smax) = (-(1i128 << (wb - 1)), (1i128 << (wb - 1)) - 1);
    let full_s = (sign, sign.wrapping_sub(1) & m);
    let s = if slo_i >= smin && shi_i <= smax {
        s_new((slo_i as u64) & m, (shi_i as u64) & m, w)
    } else {
        full_s
    };

    let contains_zero = |fo: u64, fulo: u64, fslo: u64, fshi: u64| {
        fo == 0 && fulo == 0 && (fslo ^ sign) <= sign && sign <= (fshi ^ sign)
    };
    if u.0 == 0
        && ko == 0
        && (((ao & 1) != 0 && !contains_zero(bo, blo, bslo, bshi))
            || ((bo & 1) != 0 && !contains_zero(ao, alo, aslo, ashi)))
    {
        u = super::narrow::meet_interval(u, 1, m).unwrap_or(u);
    }

    reduce_words(w, kz, ko, u, s)
}

pub(super) fn zext_wide(to: Width, a: &Facts) -> Facts {
    let z = |v: &BitVec| v.zext(to).unwrap_or(BitVec::zero(to));
    let known = KnownBits::from_masks(
        bv_or(
            &z(&a.known.known_zero()),
            &bv_not(&low_mask(to, u32::from(a.width().bits()))),
        ),
        z(&a.known.known_one()),
    );
    let u = strided(
        z(&a.urange.lo()),
        z(&a.urange.hi()),
        a.urange.stride(),
        URange::full(to),
    );
    let s = SRange::new(u.lo(), u.hi()).unwrap_or(SRange::full(to));
    Facts::reduce(known, u, s).unwrap_or_else(|| Facts::top(to))
}

pub(super) fn zext_word(to: Width, a: &Facts) -> Facts {
    let [az, ao, alo, ahi, astride, ..] = words(a);
    let src_m = wmask(a.width());
    let dst_m = wmask(to);
    let kz = az | (!src_m & dst_m);
    let u = u_strided(alo, ahi, astride, dst_m);
    let s = s_new(u.0, u.1, to);
    reduce_words(to, kz, ao, u, s)
}

pub(super) fn sext_wide(to: Width, a: &Facts) -> Facts {
    let s = |v: &BitVec| v.sext(to).unwrap_or(BitVec::zero(to));
    let known = KnownBits::from_masks(s(&a.known.known_zero()), s(&a.known.known_one()));
    let sr = SRange::new(s(&a.srange.lo()), s(&a.srange.hi())).unwrap_or(SRange::full(to));
    Facts::reduce(known, URange::full(to), sr).unwrap_or_else(|| Facts::top(to))
}

pub(super) fn sext_word(to: Width, a: &Facts) -> Facts {
    let [az, ao, _, _, _, aslo, ashi] = words(a);
    let aw = a.width().bits();
    let dst_m = wmask(to);
    let sign_bit = 1u64 << (aw - 1);
    let hi_ext = !wmask(a.width()) & dst_m;
    let sext = |v: u64| if v & sign_bit != 0 { v | hi_ext } else { v };
    let u = (0, dst_m, 1);
    let s = s_new(sext(aslo), sext(ashi), to);
    reduce_words(to, sext(az), sext(ao), u, s)
}

pub(super) fn extract_wide(lo: u16, width: Width, a: &Facts) -> Facts {
    let x = |v: &BitVec| v.extract(lo, width).unwrap_or(BitVec::zero(width));
    let known = KnownBits::from_masks(x(&a.known.known_zero()), x(&a.known.known_one()));
    let mut f = Facts::from_known(known);
    // A low truncation of a value that already fits keeps its range.
    if lo == 0
        && bv_lshr(&a.urange.hi(), u32::from(width.bits())).is_zero()
        && let Some(u) = URange::strided(x(&a.urange.lo()), x(&a.urange.hi()), a.urange.stride())
    {
        f = f.meet_urange(&u).unwrap_or(f);
    }
    f
}

pub(super) fn extract_word(lo: u16, width: Width, a: &Facts) -> Facts {
    let [az, ao, alo, ahi, astride, ..] = words(a);
    let dst_m = wmask(width);
    let ext = |v: u64| if lo >= 64 { 0 } else { (v >> lo) & dst_m };
    let (kz, ko) = (ext(az), ext(ao));
    let sign = 1u64 << (width.bits() - 1);
    let full_s = (sign, sign.wrapping_sub(1) & dst_m);
    let u = if lo == 0 && (ahi & !dst_m) == 0 {
        u_strided(alo, ahi, astride, dst_m)
    } else {
        (0, dst_m, 1)
    };
    reduce_words(width, kz, ko, u, full_s)
}

fn shift_symbolic(op: BinOp, a: &Facts, b: &Facts) -> Facts {
    let w = a.width();
    let wb = u32::from(w.bits());
    let as_count = |v: BitVec| {
        v.to_u64()
            .map_or(u32::MAX, |v| v.min(u64::from(u32::MAX)) as u32)
    };
    let cmin = as_count(b.urange.lo());
    let cmax = as_count(b.urange.hi());
    let clamp = |x: u32| x.min(wb);
    match op {
        BinOp::Shl => {
            if cmin >= wb {
                return Facts::constant(&BitVec::zero(w));
            }
            let tz = clamp(a.known.trailing_known_zeros().saturating_add(cmin));
            // Shifting left by at most cmax keeps at least lz(a) - cmax leading zeros.
            let lz = a.known.leading_known_zeros().saturating_sub(cmax);
            let mut f = Facts::from_known(KnownBits::from_masks(
                known::bv_or(&low_mask(w, tz), &high_mask(w, lz)),
                BitVec::zero(w),
            ));
            // If even shifting by `cmax` loses no high bits of `a.urange.hi()`, the shift is
            // non-wrapping across the whole interval.
            if cmax < wb {
                let hi = bv_shl(&a.urange.hi(), cmax);
                if bv_lshr(&hi, cmax) == a.urange.hi()
                    && let Some(u) = URange::new(bv_shl(&a.urange.lo(), cmin), hi)
                {
                    f = f.meet_urange(&u).unwrap_or(f);
                }
            }
            f
        }
        BinOp::LShr => {
            if cmin >= wb {
                return Facts::constant(&BitVec::zero(w));
            }
            let lz = clamp(a.known.leading_known_zeros().saturating_add(cmin));
            let mut f = Facts::from_known(KnownBits::from_masks(high_mask(w, lz), BitVec::zero(w)));
            // A right shift by `[cmin, cmax]` lies in `[lo >> cmax, hi >> cmin]`.
            let lo = if cmax < wb {
                bv_lshr(&a.urange.lo(), cmax)
            } else {
                BitVec::zero(w)
            };
            if let Some(u) = URange::new(lo, bv_lshr(&a.urange.hi(), cmin)) {
                f = f.meet_urange(&u).unwrap_or(f);
            }
            f
        }
        BinOp::AShr => {
            // Monotone in the count toward the sign fill: extremes at cmin and cmax.
            let lo_c = small(w, u64::from(cmin.min(wb - 1)));
            let hi_c = small(w, u64::from(cmax.min(wb - 1)));
            let sh = |v: &BitVec, c: &BitVec| BitVec::bin_unchecked(BinOp::AShr, v, c);
            let (alo, ahi) = (a.srange.lo(), a.srange.hi());
            let cands = [
                sh(&alo, &lo_c),
                sh(&alo, &hi_c),
                sh(&ahi, &lo_c),
                sh(&ahi, &hi_c),
            ];
            let mut lo = cands[0];
            let mut hi = cands[0];
            for c in &cands[1..] {
                if slt(c, &lo) {
                    lo = *c;
                }
                if slt(&hi, c) {
                    hi = *c;
                }
            }
            let s = SRange::new(lo, hi).unwrap_or(SRange::full(w));
            let known = match a.known.bit(w.bits() - 1) {
                Some(false) => {
                    let lz = clamp(
                        a.known
                            .leading_known_zeros()
                            .saturating_add(cmin.min(wb - 1)),
                    );
                    KnownBits::from_masks(high_mask(w, lz), BitVec::zero(w))
                }
                Some(true) => {
                    let lo1 = leading_zeros(&bv_not(&a.known.known_one()));
                    let lo1 = clamp(lo1.saturating_add(cmin.min(wb - 1)));
                    KnownBits::from_masks(BitVec::zero(w), high_mask(w, lo1))
                }
                None => KnownBits::unknown(w),
            };
            Facts::reduce(known, URange::full(w), s).unwrap_or_else(|| Facts::top(w))
        }
        BinOp::RotL | BinOp::RotR => {
            // Rotation is a bijection preserving zero and all-ones.
            let ones = a.known.known_one();
            let zeros = a.known.known_zero();
            if zeros.is_ones() || ones.is_ones() {
                return Facts::from_known(a.known);
            }
            let lo = if !a.contains(&BitVec::zero(w)) {
                BitVec::one(w)
            } else {
                BitVec::zero(w)
            };
            let hi = if !a.contains(&BitVec::ones(w)) {
                BitVec::bin_unchecked(BinOp::Sub, &BitVec::ones(w), &BitVec::one(w))
            } else {
                BitVec::ones(w)
            };
            let u = URange::new(lo, hi).unwrap_or(URange::full(w));
            Facts::reduce(a.known.rotated(op, &b.known), u, SRange::full(w))
                .unwrap_or_else(|| Facts::top(w))
        }
        _ => Facts::top(w),
    }
}

fn bit_permute(op: BinOp, x: &Facts, m: &Facts) -> Facts {
    let w = x.width();
    if x.known.known_zero().is_ones() || m.known.known_zero().is_ones() {
        return Facts::constant(&BitVec::zero(w));
    }
    let mut f = if let Some(mask) = m.known.as_constant() {
        let (mut zero, mut one) = (Vec::new(), Vec::new());
        let wb = w.bits();
        let mut z = vec![0u64; 8];
        let mut o = vec![0u64; 8];
        let mut k: u16 = 0;
        for p in 0..wb {
            if mask.bit(p) != Some(true) {
                continue;
            }
            let (src, dst) = if op == BinOp::Pdep { (k, p) } else { (p, k) };
            match x.known.bit(src) {
                Some(true) => o[dst as usize / 64] |= 1 << (dst % 64),
                Some(false) => z[dst as usize / 64] |= 1 << (dst % 64),
                None => {}
            }
            k += 1;
        }
        // Result bits not written: pdep leaves zeros where the mask is 0; pext above popcount.
        for p in 0..wb {
            let written = if op == BinOp::Pdep {
                mask.bit(p) == Some(true)
            } else {
                p < k
            };
            if !written {
                z[p as usize / 64] |= 1 << (p % 64);
            }
        }
        zero.extend_from_slice(&z);
        one.extend_from_slice(&o);
        Facts::from_known(KnownBits::from_masks(
            BitVec::wrapping_from_limbs(w, &zero),
            BitVec::wrapping_from_limbs(w, &one),
        ))
    } else {
        match op {
            BinOp::Pdep => {
                Facts::from_known(KnownBits::from_masks(m.known.known_zero(), BitVec::zero(w)))
            }
            _ => {
                let max_pop = u32::from(w.bits()) - count_ones(&m.known.known_zero());
                Facts::from_known(KnownBits::from_masks(
                    bv_not(&low_mask(w, max_pop)),
                    BitVec::zero(w),
                ))
            }
        }
    };
    // `pdep(x, m) <=u m`, and every output bit of `pext(x, m)` comes from a position `>=` its
    // output position in `x & m`, so `pext(x, m) <=u min(x, m)`.
    let hi = match op {
        BinOp::Pdep => m.urange.hi(),
        _ => {
            if ult(&x.urange.hi(), &m.urange.hi()) {
                x.urange.hi()
            } else {
                m.urange.hi()
            }
        }
    };
    if let Some(u) = URange::new(BitVec::zero(w), hi) {
        f = f.meet_urange(&u).unwrap_or(f);
    }
    f
}

/// Decides a comparison from facts, if they determine it.
pub(crate) fn decide(op: CmpOp, a: &Facts, b: &Facts) -> Option<bool> {
    let (au, bu, as_, bs) = (a.urange, b.urange, a.srange, b.srange);
    let disjoint =
        a.known.meet(&b.known).is_none() || au.meet(&bu).is_none() || as_.meet(&bs).is_none();
    let both_equal_constants = matches!(
        (a.as_constant(), b.as_constant()),
        (Some(x), Some(y)) if x == y
    );
    match op {
        CmpOp::Eq => {
            if disjoint {
                Some(false)
            } else if both_equal_constants {
                Some(true)
            } else {
                None
            }
        }
        CmpOp::Ne => decide(CmpOp::Eq, a, b).map(|v| !v),
        CmpOp::Ult => {
            if ult(&au.hi(), &bu.lo()) {
                Some(true)
            } else if ule(&bu.hi(), &au.lo()) {
                Some(false)
            } else {
                None
            }
        }
        CmpOp::Ule => {
            if ule(&au.hi(), &bu.lo()) {
                Some(true)
            } else if ult(&bu.hi(), &au.lo()) {
                Some(false)
            } else {
                None
            }
        }
        CmpOp::Slt => {
            if slt(&as_.hi(), &bs.lo()) {
                Some(true)
            } else if sle(&bs.hi(), &as_.lo()) {
                Some(false)
            } else {
                None
            }
        }
        CmpOp::Sle => {
            if sle(&as_.hi(), &bs.lo()) {
                Some(true)
            } else if slt(&bs.hi(), &as_.lo()) {
                Some(false)
            } else {
                None
            }
        }
    }
}

/// The facts of an operator's result.
pub(crate) fn transfer(op: &TOp, args: &[&Facts]) -> Facts {
    match *op {
        TOp::Const(v) => Facts::constant(&v),
        TOp::Top(w) => Facts::top(w),
        TOp::Un(u) => unary(u, args[0]),
        TOp::Bin(b) => binary(b, args[0], args[1]),
        TOp::Cmp(c) => match decide(c, args[0], args[1]) {
            Some(v) => Facts::constant(&BitVec::from_bool(v)),
            None => Facts::top(Width::W1),
        },
        TOp::Zext(to) if to.bits() <= 64 => zext_word(to, args[0]),
        TOp::Zext(to) => zext_wide(to, args[0]),
        TOp::Sext(to) if to.bits() <= 64 => sext_word(to, args[0]),
        TOp::Sext(to) => sext_wide(to, args[0]),
        TOp::Extract { lo, width } if args[0].width().bits() <= 64 => {
            extract_word(lo, width, args[0])
        }
        TOp::Extract { lo, width } => extract_wide(lo, width, args[0]),
        TOp::Concat => {
            let (h, l) = (args[0], args[1]);
            let cat = |x: &BitVec, y: &BitVec| BitVec::concat(x, y).ok();
            let (Some(z), Some(o), Some(lo), Some(hi)) = (
                cat(&h.known.known_zero(), &l.known.known_zero()),
                cat(&h.known.known_one(), &l.known.known_one()),
                cat(&h.urange.lo(), &l.urange.lo()),
                cat(&h.urange.hi(), &l.urange.hi()),
            ) else {
                return Facts::top(Width::W1);
            };
            let w = z.width();
            // hi·2^L + lo steps by gcd(stride_hi·2^L, stride_lo).
            let (sh, sl) = (h.urange.stride(), l.urange.stride());
            let lw = u32::from(l.width().bits());
            let stride = if sl == 0 {
                stride_shl(sh, lw)
            } else {
                let shifted = u128::from(sh % sl) * u128::from(pow2_mod(lw, sl));
                gcd(sl, (shifted % u128::from(sl)) as u64)
            };
            let u = strided(lo, hi, stride, URange::full(w));
            Facts::reduce(KnownBits::from_masks(z, o), u, SRange::full(w))
                .unwrap_or_else(|| Facts::top(w))
        }
        TOp::Select => {
            let (c, t, f) = (args[0], args[1], args[2]);
            match c.as_constant() {
                Some(v) if v.is_zero() => *f,
                Some(_) => *t,
                None => t.hull(f),
            }
        }
        TOp::Fp(d) => super::fp::transfer(&d, args),
    }
}

#[cfg(test)]
mod word_tests {
    use super::*;
    use crate::testutil::Rng;

    fn all_known(w: Width) -> Vec<KnownBits> {
        let n = 1u64 << w.bits();
        let mut v = Vec::new();
        for z in 0..n {
            for o in 0..n {
                if z & o == 0 {
                    v.push(kb(w, z, o));
                }
            }
        }
        v
    }

    /// Random facts of width `w`: often a constant or nothing known, otherwise random known
    /// bits, unsigned (strided) and signed ranges, reduced.
    fn random_facts(rng: &mut Rng, w: Width) -> Facts {
        let m = wmask(w);
        let r = |rng: &mut Rng| rng.next() & m;
        match rng.below(6) {
            0 => return Facts::constant(&bv(w, r(rng))),
            1 => return Facts::top(w),
            _ => {}
        }
        loop {
            let known = r(rng) & r(rng);
            let one = r(rng) & known;
            let k = kb(w, known & !one, one);
            let (x, y) = (r(rng), r(rng));
            let (lo, hi) = (x.min(y), x.max(y));
            let stride = if hi > lo && rng.below(3) == 0 {
                1 + rng.below(8)
            } else {
                1
            };
            let hi = if hi > lo {
                lo + (hi - lo) / stride * stride
            } else {
                hi
            };
            let u = URange::strided(bv(w, lo), bv(w, hi), stride)
                .or_else(|| URange::new(bv(w, lo), bv(w, hi)))
                .unwrap_or(URange::full(w));
            let s = if rng.below(2) == 0 {
                SRange::full(w)
            } else {
                let (p, q) = (r(rng), r(rng));
                let shift = 64 - u32::from(w.bits());
                let signed = |v: u64| ((v << shift) as i64) >> shift;
                let (p, q) = if signed(p) <= signed(q) {
                    (p, q)
                } else {
                    (q, p)
                };
                SRange::new(bv(w, p), bv(w, q)).unwrap_or(SRange::full(w))
            };
            if let Some(f) = Facts::reduce(k, u, s) {
                return f;
            }
        }
    }

    /// The carry chain on words is the one on `BitVec`s: every pair of known bits up to 4 bits.
    #[test]
    fn word_carries_are_the_bitvec_carries() {
        for bits in 1..=4 {
            let w = Width::new(bits).unwrap();
            let all = all_known(w);
            for a in &all {
                for b in &all {
                    for carry in [false, true] {
                        let (z, o) = kb_add_carry_word(a, b, carry, wmask(w));
                        assert_eq!(kb(w, z, o), kb_add_carry_wide(a, b, carry));
                    }
                }
            }
        }
    }

    /// The word transfers of `+ - & | ^` give the facts the `BitVec` ones give, at every width
    /// up to 8 and at 16, 32, 63 and 64.
    #[test]
    fn word_transfers_are_the_bitvec_transfers() {
        let mut rng = Rng(0x0077_0e1d);
        let widths = (1..=8).chain([16, 32, 63, 64]);
        for bits in widths {
            let w = Width::new(bits).unwrap();
            for _ in 0..4000 {
                let (a, b) = (random_facts(&mut rng, w), random_facts(&mut rng, w));
                for op in [BinOp::Add, BinOp::Sub] {
                    assert_eq!(
                        add_sub_word(op, &a, &b),
                        add_sub_wide(op, &a, &b),
                        "{op:?} {a:?} {b:?}"
                    );
                }
                for op in [BinOp::And, BinOp::Or, BinOp::Xor] {
                    assert_eq!(
                        bitwise_word(op, &a, &b),
                        bitwise_wide(op, &a, &b),
                        "{op:?} {a:?} {b:?}"
                    );
                }
            }
        }
    }
}
