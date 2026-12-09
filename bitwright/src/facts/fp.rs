//! Facts of floating-point operations.
//!
//! The facts of an encoding describe a set of floats: whether it may hold a NaN, and for each
//! sign an interval of values. Within one sign half, unsigned and signed order agree, so the
//! unsigned range bounds the negative magnitudes and the signed range the positive ones (the
//! pair describes `|x| ≤ 1` exactly, both signs included), and known bits snap the ends. An
//! operation is applied to the ends of its operands' value intervals, in the node's own rounding
//! mode: correct rounding is monotonic, so the results bound every result (at the corners of a
//! product or a quotient, and at both ends of a sum). Where the ends meet a special case (0 · ∞,
//! ∞ − ∞, a divisor that may be 0) the bound falls back to every value; a possible NaN is the
//! canonical one, one encoding. The result is encoded back as ranges, both zeros included when
//! the interval crosses 0.

use core::cmp::Ordering;

use super::Facts;
use super::known::KnownBits;
use super::range::{SRange, URange, slt, ult};
use super::transfer::span;
use crate::fp::node::Desc;
use crate::fp::{FpFormat, FpOp, RoundingMode};
use crate::ops::CmpOp;
use crate::{BitVec, Width};

/// A set of floats: a possible NaN and the non-NaN values between two encodings (by value).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Floats {
    pub(crate) nan: bool,
    /// The least and the greatest value (`None`: only NaN, or nothing).
    pub(crate) range: Option<(BitVec, BitVec)>,
}

impl Floats {
    /// Intersects two float sets of format `f`; `None` if empty.
    pub(crate) fn meet(f: FpFormat, a: Floats, b: Floats) -> Option<Floats> {
        let nan = a.nan && b.nan;
        let range = match (a.range, b.range) {
            (Some(ra), Some(rb)) => clamp_total(f, ra, rb),
            _ => None,
        };
        (nan || range.is_some()).then_some(Floats { nan, range })
    }

    /// Smallest float set holding both `a` and `b`.
    pub(crate) fn join(f: FpFormat, a: Floats, b: Floats) -> Floats {
        Floats {
            nan: a.nan || b.nan,
            range: hull(f, a.range, b.range),
        }
    }

    /// Negates every non-NaN member of `self`, preserving `nan`.
    pub(crate) fn negated(f: FpFormat, a: Floats) -> Floats {
        let range = a
            .range
            .map(|(lo, hi)| (f.neg(&hi).unwrap_or(hi), f.neg(&lo).unwrap_or(lo)));
        Floats { nan: a.nan, range }
    }

    /// Absolute value of every non-NaN member of `self`, preserving `nan`.
    pub(crate) fn abs_val(f: FpFormat, a: Floats) -> Floats {
        let range = a.range.map(|(lo, hi)| {
            let (alo, ahi) = (f.abs(&lo).unwrap_or(lo), f.abs(&hi).unwrap_or(hi));
            if !lo.msb() {
                (alo, ahi)
            } else if hi.msb() {
                (ahi, alo)
            } else {
                let top = if cmp(f, &alo, &ahi) == Ordering::Greater {
                    alo
                } else {
                    ahi
                };
                (f.zero(false), top)
            }
        });
        Floats { nan: a.nan, range }
    }

    /// Whether a concrete encoding `v` of format `f` is allowed by `self`.
    pub(crate) fn contains(f: FpFormat, a: &Floats, v: &BitVec) -> bool {
        if is(f, crate::fp::FpTest::Nan, v) {
            return a.nan;
        }
        let Some((lo, hi)) = a.range else {
            return false;
        };
        total_cmp(f, &lo, v) != Ordering::Greater && total_cmp(f, v, &hi) != Ordering::Greater
    }
}

fn sign(w: Width) -> BitVec {
    BitVec::smin(w)
}

fn add(a: &BitVec, b: &BitVec) -> BitVec {
    BitVec::bin_unchecked(crate::BinOp::Add, a, b)
}

fn sub(a: &BitVec, b: &BitVec) -> BitVec {
    BitVec::bin_unchecked(crate::BinOp::Sub, a, b)
}

/// The members of facts packed as words (up to 64 bits: known zeros, known ones, unsigned
/// bounds, stride, signed bounds) between `lo` and `hi`, within one sign half: [`span`] on a
/// machine word.
fn span_word(x: &[u64; 7], mask: u64, lo: u64, hi: u64, negative_half: bool) -> Option<(u64, u64)> {
    let sign = (mask >> 1) + 1;
    let (kz, ko, ulo, uhi, slo, shi) = (x[0], x[1], x[2], x[3], x[5], x[6]);
    let (slo_neg, shi_neg) = (slo & sign != 0, shi & sign != 0);
    let (sl, sh) = if negative_half {
        if !slo_neg {
            return None;
        }
        (slo, if shi_neg { shi } else { mask })
    } else {
        if shi_neg {
            return None;
        }
        (if slo_neg { 0 } else { slo }, shi)
    };
    let lo = lo.max(ulo).max(sl);
    let hi = hi.min(uhi).min(sh);
    if hi < lo {
        return None;
    }
    let lo = super::narrow::next_member(lo, kz, ko, mask)?;
    let hi = super::narrow::prev_member(hi, kz, ko, mask)?;
    (lo <= hi).then_some((lo, hi))
}

/// [`decode`] for formats of at most 64 bits.
fn decode_word(f: FpFormat, x: &Facts) -> Floats {
    let w = f.width();
    let bits = u32::from(w.bits());
    let mask = if bits == 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    };
    let sign = (mask >> 1) + 1;
    let inf = (u64::MAX >> (64 - f.eb())) << (f.sb() - 1);
    let words = super::to_words(x);
    // Nothing known (a symbol): every float.
    if words[0] | words[1] == 0
        && words[2] == 0
        && words[3] == mask
        && words[5] == sign
        && words[6] == mask >> 1
    {
        return Floats {
            nan: true,
            range: everything(f),
        };
    }
    let pos = span_word(&words, mask, 0, inf, false);
    let neg = span_word(&words, mask, sign, sign | inf, true);
    let nan = span_word(&words, mask, inf + 1, sign - 1, false).is_some()
        || span_word(&words, mask, (sign | inf) + 1, mask, true).is_some();
    let v = |u: u64| BitVec::from_canonical_u64(w, u);
    let range = match (neg, pos) {
        (Some((_, nhi)), Some((_, phi))) => Some((v(nhi), v(phi))),
        (Some((nlo, nhi)), None) => Some((v(nhi), v(nlo))),
        (None, Some((plo, phi))) => Some((v(plo), v(phi))),
        (None, None) => None,
    };
    Floats { nan, range }
}

/// The floats an encoding's facts allow.
pub(crate) fn decode(f: FpFormat, x: &Facts) -> Floats {
    if f.width().bits() <= 64 {
        return decode_word(f, x);
    }
    let w = f.width();
    let s = sign(w);
    let inf = f.inf(false);
    let one = BitVec::one(w);
    let pos = span(x, &BitVec::zero(w), &inf, false);
    let neg = span(x, &s, &add(&s, &inf), true);
    let nan = span(x, &add(&inf, &one), &sub(&s, &one), false).is_some()
        || span(x, &add(&add(&s, &inf), &one), &BitVec::ones(w), true).is_some();
    // Least: the most negative (greatest magnitude) when negatives exist; greatest likewise.
    let range = match (neg, pos) {
        (Some((_, nhi)), Some((_, phi))) => Some((nhi, phi)),
        (Some((nlo, nhi)), None) => Some((nhi, nlo)),
        (None, Some((plo, phi))) => Some((plo, phi)),
        (None, None) => None,
    };
    Floats { nan, range }
}

/// [`encode_with`] for formats of at most 64 bits.
fn encode_word_with(f: FpFormat, x: Floats, all_nans: bool) -> Facts {
    let w = f.width();
    let bits = u32::from(w.bits());
    let mask = if bits == 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    };
    let sign = (mask >> 1) + 1;
    let inf = (u64::MAX >> (64 - f.eb())) << (f.sb() - 1);
    let word = |v: &BitVec| v.limbs()[0];
    // Unsigned and signed hulls of the parts (a part is within one sign half).
    let (mut ulo, mut uhi, mut slo, mut shi) = (u64::MAX, 0u64, u64::MAX, 0u64);
    let mut add = |lo: u64, hi: u64| {
        ulo = ulo.min(lo);
        uhi = uhi.max(hi);
        // Signed order is unsigned order with the sign bit flipped.
        slo = slo.min(lo ^ sign);
        shi = shi.max(hi ^ sign);
    };
    if x.nan {
        if all_nans {
            add(inf + 1, sign - 1);
            add((sign | inf) + 1, mask);
        } else {
            let n = word(&f.nan());
            add(n, n);
        }
    }
    if let Some((lo, hi)) = x.range {
        let (l, h) = (word(&lo), word(&hi));
        let (l_neg, h_neg) = (l & sign != 0, h & sign != 0);
        let magnitude = |v: u64| v & !sign & mask;
        if l_neg {
            add(if h_neg { h } else { sign }, l);
        }
        if !h_neg {
            add(if l_neg { 0 } else { l }, h);
        }
        // Strictly across 0 (negative least, positive greatest, neither a zero): both zeros.
        if l_neg && !h_neg && magnitude(l) != 0 && magnitude(h) != 0 {
            add(sign, sign);
            add(0, 0);
        }
    }
    if ulo > uhi {
        return Facts::top(w);
    }
    let v = |u: u64| BitVec::from_canonical_u64(w, u);
    let u = URange::new(v(ulo), v(uhi)).unwrap_or(URange::full(w));
    let s = SRange::new(v(slo ^ sign), v(shi ^ sign)).unwrap_or(SRange::full(w));
    Facts::reduce(KnownBits::unknown(w), u, s).unwrap_or_else(|| Facts::top(w))
}

/// The facts of an encoding holding one of `x`'s floats (both zeros where the range crosses 0).
/// Forward results only ever produce the canonical NaN (`all_nans = false`); backward operand
/// constraints must admit every positive and negative NaN payload (`all_nans = true`).
fn encode_with(f: FpFormat, x: Floats, all_nans: bool) -> Facts {
    if f.width().bits() <= 64 {
        return encode_word_with(f, x, all_nans);
    }
    let w = f.width();
    let s = sign(w);
    let mut parts: Vec<(BitVec, BitVec)> = Vec::new();
    if x.nan {
        if all_nans {
            let inf = f.inf(false);
            let one = BitVec::one(w);
            parts.push((add(&inf, &one), sub(&s, &one)));
            parts.push((add(&add(&s, &inf), &one), BitVec::ones(w)));
        } else {
            let n = f.nan();
            parts.push((n, n));
        }
    }
    if let Some((lo, hi)) = x.range {
        let negative = |v: &BitVec| v.msb();
        // A range strictly across 0 may hold either zero (a cancellation's sign depends on the
        // mode); at its ends, the ends themselves carry their zeros' signs.
        let zero_inside = f.compare(&lo, &f.zero(false)) == Ok(Some(Ordering::Less))
            && f.compare(&hi, &f.zero(false)) == Ok(Some(Ordering::Greater));
        // Negative values: from the least (largest magnitude) up to −0 or `hi`.
        if negative(&lo) {
            let top = if negative(&hi) { hi } else { s };
            parts.push((top, lo));
        }
        if !negative(&hi) {
            let bottom = if negative(&lo) { BitVec::zero(w) } else { lo };
            parts.push((bottom, hi));
        }
        if zero_inside {
            parts.push((s, s));
            let z = BitVec::zero(w);
            parts.push((z, z));
        }
    }
    let Some(&(first_lo, first_hi)) = parts.first() else {
        return Facts::top(w);
    };
    let (mut ulo, mut uhi, mut slo, mut shi) = (first_lo, first_hi, first_lo, first_hi);
    for &(lo, hi) in &parts[1..] {
        if ult(&lo, &ulo) {
            ulo = lo;
        }
        if ult(&uhi, &hi) {
            uhi = hi;
        }
        if slt(&lo, &slo) {
            slo = lo;
        }
        if slt(&shi, &hi) {
            shi = hi;
        }
    }
    let u = URange::new(ulo, uhi).unwrap_or(URange::full(w));
    let sr = SRange::new(slo, shi).unwrap_or(SRange::full(w));
    Facts::reduce(KnownBits::unknown(w), u, sr).unwrap_or_else(|| Facts::top(w))
}

pub(crate) fn encode(f: FpFormat, x: Floats) -> Facts {
    encode_with(f, x, false)
}

pub(crate) fn encode_any_nan(f: FpFormat, x: Floats) -> Facts {
    encode_with(f, x, true)
}

/// The value order of two non-NaN encodings (`−0 = +0`).
fn cmp(f: FpFormat, a: &BitVec, b: &BitVec) -> Ordering {
    f.compare(a, b).ok().flatten().unwrap_or(Ordering::Equal)
}

/// The least and the greatest of non-NaN candidates, or `None` if any is a NaN.
fn bounds(f: FpFormat, vals: &[BitVec]) -> Option<(BitVec, BitVec)> {
    let mut lo = *vals.first()?;
    let mut hi = lo;
    for v in vals {
        if f.test(crate::fp::FpTest::Nan, v).ok()? {
            return None;
        }
        // Ties between zeros: keep −0 as the least and +0 as the greatest.
        if cmp(f, v, &lo) == Ordering::Less || (cmp(f, v, &lo) == Ordering::Equal && v.msb()) {
            lo = *v;
        }
        if cmp(f, v, &hi) == Ordering::Greater || (cmp(f, v, &hi) == Ordering::Equal && !v.msb()) {
            hi = *v;
        }
    }
    Some((lo, hi))
}

/// Every value from −∞ to +∞.
fn everything(f: FpFormat) -> Option<(BitVec, BitVec)> {
    Some((f.inf(true), f.inf(false)))
}

fn is(f: FpFormat, t: crate::fp::FpTest, v: &BitVec) -> bool {
    f.test(t, v).unwrap_or(true)
}

/// Whether the non-NaN range may hold a value passing `t`.
fn may(f: FpFormat, x: &Floats, t: crate::fp::FpTest) -> bool {
    use crate::fp::FpTest;
    let Some((lo, hi)) = x.range else {
        return false;
    };
    match t {
        FpTest::Zero => {
            cmp(f, &lo, &f.zero(false)) != Ordering::Greater
                && cmp(f, &hi, &f.zero(false)) != Ordering::Less
        }
        FpTest::Infinite => is(f, FpTest::Infinite, &lo) || is(f, FpTest::Infinite, &hi),
        _ => true,
    }
}

/// Whether an encoding of `f` with facts `x` may be a NaN, an infinity, a zero: what a rule's
/// floating-point guard predicates ask (each "no" a proof).
pub(crate) fn may_be(f: FpFormat, x: &Facts) -> (bool, bool, bool) {
    may_be_floats(f, &decode(f, x))
}

pub(crate) fn may_be_floats(f: FpFormat, d: &Floats) -> (bool, bool, bool) {
    use crate::fp::FpTest;
    (d.nan, may(f, d, FpTest::Infinite), may(f, d, FpTest::Zero))
}

fn may_pos_inf(f: FpFormat, x: &Floats) -> bool {
    x.range.is_some_and(|(_, hi)| hi == f.inf(false))
}

fn may_neg_inf(f: FpFormat, x: &Floats) -> bool {
    x.range.is_some_and(|(lo, _)| lo == f.inf(true))
}

/// Representative boundary points of `r` including finite neighbors of `±∞` and nonzero neighbors
/// of `±0` when inside `r`, so dropping a NaN corner (`0 · ∞`, `∞ / ∞`, `0 / 0`) never loses the
/// reachable non-NaN sub-interval.
fn boundary_points(f: FpFormat, (lo, hi): (BitVec, BitVec)) -> Vec<BitVec> {
    let mut pts = Vec::with_capacity(6);
    pts.push(lo);
    if hi != lo {
        pts.push(hi);
    }
    let one = BitVec::one(f.width());
    let mut push_if_in = |v: BitVec| {
        if total_cmp(f, &lo, &v) != Ordering::Greater
            && total_cmp(f, &v, &hi) != Ordering::Greater
            && !pts.contains(&v)
        {
            pts.push(v);
        }
    };
    if lo == f.inf(true) {
        push_if_in(sub(&f.inf(true), &one)); // -max_finite
    }
    if hi == f.inf(false) {
        push_if_in(sub(&f.inf(false), &one)); // +max_finite
    }
    if cmp(f, &lo, &f.zero(false)) != Ordering::Greater
        && cmp(f, &hi, &f.zero(false)) != Ordering::Less
    {
        push_if_in(add(&f.zero(true), &one)); // -min_subnormal
        push_if_in(one); // +min_subnormal
    }
    pts
}

/// Bounds of all non-NaN values in `vals`; `None` if every candidate is NaN.
fn bounds_non_nan(f: FpFormat, vals: &[BitVec]) -> Option<(BitVec, BitVec)> {
    let mut range: Option<(BitVec, BitVec)> = None;
    for v in vals {
        if is(f, crate::fp::FpTest::Nan, v) {
            continue;
        }
        range = Some(match range {
            None => (*v, *v),
            Some((mut lo, mut hi)) => {
                if cmp(f, v, &lo) == Ordering::Less
                    || (cmp(f, v, &lo) == Ordering::Equal && v.msb())
                {
                    lo = *v;
                }
                if cmp(f, v, &hi) == Ordering::Greater
                    || (cmp(f, v, &hi) == Ordering::Equal && !v.msb())
                {
                    hi = *v;
                }
                (lo, hi)
            }
        });
    }
    range
}

/// The facts of a floating-point operation's result (without sidecar).
pub(crate) fn transfer(d: &Desc, args: &[&Facts]) -> Facts {
    transfer_floats(d, args, &[None, None, None], false).0
}

/// Forward FP transfer using optional non-lossy sidecar `Floats` for operands and
/// same-operand correlation (`same_pair` when `n.a == n.b`). Returns the BV `Facts` plus the
/// non-lossy `(FpFormat, Floats)` sidecar for float-producing operations.
pub(crate) fn transfer_floats(
    d: &Desc,
    args: &[&Facts],
    fp_args: &[Option<Floats>],
    same_pair: bool,
) -> (Facts, Option<(FpFormat, Floats)>) {
    use crate::fp::FpTest;
    let f = d.format;
    let x: Vec<Floats> = match d.op {
        FpOp::FromSInt(_) | FpOp::FromUInt(_) => Vec::new(),
        _ => args
            .iter()
            .enumerate()
            .map(|(k, a)| {
                let dec = decode(f, a);
                match fp_args.get(k).copied().flatten() {
                    Some(side) => Floats::meet(f, dec, side).unwrap_or(Floats {
                        nan: false,
                        range: None,
                    }),
                    None => dec,
                }
            })
            .collect(),
    };
    let nan_in = x.iter().any(|v| v.nan);
    let op2 = |g: &dyn Fn(&BitVec, &BitVec) -> BitVec| -> Option<(BitVec, BitVec)> {
        let ((alo, ahi), (blo, bhi)) = (x[0].range?, x[1].range?);
        bounds(
            f,
            &[g(&alo, &blo), g(&alo, &bhi), g(&ahi, &blo), g(&ahi, &bhi)],
        )
    };
    let op2_non_nan = |g: &dyn Fn(&BitVec, &BitVec) -> BitVec| -> Option<(BitVec, BitVec)> {
        let (ra, rb) = (x[0].range?, x[1].range?);
        let pa = boundary_points(f, ra);
        let pb = boundary_points(f, rb);
        let mut vals = Vec::with_capacity(pa.len() * pb.len());
        for p in &pa {
            for q in &pb {
                vals.push(g(p, q));
            }
        }
        bounds_non_nan(f, &vals)
    };
    let emit = |out_f: FpFormat, nan: bool, range: Option<(BitVec, BitVec)>| {
        let fl = Floats { nan, range };
        (encode(out_f, fl), Some((out_f, fl)))
    };
    let float = |nan: bool, range: Option<(BitVec, BitVec)>| emit(f, nan, range);
    match d.op {
        FpOp::Add(rm) => {
            let (a, b) = (&x[0], &x[1]);
            // ∞ − ∞ only happens when opposite-signed infinities can meet.
            let inf_clash = (may_pos_inf(f, a) && may_neg_inf(f, b))
                || (may_neg_inf(f, a) && may_pos_inf(f, b));
            let range = if a.range.is_none() || b.range.is_none() {
                None
            } else if inf_clash {
                // Only singleton `(+∞) + (-∞)` has no non-NaN pairs.
                let (Some((alo, ahi)), Some((blo, bhi))) = (a.range, b.range) else {
                    unreachable!();
                };
                if alo == ahi && blo == bhi {
                    None
                } else {
                    everything(f)
                }
            } else {
                op2(&|p, q| f.add(rm, p, q).unwrap_or(f.nan())).or_else(|| everything(f))
            };
            float(nan_in || inf_clash, range)
        }
        FpOp::Mul(rm) if same_pair => {
            // `x * x` is never negative (`(±0)^2 = +0`, `(±∞)^2 = +∞`) and never triggers `0 * ∞`.
            let a = &x[0];
            let range = a.range.and_then(|(lo, hi)| {
                let (alo, ahi) = (f.abs(&lo).unwrap_or(lo), f.abs(&hi).unwrap_or(hi));
                let mag_hi = if cmp(f, &alo, &ahi) == Ordering::Greater {
                    alo
                } else {
                    ahi
                };
                let mag_lo = if cmp(f, &lo, &f.zero(false)) != Ordering::Greater
                    && cmp(f, &hi, &f.zero(false)) != Ordering::Less
                {
                    f.zero(false)
                } else if cmp(f, &alo, &ahi) == Ordering::Less {
                    alo
                } else {
                    ahi
                };
                bounds(
                    f,
                    &[
                        f.mul(rm, &mag_lo, &mag_lo).unwrap_or(f.nan()),
                        f.mul(rm, &mag_hi, &mag_hi).unwrap_or(f.nan()),
                    ],
                )
            });
            float(a.nan, range)
        }
        FpOp::Mul(rm) => {
            let (a, b) = (&x[0], &x[1]);
            let zero_inf = (may(f, a, FpTest::Zero) && may(f, b, FpTest::Infinite))
                || (may(f, a, FpTest::Infinite) && may(f, b, FpTest::Zero));
            let range = if a.range.is_none() || b.range.is_none() {
                None
            } else if zero_inf {
                op2_non_nan(&|p, q| f.mul(rm, p, q).unwrap_or(f.nan()))
            } else {
                op2(&|p, q| f.mul(rm, p, q).unwrap_or(f.nan())).or_else(|| everything(f))
            };
            float(nan_in || zero_inf, range)
        }
        FpOp::Div(rm) => {
            let (a, b) = (&x[0], &x[1]);
            let both_zero = may(f, a, FpTest::Zero) && may(f, b, FpTest::Zero);
            let both_inf = may(f, a, FpTest::Infinite) && may(f, b, FpTest::Infinite);
            let range = match (a.range, b.range) {
                (None, _) | (_, None) => None,
                (Some(_), Some((blo, bhi))) => {
                    let b_single_sign = total_cmp(f, &blo, &f.zero(false)) != Ordering::Less
                        || total_cmp(f, &bhi, &f.zero(true)) != Ordering::Greater;
                    if !may(f, b, FpTest::Zero) || b_single_sign {
                        if both_zero || both_inf {
                            op2_non_nan(&|p, q| f.div(rm, p, q).unwrap_or(f.nan()))
                        } else {
                            op2(&|p, q| f.div(rm, p, q).unwrap_or(f.nan()))
                                .or_else(|| everything(f))
                        }
                    } else {
                        everything(f)
                    }
                }
            };
            float(nan_in || both_zero || both_inf, range)
        }
        FpOp::Fma(rm) => {
            let (a, b, c) = (&x[0], &x[1], &x[2]);
            let zero_inf = !same_pair
                && ((may(f, a, FpTest::Zero) && may(f, b, FpTest::Infinite))
                    || (may(f, a, FpTest::Infinite) && may(f, b, FpTest::Zero)));
            let inf_clash = if same_pair {
                // `x * x` is always `>= +0`, so `Inf - Inf` only occurs when `c` can be `-Inf`.
                may(f, a, FpTest::Infinite) && c.range.is_some_and(|(clo, _)| clo == f.inf(true))
            } else {
                (may(f, a, FpTest::Infinite) || may(f, b, FpTest::Infinite))
                    && may(f, c, FpTest::Infinite)
            };
            let range = match (a.range, b.range, c.range) {
                (Some(ra), Some(rb), Some(rc)) => {
                    let pa = if zero_inf || inf_clash {
                        boundary_points(f, ra)
                    } else {
                        vec![ra.0, ra.1]
                    };
                    let pb = if same_pair {
                        Vec::new()
                    } else if zero_inf || inf_clash {
                        boundary_points(f, rb)
                    } else {
                        vec![rb.0, rb.1]
                    };
                    let pc = if inf_clash {
                        boundary_points(f, rc)
                    } else {
                        vec![rc.0, rc.1]
                    };
                    let mut v = Vec::new();
                    if same_pair {
                        for p in &pa {
                            for r in &pc {
                                if let Ok(val) = f.fma(rm, p, p, r)
                                    && !is(f, FpTest::Nan, &val)
                                {
                                    v.push(val);
                                }
                            }
                        }
                        // If `0` is in `ra`, `0 * 0 + c = c` is also an extremum of `x^2 + c`.
                        if cmp(f, &ra.0, &f.zero(false)) != Ordering::Greater
                            && cmp(f, &ra.1, &f.zero(false)) != Ordering::Less
                        {
                            let z = f.zero(false);
                            for r in &pc {
                                if let Ok(val) = f.fma(rm, &z, &z, r)
                                    && !is(f, FpTest::Nan, &val)
                                {
                                    v.push(val);
                                }
                            }
                        }
                    } else {
                        for p in &pa {
                            for q in &pb {
                                for r in &pc {
                                    if let Ok(val) = f.fma(rm, p, q, r)
                                        && !is(f, FpTest::Nan, &val)
                                    {
                                        v.push(val);
                                    }
                                }
                            }
                        }
                    }
                    bounds(f, &v).or_else(|| everything(f))
                }
                _ => None,
            };
            float(nan_in || zero_inf || inf_clash, range)
        }
        FpOp::Sqrt(rm) => {
            let a = &x[0];
            match a.range {
                Some((lo, hi)) => {
                    let negative = cmp(f, &lo, &f.zero(false)) == Ordering::Less;
                    let lo = if negative { f.zero(true) } else { lo };
                    let range = if cmp(f, &hi, &f.zero(false)) == Ordering::Less {
                        None
                    } else {
                        bounds(
                            f,
                            &[
                                f.sqrt(rm, &lo).unwrap_or(f.nan()),
                                f.sqrt(rm, &hi).unwrap_or(f.nan()),
                            ],
                        )
                    };
                    float(nan_in || negative, range)
                }
                None => float(true, None),
            }
        }
        FpOp::RoundToIntegral(rm) => {
            let range = x[0].range.and_then(|(lo, hi)| {
                bounds(
                    f,
                    &[
                        f.round_to_integral(rm, &lo).unwrap_or(f.nan()),
                        f.round_to_integral(rm, &hi).unwrap_or(f.nan()),
                    ],
                )
            });
            float(nan_in, range)
        }
        FpOp::Rem => {
            let (a, b) = (&x[0], &x[1]);
            // `±∞ rem b` and `a rem ±0` are always NaN.
            let a_only_inf = a
                .range
                .is_some_and(|(lo, hi)| lo == hi && is(f, FpTest::Infinite, &lo));
            let b_only_zero = b
                .range
                .is_some_and(|(lo, hi)| is(f, FpTest::Zero, &lo) && is(f, FpTest::Zero, &hi));
            if a_only_inf || b_only_zero {
                return float(true, None);
            }
            // |a rem b| ≤ min(|a|, |b| / 2).
            let magnitude = |r: (BitVec, BitVec)| {
                let (lo, hi) = r;
                let (l, h) = (f.abs(&lo).unwrap_or(lo), f.abs(&hi).unwrap_or(hi));
                if cmp(f, &l, &h) == Ordering::Greater {
                    l
                } else {
                    h
                }
            };
            let nan = nan_in || may(f, a, FpTest::Infinite) || may(f, b, FpTest::Zero);
            let range = match (a.range, b.range) {
                (Some(ra), Some(rb)) => {
                    let ma = magnitude(ra);
                    let two = f
                        .round_rational(RoundingMode::Rne, false, &[2], &[1])
                        .unwrap_or(f.inf(false));
                    let mb = f
                        .div(RoundingMode::Rtp, &magnitude(rb), &two)
                        .unwrap_or(f.inf(false));
                    let m = if cmp(f, &ma, &mb) == Ordering::Less {
                        ma
                    } else {
                        mb
                    };
                    let m = if is(f, FpTest::Nan, &m) {
                        f.inf(false)
                    } else {
                        m
                    };
                    Some((f.neg(&m).unwrap_or(m), m))
                }
                _ => None,
            };
            float(nan, range)
        }
        FpOp::Min | FpOp::Max => {
            let (a, b) = (&x[0], &x[1]);
            let pick = |p: &BitVec, q: &BitVec| {
                if d.op == FpOp::Min {
                    f.min(p, q).unwrap_or(*p)
                } else {
                    f.max(p, q).unwrap_or(*p)
                }
            };
            let mut range = match (a.range, b.range) {
                (Some((alo, ahi)), Some((blo, bhi))) => {
                    bounds(f, &[pick(&alo, &blo), pick(&ahi, &bhi)])
                }
                _ => None,
            };
            // A NaN operand leaves the other operand's value.
            for (v, other) in [(a, b), (b, a)] {
                if v.nan {
                    range = hull(f, range, other.range);
                }
            }
            float(a.nan && b.nan, range)
        }
        FpOp::Eq | FpOp::Lt | FpOp::Le => {
            let cmp_op = match d.op {
                FpOp::Eq => CmpOp::Eq,
                FpOp::Lt => CmpOp::Slt,
                _ => CmpOp::Sle,
            };
            let bv = match decide(f, cmp_op, &x[0], &x[1]) {
                Some(v) => Facts::constant(&BitVec::from_bool(v)),
                None => Facts::top(Width::W1),
            };
            (bv, None)
        }
        FpOp::Convert { to, rm } => {
            let range = x[0].range.and_then(|(lo, hi)| {
                bounds(
                    to,
                    &[
                        f.convert(to, rm, &lo).unwrap_or(to.nan()),
                        f.convert(to, rm, &hi).unwrap_or(to.nan()),
                    ],
                )
            });
            emit(to, nan_in, range)
        }
        FpOp::FromSInt(rm) | FpOp::FromUInt(rm) => {
            let a = args[0];
            let (lo, hi) = match d.op {
                FpOp::FromSInt(_) => (a.srange.lo(), a.srange.hi()),
                _ => (a.urange.lo(), a.urange.hi()),
            };
            let conv = |v: &BitVec| match d.op {
                FpOp::FromSInt(_) => f.from_sint(rm, v),
                _ => f.from_uint(rm, v),
            };
            float(false, bounds(f, &[conv(&lo), conv(&hi)]))
        }
        FpOp::ToSInt(rm, w) | FpOp::ToUInt(rm, w) => {
            let signed = matches!(d.op, FpOp::ToSInt(..));
            let conv = |v: &BitVec| {
                if signed {
                    f.to_sint(rm, v, w)
                } else {
                    f.to_uint(rm, v, w)
                }
                .unwrap_or(BitVec::zero(w))
            };
            let mut ends: Vec<BitVec> = Vec::new();
            if let Some((lo, hi)) = x[0].range {
                ends.push(conv(&lo));
                ends.push(conv(&hi));
            }
            if nan_in {
                ends.push(BitVec::zero(w));
            }
            let Some(&first) = ends.first() else {
                return (Facts::top(w), None);
            };
            let (mut lo, mut hi) = (first, first);
            for e in &ends {
                let less = if signed { slt(e, &lo) } else { ult(e, &lo) };
                let more = if signed { slt(&hi, e) } else { ult(&hi, e) };
                if less {
                    lo = *e;
                }
                if more {
                    hi = *e;
                }
            }
            let known = KnownBits::unknown(w);
            let bv = if signed {
                let s = SRange::new(lo, hi).unwrap_or(SRange::full(w));
                Facts::reduce(known, URange::full(w), s).unwrap_or_else(|| Facts::top(w))
            } else {
                let u = URange::new(lo, hi).unwrap_or(URange::full(w));
                Facts::reduce(known, u, SRange::full(w)).unwrap_or_else(|| Facts::top(w))
            };
            (bv, None)
        }
    }
}

/// The smallest range holding both (either may be absent).
fn hull(
    f: FpFormat,
    a: Option<(BitVec, BitVec)>,
    b: Option<(BitVec, BitVec)>,
) -> Option<(BitVec, BitVec)> {
    match (a, b) {
        (Some((alo, ahi)), Some((blo, bhi))) => bounds(f, &[alo, ahi, blo, bhi]),
        (x, None) | (None, x) => x,
    }
}

/// Decides `a = b` (`Eq`), `a < b` (`Slt`) or `a ≤ b` (`Sle`) on floats, if the sets decide it:
/// true needs no NaN and the ranges ordered; false needs the ranges ordered the other way (a
/// NaN makes every comparison false).
fn decide(f: FpFormat, op: CmpOp, a: &Floats, b: &Floats) -> Option<bool> {
    let no_nan = !a.nan && !b.nan;
    let (Some((alo, ahi)), Some((blo, bhi))) = (a.range, b.range) else {
        // Only NaNs on one side: every comparison is false.
        return (a.range.is_none() && a.nan || b.range.is_none() && b.nan).then_some(false);
    };
    let c = |p: &BitVec, q: &BitVec| cmp(f, p, q);
    match op {
        CmpOp::Eq => {
            if c(&ahi, &blo) == Ordering::Less || c(&bhi, &alo) == Ordering::Less {
                Some(false)
            } else if no_nan
                && c(&alo, &ahi) == Ordering::Equal
                && c(&blo, &bhi) == Ordering::Equal
                && c(&alo, &blo) == Ordering::Equal
            {
                Some(true)
            } else {
                None
            }
        }
        CmpOp::Slt => {
            if no_nan && c(&ahi, &blo) == Ordering::Less {
                Some(true)
            } else if c(&alo, &bhi) != Ordering::Less {
                Some(false)
            } else {
                None
            }
        }
        _ => {
            if no_nan && c(&ahi, &blo) != Ordering::Greater {
                Some(true)
            } else if c(&alo, &bhi) == Ordering::Greater {
                Some(false)
            } else {
                None
            }
        }
    }
}

/// Total order on non-NaN encodings (`−0 < +0`).
fn total_cmp(f: FpFormat, a: &BitVec, b: &BitVec) -> Ordering {
    match cmp(f, a, b) {
        Ordering::Equal => match (a.msb(), b.msb()) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            _ => Ordering::Equal,
        },
        ord => ord,
    }
}

fn max_total(f: FpFormat, a: BitVec, b: BitVec) -> BitVec {
    if total_cmp(f, &a, &b) == Ordering::Less {
        b
    } else {
        a
    }
}

fn min_total(f: FpFormat, a: BitVec, b: BitVec) -> BitVec {
    if total_cmp(f, &a, &b) == Ordering::Greater {
        b
    } else {
        a
    }
}

/// Intersects two non-NaN intervals in [`total_cmp`] order.
fn clamp_total(
    f: FpFormat,
    (alo, ahi): (BitVec, BitVec),
    (blo, bhi): (BitVec, BitVec),
) -> Option<(BitVec, BitVec)> {
    let lo = max_total(f, alo, blo);
    let hi = min_total(f, ahi, bhi);
    (total_cmp(f, &lo, &hi) != Ordering::Greater).then_some((lo, hi))
}

/// Greatest non-NaN encoding (in [`total_cmp`]) with `x <_fp v`, if any (`None` at `−∞`).
fn strictly_below(f: FpFormat, v: &BitVec) -> Option<BitVec> {
    let w = f.width();
    let one = BitVec::one(w);
    if *v == f.inf(true) {
        None
    } else if is(f, crate::fp::FpTest::Zero, v) {
        Some(add(&f.zero(true), &one))
    } else if v.msb() {
        Some(add(v, &one))
    } else {
        Some(sub(v, &one))
    }
}

/// Least non-NaN encoding (in [`total_cmp`]) with `x >_fp v`, if any (`None` at `+∞`).
fn strictly_above(f: FpFormat, v: &BitVec) -> Option<BitVec> {
    let w = f.width();
    let one = BitVec::one(w);
    if *v == f.inf(false) {
        None
    } else if is(f, crate::fp::FpTest::Zero, v) {
        Some(one)
    } else if !v.msb() {
        Some(add(v, &one))
    } else {
        Some(sub(v, &one))
    }
}

/// Greatest non-NaN encoding (in [`total_cmp`]) with `x <=_fp v` (`−0` widens to `+0`).
fn at_most(f: FpFormat, v: &BitVec) -> BitVec {
    if *v == f.zero(true) {
        f.zero(false)
    } else {
        *v
    }
}

/// Least non-NaN encoding (in [`total_cmp`]) with `x >=_fp v` (`+0` widens to `−0`).
fn at_least(f: FpFormat, v: &BitVec) -> BitVec {
    if *v == f.zero(false) {
        f.zero(true)
    } else {
        *v
    }
}

/// Removes encodings equal in FP value to `v` (`±0` removes both zeros) from an endpoint of
/// `range`; `None` if nothing remains.
fn exclude_val(
    f: FpFormat,
    range: Option<(BitVec, BitVec)>,
    v: &BitVec,
) -> Option<(BitVec, BitVec)> {
    let (mut lo, mut hi) = range?;
    if cmp(f, &lo, &hi) == Ordering::Equal && cmp(f, &lo, v) == Ordering::Equal {
        return None;
    }
    let w = f.width();
    let one = BitVec::one(w);
    if cmp(f, &lo, v) == Ordering::Equal {
        lo = if is(f, crate::fp::FpTest::Zero, v) {
            one
        } else {
            strictly_above(f, v)?
        };
    }
    if cmp(f, &hi, v) == Ordering::Equal {
        hi = if is(f, crate::fp::FpTest::Zero, v) {
            add(&f.zero(true), &one)
        } else {
            strictly_below(f, v)?
        };
    }
    (total_cmp(f, &lo, &hi) != Ordering::Greater).then_some((lo, hi))
}

/// Meets `arg` with `encode_any_nan(f, target)`: `None` if contradictory, `Some(None)` if nothing
/// beyond `arg` is learned.
fn refine_arg(arg: &Facts, f: FpFormat, target: Floats) -> Option<Option<Facts>> {
    if !target.nan && target.range.is_none() {
        return None;
    }
    let refined = arg.meet(&encode_any_nan(f, target))?;
    Some((refined != *arg).then_some(refined))
}

fn prev_down(f: FpFormat, v: &BitVec) -> BitVec {
    strictly_below(f, v).unwrap_or_else(|| f.inf(true))
}

fn next_up(f: FpFormat, v: &BitVec) -> BitVec {
    strictly_above(f, v).unwrap_or_else(|| f.inf(false))
}

/// Backward transfer for a floating-point operation given result facts `r` and operand `args`.
pub(super) fn backward(d: Desc, r: &Facts, args: &[&Facts]) -> super::backward::Operands {
    backward_floats(d, r, None, args, &[None, None, None]).map(|(bv, _)| bv)
}

/// Per-operand BV facts and non-lossy FP sidecar facts returned by [`backward_floats`].
pub(crate) type BackwardFpOut = ([Option<Facts>; 3], [Option<(FpFormat, Floats)>; 3]);

/// Backward transfer also consuming and returning non-lossy `Floats` sidecar constraints so
/// `assume_false(1.0 < x)` retains `x <= 1.0 ∨ isNaN(x)` without NaN-hull collapse.
pub(crate) fn backward_floats(
    d: Desc,
    r: &Facts,
    r_fp: Option<Floats>,
    args: &[&Facts],
    arg_fp: &[Option<Floats>],
) -> Option<BackwardFpOut> {
    use crate::fp::FpTest;
    let f = d.format;
    let decode_arg = |k: usize| -> Option<Floats> {
        let dec = decode(f, args[k]);
        match arg_fp.get(k).copied().flatten() {
            Some(side) => Floats::meet(f, dec, side),
            None => Some(dec),
        }
    };
    let decode_res = |out_f: FpFormat| -> Option<Floats> {
        let dec = decode(out_f, r);
        match r_fp {
            Some(side) => Floats::meet(out_f, dec, side),
            None => Some(dec),
        }
    };
    // If the forward image cannot intersect `r`, no concrete input tuple maps into `r`.
    let (fwd_bv, fwd_fp) = transfer_floats(&d, args, arg_fp, false);
    fwd_bv.meet(r)?;
    if let (Some((out_f, fl_fwd)), Some(fl_r)) = (fwd_fp, r_fp) {
        Floats::meet(out_f, fl_fwd, fl_r)?;
    }
    let mut fp_out: [Option<(FpFormat, Floats)>; 3] = [None, None, None];
    match d.op {
        FpOp::Eq | FpOp::Lt | FpOp::Le => {
            let Some(rv) = r.as_constant() else {
                return Some(([None, None, None], fp_out));
            };
            let holds = !rv.is_zero();
            let (da, db) = (decode_arg(0)?, decode_arg(1)?);
            if holds {
                // Every IEEE comparison is false when either operand is a NaN.
                let (Some((alo, ahi)), Some((blo, bhi))) = (da.range, db.range) else {
                    return None;
                };
                let (ra, rb) = match d.op {
                    FpOp::Eq => {
                        if cmp(f, &alo, &bhi) == Ordering::Greater
                            || cmp(f, &blo, &ahi) == Ordering::Greater
                        {
                            return None;
                        }
                        let mut lo = if cmp(f, &alo, &blo) == Ordering::Greater {
                            alo
                        } else {
                            blo
                        };
                        let mut hi = if cmp(f, &ahi, &bhi) == Ordering::Less {
                            ahi
                        } else {
                            bhi
                        };
                        if is(f, FpTest::Zero, &lo) {
                            lo = f.zero(true);
                        }
                        if is(f, FpTest::Zero, &hi) {
                            hi = f.zero(false);
                        }
                        (
                            clamp_total(f, (alo, ahi), (lo, hi))?,
                            clamp_total(f, (blo, bhi), (lo, hi))?,
                        )
                    }
                    FpOp::Lt => {
                        if cmp(f, &alo, &bhi) != Ordering::Less {
                            return None;
                        }
                        let a_hi = strictly_below(f, &bhi)?;
                        let b_lo = strictly_above(f, &alo)?;
                        (
                            clamp_total(f, (alo, ahi), (f.inf(true), a_hi))?,
                            clamp_total(f, (blo, bhi), (b_lo, f.inf(false)))?,
                        )
                    }
                    _ => {
                        if cmp(f, &alo, &bhi) == Ordering::Greater {
                            return None;
                        }
                        let a_hi = at_most(f, &bhi);
                        let b_lo = at_least(f, &alo);
                        (
                            clamp_total(f, (alo, ahi), (f.inf(true), a_hi))?,
                            clamp_total(f, (blo, bhi), (b_lo, f.inf(false)))?,
                        )
                    }
                };
                let ta = Floats {
                    nan: false,
                    range: Some(ra),
                };
                let tb = Floats {
                    nan: false,
                    range: Some(rb),
                };
                if ta != da {
                    fp_out[0] = Some((f, ta));
                }
                if tb != db {
                    fp_out[1] = Some((f, tb));
                }
                let fa = refine_arg(args[0], f, ta)?;
                let fb = refine_arg(args[1], f, tb)?;
                Some(([fa, fb, None], fp_out))
            } else {
                let (mut ta, mut tb) = (da, db);
                if !db.nan {
                    let (blo, bhi) = db.range?;
                    ta.range = match d.op {
                        FpOp::Eq if cmp(f, &blo, &bhi) == Ordering::Equal => {
                            exclude_val(f, ta.range, &blo)
                        }
                        FpOp::Eq => ta.range,
                        FpOp::Lt => ta
                            .range
                            .and_then(|ra| clamp_total(f, ra, (at_least(f, &blo), f.inf(false)))),
                        _ => ta.range.and_then(|ra| {
                            strictly_above(f, &blo)
                                .and_then(|lo| clamp_total(f, ra, (lo, f.inf(false))))
                        }),
                    };
                }
                if !da.nan {
                    let (alo, ahi) = da.range?;
                    tb.range = match d.op {
                        FpOp::Eq if cmp(f, &alo, &ahi) == Ordering::Equal => {
                            exclude_val(f, tb.range, &alo)
                        }
                        FpOp::Eq => tb.range,
                        FpOp::Lt => tb
                            .range
                            .and_then(|rb| clamp_total(f, rb, (f.inf(true), at_most(f, &ahi)))),
                        _ => tb.range.and_then(|rb| {
                            strictly_below(f, &ahi)
                                .and_then(|hi| clamp_total(f, rb, (f.inf(true), hi)))
                        }),
                    };
                }
                if ta != da {
                    fp_out[0] = Some((f, ta));
                }
                if tb != db {
                    fp_out[1] = Some((f, tb));
                }
                let fa = refine_arg(args[0], f, ta)?;
                let fb = refine_arg(args[1], f, tb)?;
                Some(([fa, fb, None], fp_out))
            }
        }
        FpOp::Add(_) | FpOp::Mul(_) | FpOp::Div(_) | FpOp::Fma(_) | FpOp::Rem => {
            let dr = decode_res(f)?;
            let res_may_nan = dr.nan && r.contains(&f.nan());
            if !res_may_nan && dr.range.is_none() {
                return None;
            }
            if res_may_nan {
                return Some(([None, None, None], fp_out));
            }
            let (rlo, rhi) = dr.range?;
            let lo_pad = prev_down(f, &rlo);
            let hi_pad = next_up(f, &rhi);
            let da = decode_arg(0)?;
            let db = decode_arg(1)?;
            let mut targets = [da, db, if args.len() > 2 { decode_arg(2)? } else { da }];
            for t in targets.iter_mut().take(args.len()) {
                t.nan = false;
            }
            match d.op {
                FpOp::Add(_) => {
                    // `a + b ∈ [rlo, rhi]` => `a ∈ [lo_pad - bhi, hi_pad - blo]` (and symmetrically).
                    let refine_addend = |own: &mut Floats, other: Floats| {
                        let Some((olo, ohi)) = other.range else {
                            return;
                        };
                        let a_lo = if !is(f, FpTest::Infinite, &lo_pad)
                            && !is(f, FpTest::Infinite, &ohi)
                        {
                            at_least(
                                f,
                                &f.sub(RoundingMode::Rtn, &lo_pad, &ohi)
                                    .unwrap_or(f.inf(true)),
                            )
                        } else {
                            f.inf(true)
                        };
                        let a_hi = if !is(f, FpTest::Infinite, &hi_pad)
                            && !is(f, FpTest::Infinite, &olo)
                        {
                            at_most(
                                f,
                                &f.sub(RoundingMode::Rtp, &hi_pad, &olo)
                                    .unwrap_or(f.inf(false)),
                            )
                        } else {
                            f.inf(false)
                        };
                        own.range = own.range.and_then(|r0| clamp_total(f, r0, (a_lo, a_hi)));
                    };
                    refine_addend(&mut targets[0], db);
                    refine_addend(&mut targets[1], da);
                }
                FpOp::Mul(_) => {
                    // `a * b ∈ [rlo, rhi]` with finite nonzero `b` => `a ∈ [min(r/b), max(r/b)]`.
                    let refine_factor = |own: &mut Floats, other: Floats| {
                        let Some((olo, ohi)) = other.range else {
                            return;
                        };
                        let nonzero_finite = !is(f, FpTest::Infinite, &olo)
                            && !is(f, FpTest::Infinite, &ohi)
                            && (cmp(f, &olo, &f.zero(false)) == Ordering::Greater
                                || cmp(f, &ohi, &f.zero(false)) == Ordering::Less);
                        if !nonzero_finite
                            || is(f, FpTest::Infinite, &lo_pad)
                            || is(f, FpTest::Infinite, &hi_pad)
                        {
                            return;
                        }
                        let mut lows = Vec::with_capacity(4);
                        let mut highs = Vec::with_capacity(4);
                        for rv in [&lo_pad, &hi_pad] {
                            for bv in [&olo, &ohi] {
                                if let Ok(v) = f.div(RoundingMode::Rtn, rv, bv) {
                                    lows.push(v);
                                }
                                if let Ok(v) = f.div(RoundingMode::Rtp, rv, bv) {
                                    highs.push(v);
                                }
                            }
                        }
                        if let (Some((a_lo, _)), Some((_, a_hi))) =
                            (bounds(f, &lows), bounds(f, &highs))
                        {
                            own.range = own.range.and_then(|r0| {
                                clamp_total(f, r0, (at_least(f, &a_lo), at_most(f, &a_hi)))
                            });
                        }
                    };
                    refine_factor(&mut targets[0], db);
                    refine_factor(&mut targets[1], da);
                }
                FpOp::Div(_) => {
                    // `a / b ∈ [rlo, rhi]` finite with finite `b` => `a = (a / b) * b` bounded by corners.
                    if let Some((blo, bhi)) = db.range
                        && !is(f, FpTest::Infinite, &blo)
                        && !is(f, FpTest::Infinite, &bhi)
                        && !is(f, FpTest::Infinite, &lo_pad)
                        && !is(f, FpTest::Infinite, &hi_pad)
                    {
                        let mut lows = Vec::with_capacity(4);
                        let mut highs = Vec::with_capacity(4);
                        for rv in [&lo_pad, &hi_pad] {
                            for bv in [&blo, &bhi] {
                                if let Ok(v) = f.mul(RoundingMode::Rtn, rv, bv) {
                                    lows.push(v);
                                }
                                if let Ok(v) = f.mul(RoundingMode::Rtp, rv, bv) {
                                    highs.push(v);
                                }
                            }
                        }
                        if let (Some((a_lo, _)), Some((_, a_hi))) =
                            (bounds(f, &lows), bounds(f, &highs))
                        {
                            targets[0].range = targets[0].range.and_then(|r0| {
                                clamp_total(f, r0, (at_least(f, &a_lo), at_most(f, &a_hi)))
                            });
                        }
                    }
                }
                FpOp::Rem => {
                    let one = BitVec::one(f.width());
                    let max_pos = sub(&f.inf(false), &one);
                    let max_neg = sub(&f.inf(true), &one);
                    targets[0].range = targets[0]
                        .range
                        .and_then(|rk| clamp_total(f, rk, (max_neg, max_pos)));
                    targets[1].range = exclude_val(f, targets[1].range, &f.zero(false));
                }
                FpOp::Fma(_) => {
                    // `a * b + c ∈ [rlo, rhi]` => bound `c` via `r - a * b` (using directed
                    // rounding on the product endpoints) and bound `a`/`b` when `c` and the
                    // other factor are finite and nonzero.
                    if !is(f, FpTest::Infinite, &lo_pad) && !is(f, FpTest::Infinite, &hi_pad) {
                        if let (Some((alo, ahi)), Some((blo, bhi))) = (da.range, db.range)
                            && !is(f, FpTest::Infinite, &alo)
                            && !is(f, FpTest::Infinite, &ahi)
                            && !is(f, FpTest::Infinite, &blo)
                            && !is(f, FpTest::Infinite, &bhi)
                        {
                            let mut plows = Vec::with_capacity(4);
                            let mut phighs = Vec::with_capacity(4);
                            for av in [&alo, &ahi] {
                                for bv in [&blo, &bhi] {
                                    if let Ok(v) = f.mul(RoundingMode::Rtn, av, bv) {
                                        plows.push(v);
                                    }
                                    if let Ok(v) = f.mul(RoundingMode::Rtp, av, bv) {
                                        phighs.push(v);
                                    }
                                }
                            }
                            if let (Some((plo, _)), Some((_, phi))) =
                                (bounds(f, &plows), bounds(f, &phighs))
                                && !is(f, FpTest::Infinite, &plo)
                                && !is(f, FpTest::Infinite, &phi)
                            {
                                let c_lo = at_least(
                                    f,
                                    &f.sub(RoundingMode::Rtn, &lo_pad, &phi)
                                        .unwrap_or(f.inf(true)),
                                );
                                let c_hi = at_most(
                                    f,
                                    &f.sub(RoundingMode::Rtp, &hi_pad, &plo)
                                        .unwrap_or(f.inf(false)),
                                );
                                targets[2].range = targets[2]
                                    .range
                                    .and_then(|r0| clamp_total(f, r0, (c_lo, c_hi)));
                            }
                        }
                        if let Some((clo, chi)) = targets[2].range
                            && !is(f, FpTest::Infinite, &clo)
                            && !is(f, FpTest::Infinite, &chi)
                        {
                            let p_lo = f
                                .sub(RoundingMode::Rtn, &lo_pad, &chi)
                                .unwrap_or(f.inf(true));
                            let p_hi = f
                                .sub(RoundingMode::Rtp, &hi_pad, &clo)
                                .unwrap_or(f.inf(false));
                            if !is(f, FpTest::Infinite, &p_lo) && !is(f, FpTest::Infinite, &p_hi) {
                                let refine_factor = |own: &mut Floats, other: Floats| {
                                    let Some((olo, ohi)) = other.range else {
                                        return;
                                    };
                                    let nonzero_finite = !is(f, FpTest::Infinite, &olo)
                                        && !is(f, FpTest::Infinite, &ohi)
                                        && (cmp(f, &olo, &f.zero(false)) == Ordering::Greater
                                            || cmp(f, &ohi, &f.zero(false)) == Ordering::Less);
                                    if !nonzero_finite {
                                        return;
                                    }
                                    let mut lows = Vec::with_capacity(4);
                                    let mut highs = Vec::with_capacity(4);
                                    for pv in [&p_lo, &p_hi] {
                                        for bv in [&olo, &ohi] {
                                            if let Ok(v) = f.div(RoundingMode::Rtn, pv, bv) {
                                                lows.push(v);
                                            }
                                            if let Ok(v) = f.div(RoundingMode::Rtp, pv, bv) {
                                                highs.push(v);
                                            }
                                        }
                                    }
                                    if let (Some((a_lo, _)), Some((_, a_hi))) =
                                        (bounds(f, &lows), bounds(f, &highs))
                                    {
                                        own.range = own.range.and_then(|r0| {
                                            clamp_total(
                                                f,
                                                r0,
                                                (at_least(f, &a_lo), at_most(f, &a_hi)),
                                            )
                                        });
                                    }
                                };
                                refine_factor(&mut targets[0], db);
                                refine_factor(&mut targets[1], da);
                            }
                        }
                    }
                }
                _ => {}
            }
            let mut out = [None, None, None];
            for (k, &arg) in args.iter().enumerate() {
                let orig = decode_arg(k)?;
                if targets[k] != orig {
                    fp_out[k] = Some((f, targets[k]));
                }
                out[k] = refine_arg(arg, f, targets[k])?;
            }
            Some((out, fp_out))
        }
        FpOp::RoundToIntegral(_) => {
            let dr = decode_res(f)?;
            let res_may_nan = dr.nan && r.contains(&f.nan());
            if !res_may_nan && dr.range.is_none() {
                return None;
            }
            let da = decode_arg(0)?;
            if dr.range.is_none() {
                let ta = Floats {
                    nan: da.nan,
                    range: None,
                };
                if ta != da {
                    fp_out[0] = Some((f, ta));
                }
                let fa = refine_arg(args[0], f, ta)?;
                return Some(([fa, None, None], fp_out));
            }
            if !res_may_nan {
                let (mut rlo, mut rhi) = dr.range?;
                // If the spacing below infinity is fractional, rounding a finite operand
                // to an integer can produce infinity. Start the inverse interval at the
                // adjacent finite endpoint before allowing for the rounding error.
                if (1u32 << (f.eb() - 1)) < f.sb() {
                    if rlo == f.inf(false) {
                        rlo = prev_down(f, &rlo);
                    }
                    if rhi == f.inf(true) {
                        rhi = next_up(f, &rhi);
                    }
                }
                let one_f = f.from_uint(RoundingMode::Rne, &BitVec::one(Width::W8));
                let a_lo = if rlo == f.inf(true) {
                    f.inf(true)
                } else {
                    at_least(
                        f,
                        &f.sub(RoundingMode::Rtn, &rlo, &one_f)
                            .unwrap_or(f.inf(true)),
                    )
                };
                let a_hi = if rhi == f.inf(false) {
                    f.inf(false)
                } else {
                    at_most(
                        f,
                        &f.add(RoundingMode::Rtp, &rhi, &one_f)
                            .unwrap_or(f.inf(false)),
                    )
                };
                let range = da.range.and_then(|ra| clamp_total(f, ra, (a_lo, a_hi)));
                let ta = Floats { nan: false, range };
                if ta != da {
                    fp_out[0] = Some((f, ta));
                }
                let fa = refine_arg(args[0], f, ta)?;
                return Some(([fa, None, None], fp_out));
            }
            Some(([None, None, None], fp_out))
        }
        FpOp::Sqrt(_) => {
            let dr = decode_res(f)?;
            let res_may_nan = dr.nan && r.contains(&f.nan());
            if !res_may_nan && dr.range.is_none() {
                return None;
            }
            let da = decode_arg(0)?;
            let one = BitVec::one(f.width());
            if dr.range.is_none() {
                // Result must be NaN: operand is NaN or strictly negative (`< −0.0`).
                let neg_hi = add(&f.zero(true), &one);
                let range = da
                    .range
                    .and_then(|ra| clamp_total(f, ra, (f.inf(true), neg_hi)));
                let ta = Floats { nan: da.nan, range };
                if ta != da {
                    fp_out[0] = Some((f, ta));
                }
                let fa = refine_arg(args[0], f, ta)?;
                return Some(([fa, None, None], fp_out));
            }
            if !res_may_nan {
                let (rlo, rhi) = dr.range?;
                if cmp(f, &rhi, &f.zero(false)) == Ordering::Less {
                    return None;
                }
                let a_lo = if cmp(f, &rlo, &f.zero(false)) == Ordering::Greater {
                    let p = prev_down(f, &rlo);
                    let sq = f.mul(RoundingMode::Rtn, &p, &p).unwrap_or(one);
                    max_total(f, one, sq)
                } else if !rlo.msb() {
                    f.zero(false)
                } else {
                    f.zero(true)
                };
                let a_hi = if rhi == f.zero(true) {
                    f.zero(true)
                } else if rhi == f.zero(false) {
                    f.zero(false)
                } else if rhi == f.inf(false) {
                    f.inf(false)
                } else {
                    let u = next_up(f, &rhi);
                    f.mul(RoundingMode::Rtp, &u, &u)
                        .unwrap_or_else(|_| f.inf(false))
                };
                let range = clamp_total(f, da.range?, (a_lo, a_hi))?;
                let ta = Floats {
                    nan: false,
                    range: Some(range),
                };
                if ta != da {
                    fp_out[0] = Some((f, ta));
                }
                let fa = refine_arg(args[0], f, ta)?;
                return Some(([fa, None, None], fp_out));
            }
            Some(([None, None, None], fp_out))
        }
        FpOp::Convert { to, .. } => {
            let dr = decode_res(to)?;
            let res_may_nan = dr.nan && r.contains(&to.nan());
            if !res_may_nan && dr.range.is_none() {
                return None;
            }
            let da = decode_arg(0)?;
            if dr.range.is_none() {
                let ta = Floats {
                    nan: da.nan,
                    range: None,
                };
                if ta != da {
                    fp_out[0] = Some((f, ta));
                }
                let fa = refine_arg(args[0], f, ta)?;
                return Some(([fa, None, None], fp_out));
            }
            let (rlo, rhi) = dr.range?;
            let nan = da.nan && res_may_nan;
            let mut range = da.range;
            if f.eb() <= to.eb() && f.sb() <= to.sb() {
                // Lossless widening: every non-NaN value of `f` embeds into `to` without rounding,
                // so rounding `[rlo, rhi]` inward (`Rtp` on `rlo`, `Rtn` on `rhi`) is exact.
                let lo_f = to.convert(f, RoundingMode::Rtp, &rlo).ok()?;
                let hi_f = to.convert(f, RoundingMode::Rtn, &rhi).ok()?;
                range = range.and_then(|ra| clamp_total(f, ra, (lo_f, hi_f)));
            } else {
                // Narrowing or cross-format conversion: pad outward by 1 ULP in `to`.
                let lo_pad = prev_down(to, &rlo);
                let hi_pad = next_up(to, &rhi);
                let lo_f = at_least(f, &to.convert(f, RoundingMode::Rtn, &lo_pad).ok()?);
                let hi_f = at_most(f, &to.convert(f, RoundingMode::Rtp, &hi_pad).ok()?);
                range = range.and_then(|ra| clamp_total(f, ra, (lo_f, hi_f)));
            }
            if !nan && range.is_none() {
                return None;
            }
            let ta = Floats { nan, range };
            if ta != da {
                fp_out[0] = Some((f, ta));
                let fa = refine_arg(args[0], f, ta)?;
                return Some(([fa, None, None], fp_out));
            }
            Some(([None, None, None], fp_out))
        }
        FpOp::Min | FpOp::Max => {
            let dr = decode_res(f)?;
            let res_may_nan = dr.nan && r.contains(&f.nan());
            if !res_may_nan && dr.range.is_none() {
                return None;
            }
            if res_may_nan {
                return Some(([None, None, None], fp_out));
            }
            let (rlo, rhi) = dr.range?;
            let (da, db) = (decode_arg(0)?, decode_arg(1)?);
            if da.range.is_none() && db.range.is_none() {
                return None;
            }
            let tighten = |own: Floats, other: Floats| -> Floats {
                let nan = own.nan
                    && other
                        .range
                        .and_then(|ro| clamp_total(f, ro, (rlo, rhi)))
                        .is_some();
                let range = own.range.and_then(|ro| {
                    if d.op == FpOp::Min {
                        let hi = if other
                            .range
                            .is_none_or(|(olo, _)| total_cmp(f, &olo, &rhi) == Ordering::Greater)
                        {
                            rhi
                        } else {
                            f.inf(false)
                        };
                        clamp_total(f, ro, (rlo, hi))
                    } else {
                        let lo = if other
                            .range
                            .is_none_or(|(_, ohi)| total_cmp(f, &ohi, &rlo) == Ordering::Less)
                        {
                            rlo
                        } else {
                            f.inf(true)
                        };
                        clamp_total(f, ro, (lo, rhi))
                    }
                });
                Floats { nan, range }
            };
            let ta = tighten(da, db);
            let tb = tighten(db, da);
            if ta != da {
                fp_out[0] = Some((f, ta));
            }
            if tb != db {
                fp_out[1] = Some((f, tb));
            }
            let fa = refine_arg(args[0], f, ta)?;
            let fb = refine_arg(args[1], f, tb)?;
            Some(([fa, fb, None], fp_out))
        }
        FpOp::FromSInt(rm) | FpOp::FromUInt(rm) => {
            let (rlo, rhi) = decode_res(f)?.range?;
            let signed = matches!(d.op, FpOp::FromSInt(_));
            let w = args[0].width();
            let (min_v, max_v) = if signed {
                (BitVec::smin(w), BitVec::smax(w))
            } else {
                (BitVec::zero(w), BitVec::ones(w))
            };
            let conv = |v: &BitVec| {
                if signed {
                    f.from_sint(rm, v)
                } else {
                    f.from_uint(rm, v)
                }
            };
            if cmp(f, &conv(&max_v), &rlo) == Ordering::Less
                || cmp(f, &conv(&min_v), &rhi) == Ordering::Greater
            {
                return None;
            }
            let lo_pad = prev_down(f, &rlo);
            let hi_pad = next_up(f, &rhi);
            let learned = if signed {
                let ilo = f.to_sint(RoundingMode::Rtn, &lo_pad, w).ok()?;
                let ihi = f.to_sint(RoundingMode::Rtp, &hi_pad, w).ok()?;
                Facts::reduce(
                    KnownBits::unknown(w),
                    URange::full(w),
                    SRange::new(ilo, ihi)?,
                )?
            } else {
                let ilo = f.to_uint(RoundingMode::Rtn, &lo_pad, w).ok()?;
                let ihi = f.to_uint(RoundingMode::Rtp, &hi_pad, w).ok()?;
                Facts::reduce(
                    KnownBits::unknown(w),
                    URange::new(ilo, ihi)?,
                    SRange::full(w),
                )?
            };
            let refined = args[0].meet(&learned)?;
            Some((
                [(refined != *args[0]).then_some(refined), None, None],
                fp_out,
            ))
        }
        FpOp::ToSInt(rm, w) | FpOp::ToUInt(rm, w) => {
            let signed = matches!(d.op, FpOp::ToSInt(..));
            let mut da = decode_arg(0)?;
            let orig = da;
            let one_w = BitVec::one(w);
            if !r.contains(&BitVec::zero(w)) {
                da.nan = false;
            }
            // `0.5` is exact in every valid `FpFormat` (`eb >= 2, sb >= 2`).
            let one_f = f.from_uint(RoundingMode::Rne, &BitVec::one(Width::W8));
            let two_f = f.from_uint(RoundingMode::Rne, &BitVec::wrapping_from_u64(Width::W8, 2));
            let half_f = f.div(RoundingMode::Rne, &one_f, &two_f).unwrap_or(one_f);
            let (a_lo, a_hi) = if signed {
                let (ilo, ihi) = (r.srange.lo(), r.srange.hi());
                let lo = if ilo != BitVec::smin(w) {
                    let bound = match rm {
                        RoundingMode::Rtn => f.from_sint(RoundingMode::Rtn, &ilo),
                        RoundingMode::Rtz if !ilo.msb() && !ilo.is_zero() => {
                            f.from_sint(RoundingMode::Rtn, &ilo)
                        }
                        RoundingMode::Rne | RoundingMode::Rna => {
                            let base = f.from_sint(RoundingMode::Rtn, &ilo);
                            f.sub(RoundingMode::Rtn, &base, &half_f).unwrap_or(base)
                        }
                        _ => f.from_sint(RoundingMode::Rtn, &sub(&ilo, &one_w)),
                    };
                    at_least(f, &bound)
                } else {
                    f.inf(true)
                };
                let hi = if ihi != BitVec::smax(w) {
                    let bound = match rm {
                        RoundingMode::Rtp => f.from_sint(RoundingMode::Rtp, &ihi),
                        RoundingMode::Rtz if ihi.msb() => f.from_sint(RoundingMode::Rtp, &ihi),
                        RoundingMode::Rne | RoundingMode::Rna => {
                            let base = f.from_sint(RoundingMode::Rtp, &ihi);
                            f.add(RoundingMode::Rtp, &base, &half_f).unwrap_or(base)
                        }
                        _ => f.from_sint(RoundingMode::Rtp, &add(&ihi, &one_w)),
                    };
                    at_most(f, &bound)
                } else {
                    f.inf(false)
                };
                (lo, hi)
            } else {
                let (ilo, ihi) = (r.urange.lo(), r.urange.hi());
                let lo = if !ilo.is_zero() {
                    let bound = match rm {
                        RoundingMode::Rtn | RoundingMode::Rtz => {
                            f.from_uint(RoundingMode::Rtn, &ilo)
                        }
                        RoundingMode::Rne | RoundingMode::Rna => {
                            let base = f.from_uint(RoundingMode::Rtn, &ilo);
                            f.sub(RoundingMode::Rtn, &base, &half_f).unwrap_or(base)
                        }
                        RoundingMode::Rtp => f.from_uint(RoundingMode::Rtn, &sub(&ilo, &one_w)),
                    };
                    max_total(f, BitVec::one(f.width()), at_least(f, &bound))
                } else {
                    f.inf(true)
                };
                let hi = if !ihi.is_ones() {
                    let bound = match rm {
                        RoundingMode::Rtp => f.from_uint(RoundingMode::Rtp, &ihi),
                        RoundingMode::Rne | RoundingMode::Rna => {
                            let base = f.from_uint(RoundingMode::Rtp, &ihi);
                            f.add(RoundingMode::Rtp, &base, &half_f).unwrap_or(base)
                        }
                        RoundingMode::Rtn | RoundingMode::Rtz => {
                            f.from_uint(RoundingMode::Rtp, &add(&ihi, &one_w))
                        }
                    };
                    at_most(f, &bound)
                } else {
                    f.inf(false)
                };
                (lo, hi)
            };
            da.range = da.range.and_then(|ra| clamp_total(f, ra, (a_lo, a_hi)));
            if da != orig {
                fp_out[0] = Some((f, da));
                let fa = refine_arg(args[0], f, da)?;
                return Some(([fa, None, None], fp_out));
            }
            Some(([None, None, None], fp_out))
        }
    }
}
