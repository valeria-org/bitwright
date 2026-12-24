//! The compares pass: boolean combinations (`& | ^ ~` on 1-bit values) of comparisons.
//!
//! *Same operand pair.* Two values `x`, `y` stand in exactly one of five relations: equal, or
//! one of {less, greater} unsigned × {less, greater} signed. Every predicate over `(x, y)` (in
//! either operand order) is a set of those relations, and `& | ^ ~` are set operations, so any
//! combination is a set; it is emitted when that set is one predicate, true or false. At
//! W = 1 only three relations can occur (`0 <u 1` but `0 >s -1`), which is accounted for.
//!
//! *One operand against constants.* A comparison of `x` with a constant is a set of values of
//! `x`: a union of unsigned intervals (signed comparisons split at the sign boundary).
//! Combinations are exact interval-set operations, emitted when the set is empty, everything, a
//! single comparison, or one wrapped interval `[lo, hi]` as the range check `x - lo <=u hi - lo`.
//! A comparison of `t + k`, `k - t`, `-t`, `~t`, `t ^ smin`, `t & (2^j - 1)`, `t | smin` or an
//! extension of `t` is one of `t` as well (the values of `t` such a map sends into an interval
//! set are an interval set), so comparisons of two such terms combine on the nearest term both
//! are functions of: a range check `x - 4 <=u 5` with `x == 12`, or the floating-point
//! classification tests, which compare `x & ~sign` or `x ^ sign`, on `x`.
//!
//! *Floats.* A floating-point comparison with a constant is a set of encodings of its other
//! operand (in the order `key` puts encodings in, the values below a constant are an interval),
//! so it combines with the rest; a set that is one comparison of that format with a constant,
//! or its negation, can be emitted as that. Two floats `x`, `y` stand in one of six relations:
//! equal, less, greater, or unordered because `x`, `y` or both are NaN. Every comparison of
//! the two and the NaN test of either is a set of those.
//!
//! All of it is exact at every width; the result replaces the node only when smaller.

use crate::hash::IdMap;
use core::cmp::Ordering;

use super::{Fin, PassKind, Runner, Step, Stop, finish};
use crate::engine::budget::Counter;
use crate::expr::{Context, OpCode};
use crate::fp::node::{Desc, Kind};
use crate::fp::{FpFormat, FpOp};
use crate::ops::{BinOp, CmpOp, UnOp};
use crate::{BitVec, Width};

mod byte_tests;
mod carry_chains;
mod columns;
mod counts;
pub(super) mod div_rem;
mod modular;
mod valuation;
mod word;
mod zero_slices;
#[cfg(feature = "prove")]
pub(crate) use word::WordQuadratic;
pub(in crate::engine) use word::{paired_rotations, rotations_first};

pub(super) const PREDICATES: u128 = {
    use crate::engine::dispatch::bit;
    bit(OpCode::Eq)
        | bit(OpCode::Ne)
        | bit(OpCode::Slt)
        | bit(OpCode::Sle)
        | bit(OpCode::Ult)
        | bit(OpCode::Ule)
};

/// Only mark paths containing a predicate or a count observation. At
/// width one a parity observation can already be a bare XOR.
/// Build lazily and once for the current batch, independent of the active
/// root. Two visited sets distinguish ordinary and retained occurrences.
fn word_is_retained(r: &mut Runner<'_, '_>, cx: &Context, id: u32) -> Result<bool, Stop> {
    use crate::engine::dispatch::bit;
    const OBSERVATIONS: u128 =
        PREDICATES | bit(OpCode::Ctz) | bit(OpCode::Popcnt) | bit(OpCode::Xor);
    if let Some(held) = &r.life.live.opaque_words {
        return Ok(held.contains(id));
    }
    let mut held = super::Marks::default();
    let mut seen = super::Marks::default();
    let mut stack = Vec::new();
    r.meter
        .charge(Counter::PassWork, r.life.live_roots.len() as u64)?;
    for &root in &r.life.live_roots {
        if cx.meta[root as usize].ops & OpCode::EXT_OPS_MASK != 0 {
            stack.push((root, false));
        }
    }
    while let Some((i, opaque)) = stack.pop() {
        let ops = cx.meta[i as usize].ops;
        let fresh = if opaque {
            ops & OBSERVATIONS != 0 && held.insert(i)
        } else {
            ops & OpCode::EXT_OPS_MASK != 0 && seen.insert(i)
        };
        if !fresh {
            continue;
        }
        r.meter.charge(Counter::PassWork, 1)?;
        let locked = opaque || cx.is_opaque_call(i);
        stack.extend(cx.node(i).children().map(|child| (child, locked)));
    }
    let retained = held.contains(id);
    r.life.live.opaque_words = Some(held);
    Ok(retained)
}

/// A comparison replaced by new operations may pay in isolation and
/// lose when another output holds a subterm. Recheck that cost on reuse.
/// An opaque call keeps the comparison itself, even in a single root.
#[allow(clippy::too_many_arguments)]
fn finish_word(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    id: u32,
    e: u32,
    before: u32,
    atoms: &[u32],
    mut fin: Fin,
    tie: bool,
) -> Result<Step, Stop> {
    if !super::alone(r) {
        if cx.registry().is_some() && word_is_retained(r, cx, id)? {
            super::discard(r, cx, before);
            r.stats
                .passes
                .entry(PassKind::Compares.name())
                .or_default()
                .rejected_cost += 1;
            return Ok(Step::Normal(Fin::PROVISIONAL));
        }
        if cx.registry().is_some() || !cx.is_const(e) {
            fin = fin.and(Fin::PROVISIONAL);
        }
    }
    r.scratch.word_cost = true;
    let result = super::finish_with(r, cx, PassKind::Compares, id, e, before, atoms, fin, tie);
    r.scratch.word_cost = false;
    result
}

/// The most intervals an interval set keeps before its node is treated as opaque.
const MAX_INTERVALS: usize = 8;

/// The longest chain of terms `peel` follows.
const MAX_PEEL: usize = 10;

// ----- relation sets ------------------------------------------------------------------------------

/// Relations of the first operand to the second: bit 0 equal, bit 1 (<u, <s), bit 2 (<u, >s),
/// bit 3 (>u, <s), bit 4 (>u, >s).
const ALL: u8 = 0b11111;

fn pred_set(op: CmpOp) -> u8 {
    match op {
        CmpOp::Eq => 0b00001,
        CmpOp::Ne => 0b11110,
        CmpOp::Ult => 0b00110,
        CmpOp::Ule => 0b00111,
        CmpOp::Slt => 0b01010,
        CmpOp::Sle => 0b01011,
    }
}

/// The same set with the operands exchanged.
fn swap_set(s: u8) -> u8 {
    let bit = |k: u8| (s >> k) & 1;
    bit(0) | (bit(4) << 1) | (bit(3) << 2) | (bit(2) << 3) | (bit(1) << 4)
}

/// The relations that can occur at width `w`.
fn realizable(w: u16) -> u8 {
    if w == 1 { 0b01101 } else { ALL }
}

/// Relations of float `x` to float `y`: bit 0 equal, bit 1 less, bit 2 greater, bit 3 `x` NaN
/// and `y` not, bit 4 `y` NaN and `x` not, bit 5 both NaN. All six occur in every format.
const FLOAT_ALL: u8 = 0b111111;

/// `x` is a NaN.
const X_NAN: u8 = 0b101000;

/// `y` is a NaN.
const Y_NAN: u8 = 0b110000;

fn float_pred_set(k: Kind) -> u8 {
    match k {
        Kind::Eq => 0b001,
        Kind::Lt => 0b010,
        _ => 0b011,
    }
}

/// The same set with the floats exchanged.
fn float_swap(s: u8) -> u8 {
    let bit = |k: u8| (s >> k) & 1;
    bit(0) | (bit(2) << 1) | (bit(1) << 2) | (bit(4) << 3) | (bit(3) << 4) | (bit(5) << 5)
}

// ----- interval sets ------------------------------------------------------------------------------

/// Sorted, disjoint, non-adjacent unsigned intervals.
type Set = Vec<(BitVec, BitVec)>;

fn one(w: Width) -> BitVec {
    BitVec::one(w)
}

fn inc(v: &BitVec) -> BitVec {
    BitVec::bin_unchecked(BinOp::Add, v, &one(v.width()))
}

fn dec(v: &BitVec) -> BitVec {
    BitVec::bin_unchecked(BinOp::Sub, v, &one(v.width()))
}

fn add(a: &BitVec, b: &BitVec) -> BitVec {
    BitVec::bin_unchecked(BinOp::Add, a, b)
}

fn sub(a: &BitVec, b: &BitVec) -> BitVec {
    BitVec::bin_unchecked(BinOp::Sub, a, b)
}

fn ult(a: &BitVec, b: &BitVec) -> bool {
    BitVec::cmp_unchecked(CmpOp::Ult, a, b)
}

fn ule(a: &BitVec, b: &BitVec) -> bool {
    BitVec::cmp_unchecked(CmpOp::Ule, a, b)
}

fn full(w: Width) -> Set {
    vec![(BitVec::zero(w), BitVec::ones(w))]
}

fn complement(s: &Set, w: Width) -> Set {
    let mut out = Vec::new();
    let mut next = Some(BitVec::zero(w));
    for (lo, hi) in s {
        if let Some(n) = next
            && ult(&n, lo)
        {
            out.push((n, dec(lo)));
        }
        next = if hi.is_ones() { None } else { Some(inc(hi)) };
    }
    if let Some(n) = next {
        out.push((n, BitVec::ones(w)));
    }
    out
}

fn intersect(a: &Set, b: &Set) -> Set {
    let mut out = Vec::new();
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        let lo = if ult(&a[i].0, &b[j].0) {
            b[j].0
        } else {
            a[i].0
        };
        let hi = if ult(&a[i].1, &b[j].1) {
            a[i].1
        } else {
            b[j].1
        };
        if ule(&lo, &hi) {
            out.push((lo, hi));
        }
        if ult(&a[i].1, &b[j].1) {
            i += 1;
        } else {
            j += 1;
        }
    }
    out
}

fn union(a: &Set, b: &Set, w: Width) -> Set {
    complement(&intersect(&complement(a, w), &complement(b, w)), w)
}

fn sym_diff(a: &Set, b: &Set, w: Width) -> Set {
    union(
        &intersect(a, &complement(b, w)),
        &intersect(&complement(a, w), b),
        w,
    )
}

/// The cyclic interval from `a` up to `b`: one interval, or two touching both ends.
fn push_cyclic(out: &mut Set, a: BitVec, b: BitVec) {
    if ule(&a, &b) {
        out.push((a, b));
    } else {
        let w = a.width();
        out.push((BitVec::zero(w), b));
        out.push((a, BitVec::ones(w)));
    }
}

/// Disjoint intervals in any order as a set: sorted, adjacent ones merged.
fn normalize(mut v: Set) -> Set {
    v.sort_by(|p, q| {
        if ult(&p.0, &q.0) {
            Ordering::Less
        } else if p.0 == q.0 {
            Ordering::Equal
        } else {
            Ordering::Greater
        }
    });
    let mut out: Set = Vec::with_capacity(v.len());
    for (lo, hi) in v {
        if let Some(last) = out.last_mut()
            && (last.1.is_ones() || ule(&lo, &inc(&last.1)))
        {
            if ult(&last.1, &hi) {
                last.1 = hi;
            }
            continue;
        }
        out.push((lo, hi));
    }
    out
}

/// The values `x` for which `x op c` holds.
fn interval_of(op: CmpOp, c: &BitVec, x_first: bool) -> Set {
    let w = c.width();
    let zero = BitVec::zero(w);
    let max = BitVec::ones(w);
    let smin = BitVec::smin(w);
    let smax = BitVec::smax(w);
    // A signed interval [a, b] (a <=s b) as unsigned intervals.
    let signed = |a: BitVec, b: BitVec| -> Set {
        if a.msb() == b.msb() {
            vec![(a, b)]
        } else {
            vec![(zero, b), (a, max)]
        }
    };
    match (op, x_first) {
        (CmpOp::Eq, _) => vec![(*c, *c)],
        (CmpOp::Ne, _) => complement(&vec![(*c, *c)], w),
        // x <u c / x <=u c
        (CmpOp::Ult, true) if c.is_zero() => Vec::new(),
        (CmpOp::Ult, true) => vec![(zero, dec(c))],
        (CmpOp::Ule, true) => vec![(zero, *c)],
        // c <u x / c <=u x
        (CmpOp::Ult, false) if c.is_ones() => Vec::new(),
        (CmpOp::Ult, false) => vec![(inc(c), max)],
        (CmpOp::Ule, false) => vec![(*c, max)],
        // x <s c / x <=s c
        (CmpOp::Slt, true) if *c == smin => Vec::new(),
        (CmpOp::Slt, true) => signed(smin, dec(c)),
        (CmpOp::Sle, true) => signed(smin, *c),
        // c <s x / c <=s x
        (CmpOp::Slt, false) if *c == smax => Vec::new(),
        (CmpOp::Slt, false) => signed(inc(c), smax),
        (CmpOp::Sle, false) => signed(*c, smax),
    }
}

// ----- terms that are functions of another -------------------------------------------------------

/// A function of one operand `t` under which the values of `t` sent into an interval set form
/// an interval set.
#[derive(Clone, Copy, Debug)]
enum Map {
    /// `t + k`.
    Shift(BitVec),
    /// `k - t`.
    Reflect(BitVec),
    /// `t & (2^j - 1)`, `0 < j < W`.
    Low(u16),
    /// `t | smin`.
    SetTop,
    /// Zero extension of `t`.
    Zext,
    /// Sign extension of `t`.
    Sext,
    /// The low bits of `t`, as a narrower value.
    Trunc,
    /// The high bits of `t`, `extract<lo, W - lo>(t)` (`0 < lo < W`).
    High(u16),
    /// A middle slice of `t`, `extract<lo, len>(t)` (`lo > 0`, `lo + len < W`).
    Slice(u16, u16),
    /// `t >>u s` (`0 < s < W`).
    LShr(u16),
    /// `t >>s s` (`0 < s < W`).
    AShr(u16),
}

/// The operand node `e` is a function of, and the function, if it is one of `Map`'s.
fn peel(cx: &Context, e: u32) -> Option<(u32, Map)> {
    let n = cx.node(e);
    let w = cx.width_of(e);
    match n.op {
        OpCode::Neg => return Some((n.a, Map::Reflect(BitVec::zero(w)))),
        OpCode::Not => return Some((n.a, Map::Reflect(BitVec::ones(w)))),
        OpCode::Zext => return Some((n.a, Map::Zext)),
        OpCode::Sext => return Some((n.a, Map::Sext)),
        OpCode::Extract if n.b == 0 => return Some((n.a, Map::Trunc)),
        OpCode::Extract if n.b > 0 && u32::from(n.width) + n.b == u32::from(cx.wid(n.a)) => {
            return Some((n.a, Map::High(n.b as u16)));
        }
        OpCode::Extract if n.b > 0 && u32::from(n.width) + n.b < u32::from(cx.wid(n.a)) => {
            return Some((n.a, Map::Slice(n.b as u16, n.width)));
        }
        OpCode::LShr | OpCode::AShr => {
            let s = cx.const_val(n.b)?.to_u64()?;
            if s > 0 && s < u64::from(w.bits()) {
                let sh = s as u16;
                return Some((
                    n.a,
                    if n.op == OpCode::LShr {
                        Map::LShr(sh)
                    } else {
                        Map::AShr(sh)
                    },
                ));
            }
            return None;
        }
        OpCode::Add | OpCode::Sub | OpCode::Xor | OpCode::And | OpCode::Or => {}
        _ => return None,
    }
    let (t, k, k_first) = match (cx.const_val(n.a), cx.const_val(n.b)) {
        (None, Some(k)) => (n.a, k, false),
        (Some(k), None) => (n.b, k, true),
        _ => return None,
    };
    let smin = BitVec::smin(w);
    let map = match n.op {
        OpCode::Add => Map::Shift(k),
        OpCode::Sub if k_first => Map::Reflect(k),
        OpCode::Sub => Map::Shift(BitVec::un_unchecked(UnOp::Neg, &k)),
        OpCode::Xor if k == smin => Map::Shift(k),
        OpCode::Xor if k.is_ones() => Map::Reflect(k),
        OpCode::And
            if !k.is_zero()
                && !k.is_ones()
                && BitVec::bin_unchecked(BinOp::And, &k, &inc(&k)).is_zero() =>
        {
            let j = BitVec::un_unchecked(UnOp::Popcnt, &k).to_u64()?;
            Map::Low(u16::try_from(j).ok()?)
        }
        OpCode::Or if k == smin => Map::SetTop,
        _ => return None,
    };
    Some((t, map))
}

/// The values of `t` (width `tw`) that `m` sends into `s` (a set at width `w`), unless that
/// takes more than `MAX_INTERVALS` intervals.
fn preimage(m: Map, s: &Set, w: Width, tw: Width) -> Option<Set> {
    let mut out = Set::new();
    match m {
        Map::Shift(k) => {
            for (lo, hi) in s {
                push_cyclic(&mut out, sub(lo, &k), sub(hi, &k));
            }
        }
        Map::Reflect(k) => {
            for (lo, hi) in s {
                push_cyclic(&mut out, sub(&k, hi), sub(&k, lo));
            }
        }
        Map::Low(j) => {
            let step = BitVec::bin_unchecked(
                BinOp::Shl,
                &one(w),
                &BitVec::wrapping_from_u64(w, u64::from(j)),
            );
            let mask = dec(&step);
            let low = intersect(s, &vec![(BitVec::zero(w), mask)]);
            if low.is_empty() {
                return Some(out);
            }
            if low == [(BitVec::zero(w), mask)] {
                return Some(full(w));
            }
            // One copy of `low` for every value of the bits the mask clears.
            let copies = 1u64
                .checked_shl(u32::from(w.bits() - j))
                .filter(|&c| c.saturating_mul(low.len() as u64) <= MAX_INTERVALS as u64)?;
            let mut base = BitVec::zero(w);
            for _ in 0..copies {
                for (lo, hi) in &low {
                    out.push((add(lo, &base), add(hi, &base)));
                }
                base = add(&base, &step);
            }
        }
        Map::SetTop => {
            let smin = BitVec::smin(w);
            for (lo, hi) in intersect(s, &vec![(smin, BitVec::ones(w))]) {
                out.push((sub(&lo, &smin), sub(&hi, &smin)));
                out.push((lo, hi));
            }
        }
        Map::Zext | Map::Sext => {
            // The values an extension takes: every value of `t` below the sign boundary, and
            // for a sign extension the ones above it, as the top of the wide range.
            let pos = if matches!(m, Map::Zext) {
                BitVec::ones(tw)
            } else {
                BitVec::smax(tw)
            };
            let mut parts = vec![(BitVec::zero(w), pos.zext(w).ok()?)];
            if matches!(m, Map::Sext) {
                parts.push((BitVec::smin(tw).sext(w).ok()?, BitVec::ones(w)));
            }
            for (lo, hi) in intersect(s, &parts) {
                out.push((lo.trunc(tw).ok()?, hi.trunc(tw).ok()?));
            }
        }
        Map::Trunc => {
            if s.is_empty() {
                return Some(out);
            }
            if *s == full(w) {
                return Some(full(tw));
            }
            // One copy of `s` for every value of the bits the truncation drops.
            let copies = 1u64
                .checked_shl(u32::from(tw.bits() - w.bits()))
                .filter(|&c| c.saturating_mul(s.len() as u64) <= MAX_INTERVALS as u64)?;
            let step = BitVec::bin_unchecked(
                BinOp::Shl,
                &one(tw),
                &BitVec::wrapping_from_u64(tw, u64::from(w.bits())),
            );
            let mut base = BitVec::zero(tw);
            for _ in 0..copies {
                for (lo, hi) in s {
                    out.push((
                        add(&lo.zext(tw).ok()?, &base),
                        add(&hi.zext(tw).ok()?, &base),
                    ));
                }
                base = add(&base, &step);
            }
        }
        Map::High(lo_sh) => {
            let sh_bv = BitVec::wrapping_from_u64(tw, u64::from(lo_sh));
            let fill = dec(&BitVec::bin_unchecked(BinOp::Shl, &one(tw), &sh_bv));
            for (lo, hi) in s {
                let t_lo = BitVec::bin_unchecked(BinOp::Shl, &lo.zext(tw).ok()?, &sh_bv);
                let t_hi = BitVec::bin_unchecked(
                    BinOp::Or,
                    &BitVec::bin_unchecked(BinOp::Shl, &hi.zext(tw).ok()?, &sh_bv),
                    &fill,
                );
                out.push((t_lo, t_hi));
            }
        }
        Map::Slice(lo_sh, len) => {
            if s.is_empty() {
                return Some(out);
            }
            if *s == full(w) {
                return Some(full(tw));
            }
            let hi_bits = tw.bits() - (lo_sh + len);
            let copies = 1u64
                .checked_shl(u32::from(hi_bits))
                .filter(|&c| c.saturating_mul(s.len() as u64) <= MAX_INTERVALS as u64)?;
            let lo_bv = BitVec::wrapping_from_u64(tw, u64::from(lo_sh));
            let fill = dec(&BitVec::bin_unchecked(BinOp::Shl, &one(tw), &lo_bv));
            let step = BitVec::bin_unchecked(
                BinOp::Shl,
                &one(tw),
                &BitVec::wrapping_from_u64(tw, u64::from(lo_sh + len)),
            );
            let mut base = BitVec::zero(tw);
            for _ in 0..copies {
                for (lo, hi) in s {
                    let t_lo = add(
                        &BitVec::bin_unchecked(BinOp::Shl, &lo.zext(tw).ok()?, &lo_bv),
                        &base,
                    );
                    let t_hi = add(
                        &BitVec::bin_unchecked(
                            BinOp::Or,
                            &BitVec::bin_unchecked(BinOp::Shl, &hi.zext(tw).ok()?, &lo_bv),
                            &fill,
                        ),
                        &base,
                    );
                    out.push((t_lo, t_hi));
                }
                base = add(&base, &step);
            }
        }
        Map::LShr(sh) => {
            let sh_bv = BitVec::wrapping_from_u64(w, u64::from(sh));
            let max_img = BitVec::bin_unchecked(BinOp::LShr, &BitVec::ones(w), &sh_bv);
            let fill = dec(&BitVec::bin_unchecked(BinOp::Shl, &one(w), &sh_bv));
            for (lo, hi) in intersect(s, &vec![(BitVec::zero(w), max_img)]) {
                let t_lo = BitVec::bin_unchecked(BinOp::Shl, &lo, &sh_bv);
                let t_hi = BitVec::bin_unchecked(
                    BinOp::Or,
                    &BitVec::bin_unchecked(BinOp::Shl, &hi, &sh_bv),
                    &fill,
                );
                out.push((t_lo, t_hi));
            }
        }
        Map::AShr(sh) => {
            let sh_bv = BitVec::wrapping_from_u64(w, u64::from(sh));
            let pos_max = BitVec::bin_unchecked(BinOp::LShr, &BitVec::smax(w), &sh_bv);
            let neg_min = BitVec::bin_unchecked(BinOp::AShr, &BitVec::smin(w), &sh_bv);
            let fill = dec(&BitVec::bin_unchecked(BinOp::Shl, &one(w), &sh_bv));
            let img = vec![(BitVec::zero(w), pos_max), (neg_min, BitVec::ones(w))];
            for (lo, hi) in intersect(s, &img) {
                let t_lo = BitVec::bin_unchecked(BinOp::Shl, &lo, &sh_bv);
                let t_hi = BitVec::bin_unchecked(
                    BinOp::Or,
                    &BitVec::bin_unchecked(BinOp::Shl, &hi, &sh_bv),
                    &fill,
                );
                out.push((t_lo, t_hi));
            }
        }
    }
    let out = normalize(out);
    (out.len() <= MAX_INTERVALS).then_some(out)
}

/// Fact-bounded preimage for `Map::Low(j)` or `Map::Trunc` when `t`'s unsigned range restricts
/// the dropped high bits `t >> j` to at most [`MAX_INTERVALS`] quotient values `q ∈ [q_lo, q_hi]`.
fn preimage_bounded(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    m: Map,
    s: &Set,
    w: Width,
    t_node: u32,
) -> Result<Option<(Set, Fin)>, Stop> {
    let tw = cx.width_of(t_node);
    if let Some(exact) = preimage(m, s, w, tw) {
        return Ok(Some((exact, Fin::FINAL)));
    }
    let j = match m {
        Map::Low(j) => j,
        Map::Trunc => w.bits(),
        _ => return Ok(None),
    };
    if j == 0 || j >= tw.bits() {
        return Ok(None);
    }
    let (facts, fin) = super::facts(r, cx, t_node)?;
    let Some(facts) = facts else {
        return Ok(None);
    };
    let u_lo = facts.urange().lo();
    let u_hi = facts.urange().hi();
    let sh = BitVec::wrapping_from_u64(tw, u64::from(j));
    let q_lo = BitVec::bin_unchecked(BinOp::LShr, &u_lo, &sh);
    let q_hi = BitVec::bin_unchecked(BinOp::LShr, &u_hi, &sh);
    let q_diff = sub(&q_hi, &q_lo);
    let Some(diff_u64) = q_diff.to_u64() else {
        return Ok(None);
    };
    let Some(copies) = diff_u64.checked_add(1) else {
        return Ok(None);
    };
    if copies > MAX_INTERVALS as u64 {
        return Ok(None);
    }
    let step = BitVec::bin_unchecked(BinOp::Shl, &one(tw), &sh);
    let low_mask = dec(&step);
    let low: Set = match m {
        Map::Low(_) => intersect(s, &vec![(BitVec::zero(tw), low_mask)]),
        Map::Trunc => s
            .iter()
            .filter_map(|(lo, hi)| Some((lo.zext(tw).ok()?, hi.zext(tw).ok()?)))
            .collect(),
        _ => unreachable!(),
    };
    if low.is_empty() {
        return Ok(Some((Vec::new(), Fin::FINAL)));
    }
    let mut base = BitVec::bin_unchecked(BinOp::Shl, &q_lo, &sh);
    let mut out = Set::new();
    for _ in 0..copies {
        for (lo, hi) in &low {
            out.push((add(lo, &base), add(hi, &base)));
        }
        base = add(&base, &step);
    }
    // Intersect with `[u_lo, u_hi]`: valid everywhere `fin` holds, eliminating impossible copies
    // (e.g. `((zext(n) + 0x7ffffffd7) & 0x7ffffffff) <u 0x7ffffffd7` -> `n >=u 0x29`).
    let out = intersect(&normalize(out), &vec![(u_lo, u_hi)]);
    if out.len() <= MAX_INTERVALS {
        Ok(Some((out, fin)))
    } else {
        Ok(None)
    }
}

/// Pulls `s` from `nodes[0]` to `nodes[k]`, using fact-bounded preimages for `Low`/`Trunc`
/// whenever unconditional preimage exceeds `MAX_INTERVALS`, accumulating `Fin`.
fn pull_with_facts(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    nodes: &[u32],
    maps: &[Map],
    k: usize,
    s: &Set,
) -> Result<Option<(Set, Fin)>, Stop> {
    let mut cur = s.clone();
    let mut fin = Fin::FINAL;
    for i in 0..k {
        let Some((next, f)) =
            preimage_bounded(r, cx, maps[i], &cur, cx.width_of(nodes[i]), nodes[i + 1])?
        else {
            return Ok(None);
        };
        cur = next;
        fin = fin.and(f);
    }
    Ok(Some((cur, fin)))
}

/// `e` and the terms `peel` reaches from it, each `maps[i]` of the next.
fn chain(cx: &Context, e: u32) -> (Vec<u32>, Vec<Map>) {
    let (mut nodes, mut maps) = (vec![e], Vec::new());
    let mut cur = e;
    while maps.len() < MAX_PEEL
        && let Some((t, m)) = peel(cx, cur)
    {
        nodes.push(t);
        maps.push(m);
        cur = t;
    }
    (nodes, maps)
}

/// `s`, a set of values of `nodes[0]`, as a set of values of `nodes[k]`.
fn pull(cx: &Context, nodes: &[u32], maps: &[Map], k: usize, s: &Set) -> Option<Set> {
    let mut s = s.clone();
    for i in 0..k {
        s = preimage(
            maps[i],
            &s,
            cx.width_of(nodes[i]),
            cx.width_of(nodes[i + 1]),
        )?;
    }
    Some(s)
}

/// A set of values of `x` and one of `y` as sets of values of the nearest term both are
/// functions of.
fn common(cx: &Context, x: u32, s: &Set, y: u32, t: &Set) -> Option<(u32, Set, Set)> {
    if x == y {
        return Some((x, s.clone(), t.clone()));
    }
    let (xs, xm) = chain(cx, x);
    let (ys, ym) = chain(cx, y);
    let (i, j) = xs
        .iter()
        .enumerate()
        .find_map(|(i, n)| ys.iter().position(|m| m == n).map(|j| (i, j)))?;
    Some((xs[i], pull(cx, &xs, &xm, i, s)?, pull(cx, &ys, &ym, j, t)?))
}

/// Exact intersection (`And`) or union (`Or`) of `Values(x, s)` and `Values(y, t)` when one side
/// pulls cleanly to a shared ancestor `base` and the other reaches `base` via a `Trunc`/`Low(j)`
/// whose full preimage exceeds `MAX_INTERVALS`, but `s_base` only visits `<= MAX_INTERVALS`
/// high-bit quotient buckets `q = v >> j`.
fn common_restricted(
    cx: &Context,
    op: OpCode,
    x: u32,
    s: &Set,
    y: u32,
    t: &Set,
) -> Option<(u32, Set)> {
    if !matches!(op, OpCode::And | OpCode::Or) || x == y {
        return None;
    }
    let (xs, xm) = chain(cx, x);
    let (ys, ym) = chain(cx, y);
    let (i, j) = xs
        .iter()
        .enumerate()
        .find_map(|(i, n)| ys.iter().position(|m| m == n).map(|j| (i, j)))?;
    let base = xs[i];
    let bw = cx.width_of(base);
    let is_or = op == OpCode::Or;
    let s_eff = if is_or {
        complement(s, cx.width_of(x))
    } else {
        s.clone()
    };
    let t_eff = if is_or {
        complement(t, cx.width_of(y))
    } else {
        t.clone()
    };
    let try_side = |full_nodes: &[u32],
                    full_maps: &[Map],
                    full_k: usize,
                    full_set: &Set,
                    cut_nodes: &[u32],
                    cut_maps: &[Map],
                    cut_k: usize,
                    cut_set: &Set|
     -> Option<Set> {
        if cut_k == 0 {
            return None;
        }
        let s_base = pull(cx, full_nodes, full_maps, full_k, full_set)?;
        if s_base.is_empty() {
            return Some(Vec::new());
        }
        let m_last = cut_maps[cut_k - 1];
        let j_bits = match m_last {
            Map::Trunc => cx.wid(cut_nodes[cut_k - 1]),
            Map::Low(b) => b,
            Map::Slice(lo_sh, len) => lo_sh.saturating_add(len),
            _ => return None,
        };
        if j_bits == 0 || j_bits >= bw.bits() {
            return None;
        }
        let t_mid = pull(cx, cut_nodes, cut_maps, cut_k - 1, cut_set)?;
        let sh = BitVec::wrapping_from_u64(bw, u64::from(j_bits));
        let step = BitVec::bin_unchecked(BinOp::Shl, &one(bw), &sh);
        let low_mask = dec(&step);
        let low_set: Set = match m_last {
            Map::Trunc => t_mid
                .iter()
                .filter_map(|(lo, hi)| Some((lo.zext(bw).ok()?, hi.zext(bw).ok()?)))
                .collect(),
            Map::Low(_) => intersect(&t_mid, &vec![(BitVec::zero(bw), low_mask)]),
            Map::Slice(lo_sh, _) => {
                let lo_bv = BitVec::wrapping_from_u64(bw, u64::from(lo_sh));
                let fill = dec(&BitVec::bin_unchecked(BinOp::Shl, &one(bw), &lo_bv));
                t_mid
                    .iter()
                    .filter_map(|(lo, hi)| {
                        let a = BitVec::bin_unchecked(BinOp::Shl, &lo.zext(bw).ok()?, &lo_bv);
                        let b = BitVec::bin_unchecked(
                            BinOp::Or,
                            &BitVec::bin_unchecked(BinOp::Shl, &hi.zext(bw).ok()?, &lo_bv),
                            &fill,
                        );
                        Some((a, b))
                    })
                    .collect()
            }
            _ => unreachable!(),
        };
        if low_set.is_empty() {
            return Some(Vec::new());
        }
        // Count total distinct quotient buckets visited by `s_base` (up to 16, keeping the
        // resulting interval set bounded by `MAX_INTERVALS`).
        const MAX_BUCKETS: u64 = 16;
        let mut total_buckets = 0u64;
        let mut ranges: Vec<(BitVec, BitVec, BitVec, BitVec)> = Vec::with_capacity(s_base.len());
        for (a, b) in &s_base {
            let q_lo = BitVec::bin_unchecked(BinOp::LShr, a, &sh);
            let q_hi = BitVec::bin_unchecked(BinOp::LShr, b, &sh);
            let cnt = sub(&q_hi, &q_lo).to_u64()?.checked_add(1)?;
            total_buckets = total_buckets.checked_add(cnt)?;
            if total_buckets > MAX_BUCKETS {
                return None;
            }
            ranges.push((*a, *b, q_lo, q_hi));
        }
        let mut out = Set::new();
        for (a, b, q_lo, q_hi) in ranges {
            let mut q = q_lo;
            loop {
                let base_q = BitVec::bin_unchecked(BinOp::Shl, &q, &sh);
                for (lo, hi) in &low_set {
                    let c_lo = add(lo, &base_q);
                    let c_hi = add(hi, &base_q);
                    let lo_m = if ult(&c_lo, &a) { a } else { c_lo };
                    let hi_m = if ult(&b, &c_hi) { b } else { c_hi };
                    if ule(&lo_m, &hi_m) {
                        out.push((lo_m, hi_m));
                    }
                }
                if q == q_hi {
                    break;
                }
                q = inc(&q);
            }
        }
        let out = normalize(out);
        let final_set = if is_or { complement(&out, bw) } else { out };
        (final_set.len() <= MAX_INTERVALS).then_some(final_set)
    };
    if let Some(res) = try_side(&xs, &xm, i, &s_eff, &ys, &ym, j, &t_eff)
        .or_else(|| try_side(&ys, &ym, j, &t_eff, &xs, &xm, i, &s_eff))
    {
        return Some((base, res));
    }
    None
}

// ----- floating-point encodings -------------------------------------------------------------------

/// The keys of the encodings in `s`. Keys put encodings in the order of the values they stand
/// for: a positive encoding `e` is at `e + smin`, a negative one at `~e`. So `−∞ … −0, +0 … +∞`
/// is one interval of keys, with `−0` and `+0` adjacent, the negative NaNs below it and the
/// positive ones above.
fn key_set(s: &Set, w: Width) -> Set {
    let (smin, smax) = (BitVec::smin(w), BitVec::smax(w));
    let mut out = Set::new();
    for (lo, hi) in intersect(s, &vec![(BitVec::zero(w), smax)]) {
        out.push((add(&lo, &smin), add(&hi, &smin)));
    }
    for (lo, hi) in intersect(s, &vec![(smin, BitVec::ones(w))]) {
        out.push((
            BitVec::un_unchecked(UnOp::Not, &hi),
            BitVec::un_unchecked(UnOp::Not, &lo),
        ));
    }
    normalize(out)
}

/// The encodings at the keys in `k`.
fn unkey_set(k: &Set, w: Width) -> Set {
    let (smin, smax) = (BitVec::smin(w), BitVec::smax(w));
    let mut out = Set::new();
    for (lo, hi) in intersect(k, &vec![(smin, BitVec::ones(w))]) {
        out.push((sub(&lo, &smin), sub(&hi, &smin)));
    }
    for (lo, hi) in intersect(k, &vec![(BitVec::zero(w), smax)]) {
        out.push((
            BitVec::un_unchecked(UnOp::Not, &hi),
            BitVec::un_unchecked(UnOp::Not, &lo),
        ));
    }
    normalize(out)
}

fn key(e: &BitVec) -> BitVec {
    if e.msb() {
        BitVec::un_unchecked(UnOp::Not, e)
    } else {
        add(e, &BitVec::smin(e.width()))
    }
}

fn unkey(k: &BitVec) -> BitVec {
    if k.msb() {
        sub(k, &BitVec::smin(k.width()))
    } else {
        BitVec::un_unchecked(UnOp::Not, k)
    }
}

/// The keys of −∞ and +∞ in `f`, the ends of the non-NaN values.
fn key_ends(f: FpFormat) -> (BitVec, BitVec) {
    (key(&f.inf(true)), key(&f.inf(false)))
}

/// The keys of −0 and +0.
fn key_zeros(w: Width) -> (BitVec, BitVec) {
    (BitVec::smax(w), BitVec::smin(w))
}

/// The encodings of `f` that are not NaNs.
fn non_nan(f: FpFormat) -> Set {
    let (lo, hi) = key_ends(f);
    unkey_set(&vec![(lo, hi)], f.width())
}

/// The encodings `x` of `f` for which `x op c` holds (`c op x` unless `x_first`), `op` one of
/// `Eq`, `Lt`, `Le`.
fn float_interval(f: FpFormat, op: Kind, c: &BitVec, x_first: bool) -> Set {
    let w = f.width();
    let (kninf, kpinf) = key_ends(f);
    let kc = key(c);
    if ult(&kc, &kninf) || ult(&kpinf, &kc) {
        // A NaN compares false.
        return Vec::new();
    }
    // The keys of the values equal to c: both zeros for a zero.
    let (klo, khi) = if BitVec::bin_unchecked(BinOp::And, c, &BitVec::smax(w)).is_zero() {
        key_zeros(w)
    } else {
        (kc, kc)
    };
    let (a, b) = match (op, x_first) {
        (Kind::Eq, _) => (klo, khi),
        (Kind::Lt, true) if klo == kninf => return Vec::new(),
        (Kind::Lt, true) => (kninf, dec(&klo)),
        (Kind::Lt, false) if khi == kpinf => return Vec::new(),
        (Kind::Lt, false) => (inc(&khi), kpinf),
        (_, true) => (kninf, khi),
        (_, false) => (klo, kpinf),
    };
    unkey_set(&vec![(a, b)], w)
}

/// The number of trailing zero bits of the magnitude of the float `e` (a zero has them all):
/// the roundest constant is the one to print.
fn roundness(e: &BitVec) -> u64 {
    let m = BitVec::bin_unchecked(BinOp::And, e, &BitVec::smax(e.width()));
    BitVec::un_unchecked(UnOp::Ctz, &m).to_u64().unwrap_or(0)
}

/// A comparison of floats of `f` that holds exactly for the encodings `x` in `s`: `x op c`, or
/// `c op x` if the flag is false, or `x == x` (no constant) for every non-NaN.
fn float_form(f: FpFormat, s: &Set) -> Option<(Kind, Option<BitVec>, bool)> {
    let w = f.width();
    let keys = key_set(s, w);
    let [(a, b)] = keys.as_slice() else {
        return None;
    };
    let (kninf, kpinf) = key_ends(f);
    let (kmz, kpz) = key_zeros(w);
    if ult(a, &kninf) || ult(&kpinf, b) {
        return None;
    }
    // A zero constant is written +0.
    let value = |k: &BitVec| {
        let e = unkey(k);
        if e == BitVec::smin(w) {
            BitVec::zero(w)
        } else {
            e
        }
    };
    // Of `x <= u` and `x < v` (or `u <= x`, `v < x`), the one with the rounder constant.
    let pick = |u: BitVec, v: BitVec, x_first: bool| {
        Some(if roundness(&v) > roundness(&u) {
            (Kind::Lt, Some(v), x_first)
        } else {
            (Kind::Le, Some(u), x_first)
        })
    };
    match (*a == kninf, *b == kpinf) {
        (true, true) => Some((Kind::Eq, None, true)),
        // Holding at one zero and not the other is no comparison.
        (true, false) if *b == kmz => None,
        (true, false) => pick(value(b), value(&inc(b)), true),
        (false, true) if *a == kpz => None,
        (false, true) => pick(value(a), value(&dec(a)), false),
        (false, false) if *a == kmz && *b == kpz => Some((Kind::Eq, Some(BitVec::zero(w)), true)),
        (false, false) => None,
    }
}

// ----- per-node descriptions ------------------------------------------------------------------------

/// What a 1-bit node says, if it is in a fragment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Info {
    /// A constant truth value.
    Const(bool),
    /// A set of relations of `x` to `y` (`x < y` by index).
    Pair(u32, u32, u8),
    /// A set of relations of the floats `x` and `y` of a format (`x < y` by index).
    Floats(u32, u32, FpFormat, u8),
    /// A set of values of `x`, and a float format of `x`'s width some of the comparisons were
    /// in (the set may be one comparison in it).
    Values(u32, Set, Option<FpFormat>),
    /// Neither (or over a cap).
    Opaque,
}

fn boolean_op(op: OpCode) -> bool {
    matches!(op, OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Not)
}

fn float_cmp(op: OpCode) -> bool {
    matches!(op, OpCode::FEq | OpCode::FLt | OpCode::FLe)
}

fn leaf(cx: &Context, i: u32) -> Info {
    let n = cx.node(i);
    if let Some(v) = cx.const_val(i) {
        return if n.width == 1 {
            Info::Const(!v.is_zero())
        } else {
            Info::Opaque
        };
    }
    if float_cmp(n.op) {
        return float_leaf(cx, i);
    }
    if n.width == 1 && n.op == OpCode::Extract {
        let aw = cx.width_of(n.a);
        if n.b + 1 == u32::from(aw.bits()) {
            return Info::Values(n.a, vec![(BitVec::smin(aw), BitVec::ones(aw))], None);
        }
        return Info::Values(
            i,
            vec![(BitVec::one(Width::W1), BitVec::one(Width::W1))],
            None,
        );
    }
    let Some(op) = n.op.as_cmp() else {
        return Info::Opaque;
    };
    // `a - (b + k) == -k` is `a == b` (the VM's `x <u y`, written `~((y - x == 0) | (y <u
    // x))`, once a constant both sides added is folded into the equality alone).
    let equal = |t: u32, c: &BitVec| {
        matches!(op, CmpOp::Eq | CmpOp::Ne)
            .then(|| difference(cx, t))
            .flatten()
            .filter(|(_, _, k)| k == c)
            .map(|(a, b, _)| Info::Pair(a.min(b), a.max(b), pred_set(op)))
    };
    match (cx.const_val(n.a), cx.const_val(n.b)) {
        (Some(_), Some(_)) => Info::Opaque,
        (None, Some(c)) => {
            equal(n.a, &c).unwrap_or_else(|| Info::Values(n.a, interval_of(op, &c, true), None))
        }
        (Some(c), None) => {
            equal(n.b, &c).unwrap_or_else(|| Info::Values(n.b, interval_of(op, &c, false), None))
        }
        (None, None) if n.a == n.b => Info::Opaque,
        (None, None) if n.a < n.b => Info::Pair(n.a, n.b, pred_set(op)),
        (None, None) => Info::Pair(n.b, n.a, swap_set(pred_set(op))),
    }
}

/// `(a, b, k)` when `t` is `a - b + k` at any width `1..=512`: a difference of two values, a
/// constant added to it or to either of them (`a - (b + k)`; the constructors keep constants
/// on the right of a sum).
fn difference(cx: &Context, t: u32) -> Option<(u32, u32, BitVec)> {
    let w = cx.width_of(t);
    let bare = |mut x: u32| {
        let mut k = BitVec::zero(w);
        loop {
            let node = cx.node(x);
            let added = (node.op == OpCode::Add)
                .then(|| cx.const_val(node.b))
                .flatten();
            match added {
                Some(c) => {
                    k = BitVec::bin_unchecked(BinOp::Add, &k, &c);
                    x = node.a;
                }
                None => return (x, k),
            }
        }
    };
    let (d, k) = bare(t);
    let node = cx.node(d);
    if node.op != OpCode::Sub {
        return None;
    }
    let ((a, ka), (b, kb)) = (bare(node.a), bare(node.b));
    let k = BitVec::bin_unchecked(BinOp::Sub, &BitVec::bin_unchecked(BinOp::Add, &k, &ka), &kb);
    (a != b && !cx.is_const(a) && !cx.is_const(b)).then_some((a, b, k))
}

fn float_leaf(cx: &Context, i: u32) -> Info {
    let n = cx.node(i);
    let Some(Desc { op, format: f }) = cx.fp_desc(i) else {
        return Info::Opaque;
    };
    let kind = match op {
        FpOp::Eq => Kind::Eq,
        FpOp::Lt => Kind::Lt,
        FpOp::Le => Kind::Le,
        _ => return Info::Opaque,
    };
    match (cx.const_val(n.a), cx.const_val(n.b)) {
        (Some(_), Some(_)) => Info::Opaque,
        (None, Some(c)) => Info::Values(n.a, float_interval(f, kind, &c, true), Some(f)),
        (Some(c), None) => Info::Values(n.b, float_interval(f, kind, &c, false), Some(f)),
        // `x < x` never holds, `x == x` and `x <= x` unless x is a NaN.
        (None, None) if n.a == n.b => {
            let s = if kind == Kind::Lt {
                Vec::new()
            } else {
                non_nan(f)
            };
            Info::Values(n.a, s, Some(f))
        }
        (None, None) if n.a < n.b => Info::Floats(n.a, n.b, f, float_pred_set(kind)),
        (None, None) => Info::Floats(n.b, n.a, f, float_swap(float_pred_set(kind))),
    }
}

/// A set of values of `z` as a set of relations of floats `x`, `y` of `f`, if `z` is one of
/// them (or a function of one) and the set is a NaN test.
fn nan_relations(cx: &Context, x: u32, y: u32, f: FpFormat, z: u32, s: &Set) -> Option<u8> {
    let (zs, zm) = chain(cx, z);
    let (k, nan) = [(x, X_NAN), (y, Y_NAN)]
        .into_iter()
        .find_map(|(v, nan)| zs.iter().position(|&n| n == v).map(|k| (k, nan)))?;
    let s = pull(cx, &zs, &zm, k, s)?;
    let w = f.width();
    let numbers = non_nan(f);
    if s.is_empty() {
        Some(0)
    } else if s == full(w) {
        Some(FLOAT_ALL)
    } else if s == numbers {
        Some(!nan & FLOAT_ALL)
    } else if s == complement(&numbers, w) {
        Some(nan)
    } else {
        None
    }
}

/// The format whose NaN encodings at width `w` are exactly `s`, if there is one.
fn nan_format(s: &Set, w: Width) -> Option<FpFormat> {
    let [(a, _), _] = s.as_slice() else {
        return None;
    };
    // The positive NaNs start just above +∞, whose encoding is all exponent bits.
    let inf = dec(a);
    let eb = u32::try_from(BitVec::un_unchecked(UnOp::Popcnt, &inf).to_u64()?).ok()?;
    let f = FpFormat::new(eb, u32::from(w.bits()).checked_sub(eb)?).ok()?;
    (f.inf(false) == inf && complement(&non_nan(f), w) == *s).then_some(f)
}

/// The float the set `s` of values of `z` tests for being a NaN (`true`) or not (`false`), and
/// its format: `z` itself, or the nearest term `z` is a function of for which the set is one.
fn nan_test(cx: &Context, z: u32, s: &Set) -> Option<(u32, FpFormat, bool)> {
    let (zs, zm) = chain(cx, z);
    for k in 0..zs.len() {
        let t = pull(cx, &zs, &zm, k, s)?;
        let w = cx.width_of(zs[k]);
        if let Some(f) = nan_format(&t, w) {
            return Some((zs[k], f, true));
        }
        if let Some(f) = nan_format(&complement(&t, w), w) {
            return Some((zs[k], f, false));
        }
    }
    None
}

/// NaN tests of two different floats of one format as sets of relations of the two: the floats
/// (by index) and the format, then each test's set.
fn nan_pair(
    cx: &Context,
    x: u32,
    s: &Set,
    y: u32,
    t: &Set,
) -> Option<(u32, u32, FpFormat, u8, u8)> {
    let (a, f, p) = nan_test(cx, x, s)?;
    let (b, g, q) = nan_test(cx, y, t)?;
    if a == b || f != g {
        return None;
    }
    let (lo, hi) = (a.min(b), a.max(b));
    let rel = |v: u32, nan: bool| {
        let bits = if v == lo { X_NAN } else { Y_NAN };
        if nan { bits } else { !bits & FLOAT_ALL }
    };
    Some((lo, hi, f, rel(a, p), rel(b, q)))
}

/// The float format hint of a combination on `base`: one of the operands', if its width is
/// still the base's.
fn hint(cx: &Context, base: u32, a: Option<FpFormat>, b: Option<FpFormat>) -> Option<FpFormat> {
    let w = cx.width_of(base);
    a.into_iter().chain(b).find(|f| f.width() == w)
}

/// Flatten a `<= 64`-bit node into `(sorted_terms, bias)` mod `2^w` (`<= 16` terms).
fn affine_terms_64(cx: &Context, root: u32, w: u16) -> Option<(Vec<(u32, u64)>, u64)> {
    if w == 0 || w > 64 {
        return None;
    }
    let mask = u64::MAX >> (64 - w);
    let mut bias = 0u64;
    let mut parts: Vec<(u32, u64)> = Vec::new();
    let mut stack: Vec<(u32, u64, u8)> = vec![(root, 1, 12)];
    let mut steps = 0usize;
    while let Some((i, k, depth)) = stack.pop() {
        steps += 1;
        if steps > 48 || parts.len() > 20 {
            return None;
        }
        if let Some(c) = cx.const_val(i).and_then(|v| v.to_u64()) {
            bias = bias.wrapping_add(k.wrapping_mul(c));
            continue;
        }
        let n = cx.node(i);
        if depth == 0 {
            parts.push((i, k));
            continue;
        }
        match n.op {
            OpCode::Add => {
                stack.push((n.a, k, depth - 1));
                stack.push((n.b, k, depth - 1));
            }
            OpCode::Sub => {
                stack.push((n.a, k, depth - 1));
                stack.push((n.b, k.wrapping_neg(), depth - 1));
            }
            OpCode::Neg => {
                stack.push((n.a, k.wrapping_neg(), depth - 1));
            }
            OpCode::Not => {
                bias = bias.wrapping_sub(k);
                stack.push((n.a, k.wrapping_neg(), depth - 1));
            }
            OpCode::Mul if cx.const_val(n.b).and_then(|v| v.to_u64()).is_some() => {
                let c = cx.const_val(n.b)?.to_u64()?;
                stack.push((n.a, k.wrapping_mul(c), depth - 1));
            }
            OpCode::Mul if cx.const_val(n.a).and_then(|v| v.to_u64()).is_some() => {
                let c = cx.const_val(n.a)?.to_u64()?;
                stack.push((n.b, k.wrapping_mul(c), depth - 1));
            }
            OpCode::Shl
                if cx
                    .const_val(n.b)
                    .and_then(|v| v.to_u64())
                    .is_some_and(|s| s < u64::from(w)) =>
            {
                let s = cx.const_val(n.b)?.to_u64()?;
                stack.push((n.a, k << s, depth - 1));
            }
            _ => parts.push((i, k)),
        }
    }
    parts.sort_unstable_by_key(|&(id, _)| id);
    parts.dedup_by(|next, prev| {
        if next.0 != prev.0 {
            return false;
        }
        prev.1 = prev.1.wrapping_add(next.1);
        true
    });
    parts.retain(|(_, c)| *c & mask != 0);
    for (_, c) in &mut parts {
        *c &= mask;
    }
    Some((parts, bias & mask))
}

/// Whether `z == k` (or `z != k`) has the exact same zero locus as `x == y` (`z - k == ±(x - y) mod 2^w`).
fn singleton_eq_rel_for_pair(cx: &Context, x: u32, y: u32, z: u32, s: &Set) -> Option<u8> {
    let w = cx.wid(x);
    if w == 0 || w > 64 || cx.wid(z) != w {
        return None;
    }
    let wt = cx.width_of(z);
    let (k_bv, rel) = if s.len() == 1 && s[0].0 == s[0].1 {
        (s[0].0, pred_set(CmpOp::Eq))
    } else {
        let comp = complement(s, wt);
        if comp.len() == 1 && comp[0].0 == comp[0].1 {
            (comp[0].0, pred_set(CmpOp::Ne))
        } else {
            return None;
        }
    };
    let k = k_bv.to_u64()?;
    let mask = u64::MAX >> (64 - w);
    let (px, bx) = affine_terms_64(cx, x, w)?;
    let (py, by) = affine_terms_64(cx, y, w)?;
    let (pz, bz) = affine_terms_64(cx, z, w)?;
    let mut dxy = px;
    for (id, c) in py {
        dxy.push((id, c.wrapping_neg()));
    }
    dxy.sort_unstable_by_key(|&(id, _)| id);
    dxy.dedup_by(|next, prev| {
        if next.0 != prev.0 {
            return false;
        }
        prev.1 = prev.1.wrapping_add(next.1);
        true
    });
    dxy.retain(|(_, c)| *c & mask != 0);
    for (_, c) in &mut dxy {
        *c &= mask;
    }
    if dxy.is_empty() || dxy.len() != pz.len() {
        return None;
    }
    let bxy = bx.wrapping_sub(by) & mask;
    let bzk = bz.wrapping_sub(k) & mask;
    let same_pos = bzk == bxy && pz == dxy;
    let same_neg = bzk.wrapping_add(bxy) & mask == 0
        && pz
            .iter()
            .zip(&dxy)
            .all(|(&(a, ca), &(b, cb))| a == b && ca.wrapping_add(cb) & mask == 0);
    (same_pos || same_neg).then_some(rel)
}

/// Combines operand descriptions under a boolean operator (`None` operand for `Not`).
fn combine(cx: &Context, op: OpCode, a: &Info, b: Option<&Info>) -> Info {
    // A constant becomes the neutral description of the other side's fragment.
    let lift = |c: bool, other: &Info| -> Info {
        match other {
            Info::Pair(x, y, _) => Info::Pair(*x, *y, if c { ALL } else { 0 }),
            Info::Floats(x, y, f, _) => Info::Floats(*x, *y, *f, if c { FLOAT_ALL } else { 0 }),
            Info::Values(x, _, h) => {
                let w = cx.width_of(*x);
                Info::Values(*x, if c { full(w) } else { Vec::new() }, *h)
            }
            _ => Info::Const(c),
        }
    };
    let (a, b) = match (a, b) {
        (Info::Const(c), Some(o)) => (lift(*c, o), Some(o.clone())),
        (o, Some(Info::Const(c))) => (o.clone(), Some(lift(*c, o))),
        (o, b) => (o.clone(), b.cloned()),
    };
    // A NaN test joins the relations of the floats it tests.
    let (a, b) = match (a, b) {
        (Info::Floats(x, y, f, s), Some(Info::Values(z, t, _))) => {
            match nan_relations(cx, x, y, f, z, &t) {
                Some(t) => (Info::Floats(x, y, f, s), Some(Info::Floats(x, y, f, t))),
                None => return Info::Opaque,
            }
        }
        (Info::Values(z, t, _), Some(Info::Floats(x, y, f, s))) => {
            match nan_relations(cx, x, y, f, z, &t) {
                Some(t) => (Info::Floats(x, y, f, t), Some(Info::Floats(x, y, f, s))),
                None => return Info::Opaque,
            }
        }
        (a, b) => (a, b),
    };
    let bool_op = |x: bool, y: bool| match op {
        OpCode::And => x & y,
        OpCode::Or => x | y,
        _ => x ^ y,
    };
    let bits_op = |s: u8, t: u8| match op {
        OpCode::And => s & t,
        OpCode::Or => s | t,
        _ => s ^ t,
    };
    match (op, &a, &b) {
        (OpCode::Not, Info::Const(c), None) => Info::Const(!c),
        (OpCode::Not, Info::Pair(x, y, s), None) => Info::Pair(*x, *y, !s & ALL),
        (OpCode::Not, Info::Floats(x, y, f, s), None) => Info::Floats(*x, *y, *f, !s & FLOAT_ALL),
        (OpCode::Not, Info::Values(x, s, h), None) => {
            Info::Values(*x, complement(s, cx.width_of(*x)), *h)
        }
        (_, Info::Const(p), Some(Info::Const(q))) => Info::Const(bool_op(*p, *q)),
        (_, Info::Pair(x, y, s), Some(Info::Pair(x2, y2, t))) if x == x2 && y == y2 => {
            Info::Pair(*x, *y, bits_op(*s, *t))
        }
        (_, Info::Pair(x, y, s), Some(Info::Values(z, t, _))) => {
            match singleton_eq_rel_for_pair(cx, *x, *y, *z, t) {
                Some(rel) => Info::Pair(*x, *y, bits_op(*s, rel)),
                None => Info::Opaque,
            }
        }
        (_, Info::Values(z, t, _), Some(Info::Pair(x, y, s))) => {
            match singleton_eq_rel_for_pair(cx, *x, *y, *z, t) {
                Some(rel) => Info::Pair(*x, *y, bits_op(rel, *s)),
                None => Info::Opaque,
            }
        }
        (_, Info::Floats(x, y, f, s), Some(Info::Floats(x2, y2, f2, t)))
            if x == x2 && y == y2 && f == f2 =>
        {
            Info::Floats(*x, *y, *f, bits_op(*s, *t))
        }
        (_, Info::Values(x, s, h), Some(Info::Values(x2, t, h2))) => {
            let Some((base, s, t)) = common(cx, *x, s, *x2, t) else {
                if let Some((base, r)) = common_restricted(cx, op, *x, s, *x2, t) {
                    return Info::Values(base, r, hint(cx, base, *h, *h2));
                }
                // Unrelated terms: NaN tests of two floats are relations of the two.
                return match nan_pair(cx, *x, s, *x2, t) {
                    Some((x, y, f, s, t)) => Info::Floats(x, y, f, bits_op(s, t)),
                    None => Info::Opaque,
                };
            };
            let w = cx.width_of(base);
            let r = match op {
                OpCode::And => intersect(&s, &t),
                OpCode::Or => union(&s, &t, w),
                _ => sym_diff(&s, &t, w),
            };
            if r.len() > MAX_INTERVALS {
                Info::Opaque
            } else {
                Info::Values(base, r, hint(cx, base, *h, *h2))
            }
        }
        _ => Info::Opaque,
    }
}

pub(in crate::engine) fn info_of(
    r: &mut Runner<'_, '_>,
    cx: &Context,
    root: u32,
) -> Result<Info, Stop> {
    let mut stack: Vec<(u32, bool)> = vec![(root, false)];
    while let Some((i, expanded)) = stack.pop() {
        if r.compares.contains_key(&i) {
            continue;
        }
        let node = cx.node(i);
        if node.width != 1 || !(boolean_op(node.op) || node.op == OpCode::Select) {
            r.compares.insert(i, leaf(cx, i));
            continue;
        }
        if !expanded {
            stack.push((i, true));
            for c in node.children() {
                if !r.compares.contains_key(&c) {
                    stack.push((c, false));
                }
            }
            continue;
        }
        r.meter.charge(Counter::PassWork, 1)?;
        r.meter.check()?;
        let info = if node.op == OpCode::Not {
            let a = r.compares[&node.a].clone();
            combine(cx, OpCode::Not, &a, None)
        } else if node.op == OpCode::Select {
            let c = r.compares[&node.a].clone();
            let t = r.compares[&node.b].clone();
            let f = r.compares[&node.c].clone();
            let not_c = combine(cx, OpCode::Not, &c, None);
            let hi = combine(cx, OpCode::And, &c, Some(&t));
            let lo = combine(cx, OpCode::And, &not_c, Some(&f));
            combine(cx, OpCode::Or, &hi, Some(&lo))
        } else {
            let a = r.compares[&node.a].clone();
            let b = r.compares[&node.b].clone();
            combine(cx, node.op, &a, Some(&b))
        };
        r.compares.insert(i, info);
    }
    Ok(r.compares[&root].clone())
}

// ----- emission -------------------------------------------------------------------------------------

fn bool_const(r: &mut Runner<'_, '_>, cx: &mut Context, v: bool) -> Result<u32, Stop> {
    r.build(cx, |cx| cx.mk_const(&BitVec::from_bool(v)))
}

/// A comparison `x op c` or `c op x`.
fn cmp_const(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    op: CmpOp,
    x: u32,
    c: &BitVec,
    x_first: bool,
) -> Result<u32, Stop> {
    let c = *c;
    r.build(cx, |cx| {
        let k = cx.mk_const(&c)?;
        if x_first {
            cx.c_cmp(op, x, k)
        } else {
            cx.c_cmp(op, k, x)
        }
    })
}

/// The float comparison `x op y` in `f`, negated if `not`.
fn float_cmp_node(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    f: FpFormat,
    op: Kind,
    x: u32,
    y: u32,
    not: bool,
) -> Result<u32, Stop> {
    let op = match op {
        Kind::Eq => FpOp::Eq,
        Kind::Lt => FpOp::Lt,
        _ => FpOp::Le,
    };
    r.build(cx, |cx| {
        let c = cx.c_fp(Desc { op, format: f }, &[x, y])?;
        if not { cx.c_un(UnOp::Not, c) } else { Ok(c) }
    })
}

fn emit_pair(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    x: u32,
    y: u32,
    s: u8,
) -> Result<Option<u32>, Stop> {
    let real = realizable(cx.wid(x));
    let s = s & real;
    if s == 0 {
        return bool_const(r, cx, false).map(Some);
    }
    if s == real {
        return bool_const(r, cx, true).map(Some);
    }
    for op in [
        CmpOp::Eq,
        CmpOp::Ne,
        CmpOp::Ult,
        CmpOp::Ule,
        CmpOp::Slt,
        CmpOp::Sle,
    ] {
        if pred_set(op) & real == s {
            return r.build(cx, |cx| cx.c_cmp(op, x, y)).map(Some);
        }
        if swap_set(pred_set(op)) & real == s {
            return r.build(cx, |cx| cx.c_cmp(op, y, x)).map(Some);
        }
    }
    Ok(None)
}

/// A set of relations of floats: false, true, one comparison, or one negated, optionally
/// narrowing to realizable states when facts prove an operand cannot be NaN.
fn emit_floats(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    x: u32,
    y: u32,
    f: FpFormat,
    s: u8,
) -> Result<(Option<u32>, Fin), Stop> {
    if s == 0 {
        return Ok((Some(bool_const(r, cx, false)?), Fin::FINAL));
    }
    if s == FLOAT_ALL {
        return Ok((Some(bool_const(r, cx, true)?), Fin::FINAL));
    }
    // Try an unnegated single comparison first (1 node, zero fact work).
    for op in [Kind::Eq, Kind::Lt, Kind::Le] {
        let p = float_pred_set(op);
        if p == s {
            return Ok((Some(float_cmp_node(r, cx, f, op, x, y, false)?), Fin::FINAL));
        }
        if float_swap(p) == s {
            return Ok((Some(float_cmp_node(r, cx, f, op, y, x, false)?), Fin::FINAL));
        }
    }
    // Check whether facts rule out NaN on either operand, exposing constants or unnegated forms
    // (such as `!(x <f y) => y <=f x` or `(x <f y) | (x >=f y) => true`).
    let mut real = FLOAT_ALL;
    let mut fin = Fin::FINAL;
    let (fx, f_fin) = super::facts(r, cx, x)?;
    if let Some(fx) = fx {
        let ((nan_x, _, _), rel) = cx.fp_may_be_at(x, f, &fx, r.assumptions);
        if !nan_x {
            real &= !X_NAN;
            fin = fin.and(f_fin).and(Fin::relying(rel));
        }
    }
    let (fy, f_fin) = super::facts(r, cx, y)?;
    if let Some(fy) = fy {
        let ((nan_y, _, _), rel) = cx.fp_may_be_at(y, f, &fy, r.assumptions);
        if !nan_y {
            real &= !Y_NAN;
            fin = fin.and(f_fin).and(Fin::relying(rel));
        }
    }
    if real != FLOAT_ALL {
        let sr = s & real;
        if sr == 0 {
            return Ok((Some(bool_const(r, cx, false)?), fin));
        }
        if sr == real {
            return Ok((Some(bool_const(r, cx, true)?), fin));
        }
        for not in [false, true] {
            for op in [Kind::Eq, Kind::Lt, Kind::Le] {
                let p = float_pred_set(op);
                let p = if not { !p & FLOAT_ALL } else { p };
                if (p & real) == sr {
                    return Ok((Some(float_cmp_node(r, cx, f, op, x, y, not)?), fin));
                }
                if (float_swap(p) & real) == sr {
                    return Ok((Some(float_cmp_node(r, cx, f, op, y, x, not)?), fin));
                }
            }
        }
    }
    for op in [Kind::Eq, Kind::Lt, Kind::Le] {
        let p = !float_pred_set(op) & FLOAT_ALL;
        if p == s {
            return Ok((Some(float_cmp_node(r, cx, f, op, x, y, true)?), Fin::FINAL));
        }
        if float_swap(p) == s {
            return Ok((Some(float_cmp_node(r, cx, f, op, y, x, true)?), Fin::FINAL));
        }
    }
    Ok((None, Fin::FINAL))
}

/// Whether [`emit_values`] writes `s` as one comparison with a constant (or a truth value).
fn simple_set(s: &Set, w: Width) -> bool {
    if s.is_empty() || *s == full(w) {
        return true;
    }
    let wrapped = match s.as_slice() {
        [(lo, hi)] => Some((*lo, *hi)),
        [(z, hi), (lo, m)] if z.is_zero() && m.is_ones() => Some((*lo, *hi)),
        _ => None,
    };
    let Some((lo, hi)) = wrapped else {
        return false;
    };
    if lo == hi {
        return true;
    }
    if let [(a, b)] = complement(s, w).as_slice()
        && a == b
    {
        return true;
    }
    lo.is_zero() || hi.is_ones() || lo == BitVec::smin(w) || hi == BitVec::smax(w)
}

fn emit_values(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    x: u32,
    s: &Set,
    hint: Option<FpFormat>,
) -> Result<Option<u32>, Stop> {
    let w = cx.width_of(x);
    let (zero, max, smin, smax) = (
        BitVec::zero(w),
        BitVec::ones(w),
        BitVec::smin(w),
        BitVec::smax(w),
    );
    if s.is_empty() {
        return bool_const(r, cx, false).map(Some);
    }
    if *s == full(w) {
        return bool_const(r, cx, true).map(Some);
    }
    // One wrapped interval [lo, hi]: either one interval, or two touching both ends.
    let wrapped = match s.as_slice() {
        [(lo, hi)] => Some((*lo, *hi)),
        [(z, hi), (lo, m)] if z.is_zero() && m.is_ones() => Some((*lo, *hi)),
        _ => None,
    };
    // One comparison with a constant.
    if let Some((lo, hi)) = wrapped {
        let comp = complement(s, w);
        let simple = if lo == hi {
            Some((CmpOp::Eq, lo, true))
        } else if let [(a, b)] = comp.as_slice()
            && a == b
        {
            Some((CmpOp::Ne, *a, true))
        } else if lo == smin && hi == max {
            // The negative values: a sign test, not `smin <=u x`.
            Some((CmpOp::Sle, max, true))
        } else if lo == zero && hi == smax {
            Some((CmpOp::Sle, zero, false))
        } else if lo == zero {
            Some((CmpOp::Ule, hi, true))
        } else if hi == max {
            Some((CmpOp::Ule, lo, false))
        } else if lo == smin {
            Some((CmpOp::Sle, hi, true))
        } else if hi == smax {
            Some((CmpOp::Sle, lo, false))
        } else {
            None
        };
        if let Some((op, c, x_first)) = simple {
            return cmp_const(r, cx, op, x, &c, x_first).map(Some);
        }
    }
    // One float comparison with a constant, or its negation.
    if let Some(f) = hint {
        for not in [false, true] {
            let t = if not { complement(s, w) } else { s.clone() };
            if let Some((op, c, x_first)) = float_form(f, &t) {
                let e = r.build(cx, |cx| {
                    let k = match c {
                        Some(c) => cx.mk_const(&c)?,
                        None => x,
                    };
                    let op = match op {
                        Kind::Eq => FpOp::Eq,
                        Kind::Lt => FpOp::Lt,
                        _ => FpOp::Le,
                    };
                    let args = if x_first { [x, k] } else { [k, x] };
                    let e = cx.c_fp(Desc { op, format: f }, &args)?;
                    if not { cx.c_un(UnOp::Not, e) } else { Ok(e) }
                })?;
                return Ok(Some(e));
            }
        }
    }
    let Some((lo, hi)) = wrapped else {
        // Two-point single-bit cube on a 2-bit masked word `x` (`x = y & M` or `x = y | M` with
        // only two unfixed bits `{b0, b1}`): `{c1, c2}` (or its complement) where `c1 ^ c2 == 2^b1`
        // fixes the single remaining bit `b0`, collapsing directly to `extract<b0, 1>(y)` (or `~`).
        if w.bits() <= 64 {
            let full_m = u64::MAX >> (64 - w.bits());
            let xn = cx.node(x);
            let mask_info: Option<(u32, u64, u64)> = match xn.op {
                OpCode::And => cx
                    .const_val(xn.b)
                    .and_then(|v| v.to_u64())
                    .map(|m| (xn.a, m & full_m, 0))
                    .or_else(|| {
                        cx.const_val(xn.a)
                            .and_then(|v| v.to_u64())
                            .map(|m| (xn.b, m & full_m, 0))
                    }),
                OpCode::Or => cx
                    .const_val(xn.b)
                    .and_then(|v| v.to_u64())
                    .map(|m| (xn.a, !m & full_m, m & full_m))
                    .or_else(|| {
                        cx.const_val(xn.a)
                            .and_then(|v| v.to_u64())
                            .map(|m| (xn.b, !m & full_m, m & full_m))
                    }),
                _ => None,
            };
            if let Some((src, varying, fixed_ones)) = mask_info {
                let single_bit_cube = |pts: &Set| -> Option<(u16, bool)> {
                    let [(c1, d1), (c2, d2)] = pts.as_slice() else {
                        return None;
                    };
                    if c1 != d1 || c2 != d2 {
                        return None;
                    }
                    let (v1, v2) = (c1.to_u64()? & full_m, c2.to_u64()? & full_m);
                    let diff = v1 ^ v2;
                    if !diff.is_power_of_two() || (diff & varying) != diff {
                        return None;
                    }
                    let check_mask = !diff & full_m;
                    let target = v1 & check_mask;
                    if (fixed_ones & !varying & check_mask) != (target & !varying & check_mask) {
                        return None;
                    }
                    let rem = varying & check_mask;
                    if !rem.is_power_of_two() {
                        return None;
                    }
                    let bit = rem.trailing_zeros() as u16;
                    let want_one = ((target >> bit) & 1) != 0;
                    Some((bit, want_one))
                };
                if let Some((bit, want_one)) = single_bit_cube(s) {
                    return r
                        .build(cx, |cx| {
                            let b = cx.c_extract(src, bit, 1)?;
                            if want_one {
                                Ok(b)
                            } else {
                                cx.c_un(UnOp::Not, b)
                            }
                        })
                        .map(Some);
                }
                let comp = complement(s, w);
                if let Some((bit, want_one)) = single_bit_cube(&comp) {
                    return r
                        .build(cx, |cx| {
                            let b = cx.c_extract(src, bit, 1)?;
                            if !want_one {
                                Ok(b)
                            } else {
                                cx.c_un(UnOp::Not, b)
                            }
                        })
                        .map(Some);
                }
            }
        }
        return Ok(None);
    };
    // x - lo <=u hi - lo (wrapping); for a naturally aligned power-of-two block `[q*2^k, q*2^k + 2^k - 1]`
    // (`lo <u hi`, `span = 2^k - 1`, `(lo & span) == 0`), prefer `(x >>u k) == q` (2 ops, no wrap).
    let span = BitVec::bin_unchecked(BinOp::Sub, &hi, &lo);
    if ult(&lo, &hi) && BitVec::bin_unchecked(BinOp::And, &lo, &span).is_zero() {
        let span_plus_1 = inc(&span);
        if !span_plus_1.is_zero()
            && BitVec::bin_unchecked(BinOp::And, &span_plus_1, &span).is_zero()
        {
            let k_bits = crate::facts::known::trailing_zeros(&span_plus_1);
            if k_bits > 0 && k_bits < u32::from(w.bits()) {
                let sh = BitVec::wrapping_from_u64(w, u64::from(k_bits));
                let q = BitVec::bin_unchecked(BinOp::LShr, &lo, &sh);
                return r
                    .build(cx, |cx| {
                        let sh_id = cx.mk_const(&sh)?;
                        let shifted = cx.c_bin(BinOp::LShr, x, sh_id)?;
                        let q_id = cx.mk_const(&q)?;
                        cx.c_cmp(CmpOp::Eq, shifted, q_id)
                    })
                    .map(Some);
            }
        }
    }
    r.build(cx, |cx| {
        let l = cx.mk_const(&lo)?;
        let d = cx.c_bin(BinOp::Sub, x, l)?;
        let k = cx.mk_const(&span)?;
        cx.c_cmp(CmpOp::Ule, d, k)
    })
    .map(Some)
}

enum MaskCase {
    Const(bool),
    Expr(u32),
    Bit { expr: u32, bit: u16, set: bool },
}

/// An OR of every value a bounded word can take is true (or the common conjunct); an OR of
/// every value with one unknown bit set (or clear) is that single bit test. VM case tables
/// spell `c` as `(x & m == k0) & c | …` or `extract<b, 1>(x)` as `(x == 1) | (x == 3) | …`.
fn exhaustive_mask_cases(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    root: u32,
) -> Result<Option<(MaskCase, Fin)>, Stop> {
    const MAX_TERMS: usize = 32;

    let mut terms = Vec::new();
    let mut todo = vec![root];
    while let Some(e) = todo.pop() {
        r.meter.charge(Counter::PassWork, 1)?;
        let n = cx.node(e);
        if n.op == OpCode::Or && n.width == 1 {
            todo.push(n.a);
            todo.push(n.b);
        } else {
            terms.push(e);
            if terms.len() > MAX_TERMS {
                return Ok(None);
            }
        }
    }
    if terms.len() < 2 {
        return Ok(None);
    }

    let first = cx.node(terms[0]);
    let candidates = if first.op == OpCode::And && first.width == 1 {
        [Some(first.a), Some(first.b), None]
    } else {
        [None, None, None]
    };
    for common in candidates.into_iter().flatten().map(Some).chain([None]) {
        let mut expr = None;
        let mut values = Vec::new();
        let mut valid = true;
        for &term in &terms {
            let test = if let Some(c) = common {
                let n = cx.node(term);
                if n.op != OpCode::And || n.width != 1 {
                    valid = false;
                    break;
                }
                if n.a == c {
                    n.b
                } else if n.b == c {
                    n.a
                } else {
                    valid = false;
                    break;
                }
            } else {
                term
            };
            let n = cx.node(test);
            if n.op != OpCode::Eq {
                valid = false;
                break;
            }
            let (e, k) = match (cx.const_val(n.a), cx.const_val(n.b)) {
                (None, Some(k)) => (n.a, k),
                (Some(k), None) => (n.b, k),
                _ => {
                    valid = false;
                    break;
                }
            };
            if expr.replace(e).is_some_and(|old| old != e) {
                valid = false;
                break;
            }
            let Some(k) = k.to_u64() else {
                valid = false;
                break;
            };
            values.push(k);
        }
        let Some(e) = expr.filter(|_| valid) else {
            continue;
        };
        let ew = cx.wid(e);
        if ew == 0 || ew > 64 {
            continue;
        }
        let full_mask = u64::MAX >> (64 - ew);
        let (kb, fin) = super::known_words(r, cx, e)?;
        let (kz, ko) = match kb {
            Some([z, o]) => (z & full_mask, o & full_mask),
            None => continue,
        };
        let unk = full_mask & !(kz | ko);
        let bits = unk.count_ones();
        if bits > 5 {
            continue;
        }
        values.retain(|&v| (v & kz) == 0 && (v & ko) == ko);
        values.sort_unstable();
        values.dedup();
        if values.is_empty() {
            return Ok(Some((MaskCase::Const(false), fin)));
        }
        if values.len() == 1usize << bits {
            return Ok(Some((
                common.map_or(MaskCase::Const(true), MaskCase::Expr),
                fin,
            )));
        }
        if common.is_none() && bits >= 1 && values.len() == (1usize << (bits - 1)) {
            let mut rem = unk;
            while rem != 0 {
                let b = rem.trailing_zeros() as u16;
                rem &= rem - 1;
                if values.iter().all(|&v| (v >> b) & 1 == 1) {
                    return Ok(Some((
                        MaskCase::Bit {
                            expr: e,
                            bit: b,
                            set: true,
                        },
                        fin,
                    )));
                }
                if values.iter().all(|&v| (v >> b) & 1 == 0) {
                    return Ok(Some((
                        MaskCase::Bit {
                            expr: e,
                            bit: b,
                            set: false,
                        },
                        fin,
                    )));
                }
            }
        }
    }
    Ok(None)
}

/// Exact truth-table collapse for a 1-bit predicate whose entire cone depends on at most a few
/// live input bits (`<= 4` bits across 1–2 sources for any `>= 5`-node cone, or `<= 8` bits of
/// 1 source for heavier `>= 14`-node predicates such as 8-bit carry/bit-table guards).
///
/// Catches both small-domain nonlinear multiplier equalities like
/// `(v & 24) * C1 == (v & 16) * C2 -> (v & 24) == 0` and standalone narrow-width predicates
/// `P(trunc<8>(x)) -> trunc<8>(x) == K`.
fn small_support_pred(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    root: u32,
) -> Result<Option<Step>, Stop> {
    const MAX_NODES: usize = 192;
    let rn = cx.node(root);
    if rn.width != 1
        || cx.meta[root as usize].tree < 5
        || !matches!(rn.op, OpCode::Eq | OpCode::Ne | OpCode::And | OpCode::Or)
        || (matches!(rn.op, OpCode::Eq | OpCode::Ne) && cx.wid(rn.a) < 16)
    {
        return Ok(None);
    }

    enum LeafKind {
        /// `And(src, m)` -> `(val_of(src) & m)`
        AndMask(usize, u64),
        /// `Extract(src, lo, len)` -> `((val_of(src) >> lo) & low_mask(len))`
        Extract(usize, u32, u64),
        /// `LShr(src, s)` -> `(val_of(src) >> s)`
        LShr(usize, u32),
        /// Generic node `id` with `<= 4` unknown bits (`unk_mask`, `known_one`)
        KnownBits(usize, u64),
    }

    let mut sources: Vec<(u32, u64)> = Vec::new(); // (src_node, union_mask)
    let mut leaves: IdMap<u32, LeafKind> = IdMap::default();
    let mut order: Vec<u32> = Vec::new();
    let mut seen: IdMap<u32, bool> = IdMap::default();
    let mut stack: Vec<(u32, bool)> = vec![(root, false)];
    let mut fin = Fin::FINAL;

    let add_source = |sources: &mut Vec<(u32, u64)>, src: u32, mask: u64| -> Option<usize> {
        if let Some(pos) = sources.iter().position(|&(s, _)| s == src) {
            sources[pos].1 |= mask;
            Some(pos)
        } else if sources.len() < 2 {
            let pos = sources.len();
            sources.push((src, mask));
            Some(pos)
        } else {
            None
        }
    };

    let pure_op = |op: OpCode| -> bool {
        matches!(
            op,
            OpCode::Const
                | OpCode::Add
                | OpCode::Sub
                | OpCode::Mul
                | OpCode::Neg
                | OpCode::Not
                | OpCode::And
                | OpCode::Or
                | OpCode::Xor
                | OpCode::Shl
                | OpCode::LShr
                | OpCode::AShr
                | OpCode::RotL
                | OpCode::RotR
                | OpCode::Extract
                | OpCode::Concat
                | OpCode::Zext
                | OpCode::Sext
                | OpCode::Select
                | OpCode::Eq
                | OpCode::Ne
                | OpCode::Ult
                | OpCode::Ule
                | OpCode::Slt
                | OpCode::Sle
                | OpCode::Popcnt
                | OpCode::Clz
                | OpCode::Ctz
                | OpCode::Bswap
                | OpCode::BitRev
        )
    };

    while let Some((id, ready)) = stack.pop() {
        if ready {
            order.push(id);
            continue;
        }
        if seen.contains_key(&id) {
            continue;
        }
        if seen.len() >= MAX_NODES {
            return Ok(None);
        }
        let w = cx.wid(id);
        if w == 0 || w > 64 {
            return Ok(None);
        }
        seen.insert(id, true);
        let nd = cx.node(id);
        if cx.is_const(id) {
            order.push(id);
            continue;
        }
        // Check direct narrow-bit-mask leaves BEFORE descending.
        if id != root {
            if nd.op == OpCode::And
                && let Some((src, m)) = match (
                    cx.const_val(nd.a).and_then(|v| v.to_u64()),
                    cx.const_val(nd.b).and_then(|v| v.to_u64()),
                ) {
                    (None, Some(m)) => Some((nd.a, m & (u64::MAX >> (64 - w)))),
                    (Some(m), None) => Some((nd.b, m & (u64::MAX >> (64 - w)))),
                    _ => None,
                }
                && m != 0
                && m.count_ones() <= 8
                && cx.wid(src) <= 64
                && (w > 8 || cx.node(src).op == OpCode::Sym)
                && matches!(
                    cx.node(src).op,
                    OpCode::Sym
                        | OpCode::Add
                        | OpCode::Sub
                        | OpCode::Mul
                        | OpCode::LShr
                        | OpCode::AShr
                        | OpCode::Shl
                        | OpCode::Zext
                        | OpCode::Sext
                        | OpCode::Select
                        | OpCode::Extract
                )
            {
                let Some(s_idx) = add_source(&mut sources, src, m) else {
                    return Ok(None);
                };
                leaves.insert(id, LeafKind::AndMask(s_idx, m));
                order.push(id);
                continue;
            }
            if nd.op == OpCode::Extract
                && w <= 8
                && cx.wid(nd.a) <= 64
                && (cx.wid(nd.a) > 8 || cx.node(nd.a).op == OpCode::Sym)
            {
                let sw = cx.wid(nd.a);
                let lo = nd.b;
                if lo + u32::from(w) <= u32::from(sw)
                    && matches!(
                        cx.node(nd.a).op,
                        OpCode::Sym
                            | OpCode::Zext
                            | OpCode::Sext
                            | OpCode::Shl
                            | OpCode::LShr
                            | OpCode::AShr
                            | OpCode::Select
                    )
                {
                    let lm = u64::MAX >> (64 - w);
                    let m = lm << lo;
                    let Some(s_idx) = add_source(&mut sources, nd.a, m) else {
                        return Ok(None);
                    };
                    leaves.insert(id, LeafKind::Extract(s_idx, lo, lm));
                    order.push(id);
                    continue;
                }
            }
            if nd.op == OpCode::LShr
                && let Some(sh) = cx.const_val(nd.b).and_then(|v| v.to_u64())
                && sh < u64::from(w)
                && u64::from(w) - sh <= 8
                && cx.node(nd.a).op == OpCode::Sym
            {
                let rem = (u64::from(w) - sh) as u16;
                let m = (u64::MAX >> (64 - rem)) << sh;
                let Some(s_idx) = add_source(&mut sources, nd.a, m) else {
                    return Ok(None);
                };
                leaves.insert(id, LeafKind::LShr(s_idx, sh as u32));
                order.push(id);
                continue;
            }
        }
        if !pure_op(nd.op) {
            let full_m = u64::MAX >> (64 - w);
            let (kb, f_kb) = super::known_words(r, cx, id)?;
            fin = fin.and(f_kb);
            let (unk, ko) = match kb {
                Some([z, o]) => (full_m & !(z | o), o & full_m),
                None => (full_m, 0),
            };
            if unk == 0 || unk.count_ones() > 8 {
                return Ok(None);
            }
            if ko != 0 && sources.iter().any(|&(s, _)| s == id) {
                return Ok(None);
            }
            let Some(s_idx) = add_source(&mut sources, id, unk) else {
                return Ok(None);
            };
            leaves.insert(id, LeafKind::KnownBits(s_idx, ko));
            order.push(id);
            continue;
        }
        stack.push((id, true));
        for c in nd.children() {
            if !seen.contains_key(&c) {
                stack.push((c, false));
            }
        }
    }

    if sources.is_empty() || order.len() < 5 {
        return Ok(None);
    }
    let has_wide_eq = order.iter().any(|&id| {
        let n = cx.node(id);
        matches!(n.op, OpCode::Eq | OpCode::Ne) && cx.wid(n.a) >= 16
    });
    if !has_wide_eq {
        return Ok(None);
    }
    let has_mul = order.iter().any(|&id| cx.node(id).op == OpCode::Mul);
    if (!has_mul || matches!(rn.op, OpCode::And | OpCode::Or)) && order.len() < 16 {
        return Ok(None);
    }
    let total_bits: u32 = sources.iter().map(|&(_, m)| m.count_ones()).sum();
    if total_bits == 0 || total_bits > 8 {
        return Ok(None);
    }
    if sources.len() > 1 && total_bits > 4 {
        return Ok(None);
    }

    let cases = 1usize << total_bits;
    let work = ((order.len() * cases) as u64 / 4).max(1);
    r.meter.charge(Counter::PassWork, work)?;

    // Build bit-position tables for each source mask.
    let mut bit_pos: Vec<(usize, u16)> = Vec::with_capacity(total_bits as usize);
    for (s_idx, &(_, mask)) in sources.iter().enumerate() {
        let mut rem = mask;
        while rem != 0 {
            let b = rem.trailing_zeros() as u16;
            rem &= rem - 1;
            bit_pos.push((s_idx, b));
        }
    }

    let mut slot_of: IdMap<u32, usize> = IdMap::default();
    for (idx, &id) in order.iter().enumerate() {
        slot_of.insert(id, idx);
    }
    let mut vals = vec![0u64; order.len()];
    let mut table = vec![false; cases];
    let mut hits = 0usize;

    let sext_u64 = |v: u64, w: u16| -> i64 {
        let sh = 64 - u32::from(w);
        ((v << sh) as i64) >> sh
    };

    for (assign, out_slot) in table.iter_mut().enumerate().take(cases) {
        let mut src_vals = [0u64; 2];
        for (bit_k, &(s_idx, b)) in bit_pos.iter().enumerate() {
            if ((assign >> bit_k) & 1) != 0 {
                src_vals[s_idx] |= 1u64 << b;
            }
        }
        for (idx, &id) in order.iter().enumerate() {
            if let Some(lk) = leaves.get(&id) {
                vals[idx] = match *lk {
                    LeafKind::AndMask(s_idx, m) => src_vals[s_idx] & m,
                    LeafKind::Extract(s_idx, lo, lm) => (src_vals[s_idx] >> lo) & lm,
                    LeafKind::LShr(s_idx, sh) => src_vals[s_idx] >> sh,
                    LeafKind::KnownBits(s_idx, ko) => src_vals[s_idx] | ko,
                };
                continue;
            }
            if let Some(cv) = cx.const_val(id) {
                vals[idx] = cv.to_u64().unwrap_or(0);
                continue;
            }
            let nd = cx.node(id);
            let w = nd.width;
            let wm = u64::MAX >> (64 - w);
            let va = vals[slot_of[&nd.a]];
            let out = match nd.op {
                OpCode::Not => !va,
                OpCode::Neg => va.wrapping_neg(),
                OpCode::Zext => va,
                OpCode::Sext => {
                    let sw = cx.wid(nd.a);
                    sext_u64(va, sw) as u64
                }
                OpCode::Extract => (va >> nd.b) & wm,
                OpCode::Popcnt => u64::from((va & wm).count_ones()),
                OpCode::Clz => {
                    u64::from(((va & wm).leading_zeros()).saturating_sub(64 - u32::from(w)))
                }
                OpCode::Ctz => u64::from((va & wm).trailing_zeros().min(u32::from(w))),
                OpCode::Bswap => (va & wm).swap_bytes() >> (64 - w),
                OpCode::BitRev => (va & wm).reverse_bits() >> (64 - w),
                OpCode::Select => {
                    if (va & 1) != 0 {
                        vals[slot_of[&nd.b]]
                    } else {
                        vals[slot_of[&nd.c]]
                    }
                }
                op => {
                    let vb = vals[slot_of[&nd.b]];
                    match op {
                        OpCode::Add => va.wrapping_add(vb),
                        OpCode::Sub => va.wrapping_sub(vb),
                        OpCode::Mul => va.wrapping_mul(vb),
                        OpCode::And => va & vb,
                        OpCode::Or => va | vb,
                        OpCode::Xor => va ^ vb,
                        OpCode::Shl => {
                            if vb >= u64::from(w) {
                                0
                            } else {
                                va << vb
                            }
                        }
                        OpCode::LShr => {
                            if vb >= u64::from(w) {
                                0
                            } else {
                                va >> vb
                            }
                        }
                        OpCode::AShr => {
                            let sh = vb.min(u64::from(w - 1));
                            (sext_u64(va, w) >> sh) as u64
                        }
                        OpCode::RotL | OpCode::RotR => {
                            let s = (vb % u64::from(w)) as u32;
                            if s == 0 {
                                va
                            } else if op == OpCode::RotL {
                                (va << s) | (va >> (u32::from(w) - s))
                            } else {
                                (va >> s) | (va << (u32::from(w) - s))
                            }
                        }
                        OpCode::Concat => {
                            let lw = cx.wid(nd.b);
                            (va << lw) | vb
                        }
                        OpCode::Eq => u64::from(va == vb),
                        OpCode::Ne => u64::from(va != vb),
                        OpCode::Ult => u64::from(va < vb),
                        OpCode::Ule => u64::from(va <= vb),
                        OpCode::Slt => {
                            let cw = cx.wid(nd.a);
                            u64::from(sext_u64(va, cw) < sext_u64(vb, cw))
                        }
                        OpCode::Sle => {
                            let cw = cx.wid(nd.a);
                            u64::from(sext_u64(va, cw) <= sext_u64(vb, cw))
                        }
                        _ => return Ok(None),
                    }
                }
            };
            vals[idx] = out & wm;
        }
        let bit = (vals[order.len() - 1] & 1) != 0;
        *out_slot = bit;
        hits += usize::from(bit);
    }

    let before = cx.len() as u32;
    let stops: Vec<u32> = sources
        .iter()
        .map(|&(s, _)| s)
        .filter(|&s| s < before && !cx.is_const(s))
        .collect();

    // 1. Constant result (`false` or `true`).
    if hits == 0 || hits == cases {
        let e = bool_const(r, cx, hits == cases)?;
        return finish(r, cx, PassKind::Compares, root, e, before, &[], fin).map(Some);
    }

    // Drop irrelevant input bits so emitted comparisons only test live bits.
    let active: Vec<usize> = (0..bit_pos.len())
        .filter(|&k| (0..cases).any(|a| (a & (1 << k)) == 0 && table[a] != table[a | (1 << k)]))
        .collect();
    if active.is_empty() {
        return Ok(None);
    }
    let act_cases = 1usize << active.len();
    let mut act_hits: Vec<usize> = Vec::new();
    let mut act_misses: Vec<usize> = Vec::new();
    for ra in 0..act_cases {
        let mut full_a = 0usize;
        for (j, &orig_k) in active.iter().enumerate() {
            if ((ra >> j) & 1) != 0 {
                full_a |= 1 << orig_k;
            }
        }
        if table[full_a] {
            act_hits.push(ra);
        } else {
            act_misses.push(ra);
        }
    }

    let emit_eq_assign =
        |r: &mut Runner<'_, '_>, cx: &mut Context, ra: usize, want_eq: bool| -> Result<u32, Stop> {
            let mut per_src = [0u64; 2];
            let mut per_mask = [0u64; 2];
            for (j, &orig_k) in active.iter().enumerate() {
                let (s_idx, b) = bit_pos[orig_k];
                per_mask[s_idx] |= 1u64 << b;
                if ((ra >> j) & 1) != 0 {
                    per_src[s_idx] |= 1u64 << b;
                }
            }
            let mut parts: Vec<u32> = Vec::with_capacity(2);
            for (s_idx, &(src, _)) in sources.iter().enumerate() {
                let m = per_mask[s_idx];
                if m == 0 {
                    continue;
                }
                let v = per_src[s_idx];
                let sw = cx.wid(src);
                let full_m = u64::MAX >> (64 - sw);
                let cmp_node = r.build(cx, |cx| {
                    if m.count_ones() == 1 {
                        let bit = m.trailing_zeros() as u16;
                        let ex = cx.c_extract(src, bit, 1)?;
                        let set = (v != 0) == want_eq;
                        if set { Ok(ex) } else { cx.c_un(UnOp::Not, ex) }
                    } else {
                        let op = if want_eq { CmpOp::Eq } else { CmpOp::Ne };
                        if m == full_m {
                            let kv = cx.mk_const_u64(sw, v)?;
                            cx.c_cmp(op, src, kv)
                        } else if (m & (m + 1)) == 0 {
                            let len = m.count_ones() as u16;
                            let tr = cx.c_extract(src, 0, len)?;
                            let kv = cx.mk_const_u64(len, v)?;
                            cx.c_cmp(op, tr, kv)
                        } else {
                            let km = cx.mk_const_u64(sw, m)?;
                            let masked = cx.c_bin(BinOp::And, src, km)?;
                            let kv = cx.mk_const_u64(sw, v)?;
                            cx.c_cmp(op, masked, kv)
                        }
                    }
                })?;
                parts.push(cmp_node);
            }
            if parts.len() == 1 {
                Ok(parts[0])
            } else {
                let op = if want_eq { BinOp::And } else { BinOp::Or };
                r.build(cx, |cx| cx.c_bin(op, parts[0], parts[1]))
            }
        };

    let emitted = if act_hits.len() == 1 {
        Some(emit_eq_assign(r, cx, act_hits[0], true)?)
    } else if act_misses.len() == 1 {
        Some(emit_eq_assign(r, cx, act_misses[0], false)?)
    } else if active.len() <= 3 {
        let mut tt = 0u8;
        for row in 0..8usize {
            let mut ra = 0usize;
            for j in 0..active.len() {
                if ((row >> j) & 1) != 0 {
                    ra |= 1 << j;
                }
            }
            if act_hits.contains(&ra) {
                tt |= 1u8 << row;
            }
        }
        let mut bit_atoms = Vec::with_capacity(active.len());
        for &orig_k in &active {
            let (s_idx, b) = bit_pos[orig_k];
            let src = sources[s_idx].0;
            bit_atoms.push(r.build(cx, |cx| cx.c_extract(src, b, 1))?);
        }
        Some(super::bitwise::emit(r, cx, tt, &bit_atoms)?)
    } else if act_hits.len() == 2 && order.len() >= 12 {
        let a = emit_eq_assign(r, cx, act_hits[0], true)?;
        let b = emit_eq_assign(r, cx, act_hits[1], true)?;
        Some(r.build(cx, |cx| cx.c_bin(BinOp::Or, a, b))?)
    } else if act_misses.len() == 2 && order.len() >= 12 {
        let a = emit_eq_assign(r, cx, act_misses[0], false)?;
        let b = emit_eq_assign(r, cx, act_misses[1], false)?;
        Some(r.build(cx, |cx| cx.c_bin(BinOp::And, a, b))?)
    } else {
        None
    };

    let Some(e) = emitted else {
        super::discard(r, cx, before);
        return Ok(None);
    };
    finish(r, cx, PassKind::Compares, root, e, before, &stops, fin).map(Some)
}

/// Sign test on a sign-extension bit hack `((y ^ 2^(k-1)) - 2^(k-1)) <s 0` (or `0 <=s ...`)
/// where bits `k..w` of `y` are known zero: this is exact `extract<k-1, 1>(y)` (or its negation).
fn sign_extend_sign_test(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
) -> Result<Option<(u32, u16, bool, Fin)>, Stop> {
    let node = cx.node(n);
    let (arg, is_neg) = match node.op {
        OpCode::Slt if cx.const_val(node.b).is_some_and(|v| v.is_zero()) => (node.a, true),
        OpCode::Sle if cx.const_val(node.a).is_some_and(|v| v.is_zero()) => (node.b, false),
        _ => return Ok(None),
    };
    let w = cx.wid(arg);
    if !(2..=64).contains(&w) {
        return Ok(None);
    }
    let mask = u64::MAX >> (64 - w);
    let an = cx.node(arg);
    let (lhs, sub_val) = match an.op {
        OpCode::Sub => match cx.const_val(an.b).and_then(|v| v.to_u64()) {
            Some(c) => (an.a, c & mask),
            None => return Ok(None),
        },
        OpCode::Add => match (
            cx.const_val(an.a).and_then(|v| v.to_u64()),
            cx.const_val(an.b).and_then(|v| v.to_u64()),
        ) {
            (None, Some(c)) => (an.a, c.wrapping_neg() & mask),
            (Some(c), None) => (an.b, c.wrapping_neg() & mask),
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    if sub_val == 0 || !sub_val.is_power_of_two() {
        return Ok(None);
    }
    let bit = sub_val.trailing_zeros() as u16;
    let xn = cx.node(lhs);
    if xn.op != OpCode::Xor {
        return Ok(None);
    }
    let y = match (
        cx.const_val(xn.a).and_then(|v| v.to_u64()),
        cx.const_val(xn.b).and_then(|v| v.to_u64()),
    ) {
        (None, Some(c)) if (c & mask) == sub_val => xn.a,
        (Some(c), None) if (c & mask) == sub_val => xn.b,
        _ => return Ok(None),
    };
    let k = u32::from(bit) + 1;
    let hi_mask = if k >= u32::from(w) {
        0
    } else {
        mask & !((1u64 << k) - 1)
    };
    if hi_mask == 0 {
        return Ok(Some((y, bit, is_neg, Fin::FINAL)));
    }
    let (kb, fin) = super::known_words(r, cx, y)?;
    if let Some([kz, _]) = kb
        && (kz & hi_mask) == hi_mask
    {
        return Ok(Some((y, bit, is_neg, fin)));
    }
    Ok(None)
}

/// Decides signed addition/subtraction overflow sign-bit idioms at any width `W >= 2` when operand
/// signed intervals prove overflow impossible (or unconditional):
/// - `((x ^ y) & ((x - y) ^ x)) <s 0`       (`ssub.overflow(x, y)`)
/// - `((a ^ b) & ((~a + b) ^ b)) <s 0`      (`ssub.overflow(b, a + 1)`)
/// - `((~(x ^ y)) & ((x + y) ^ x)) <s 0`    (`sadd.overflow(x, y)`)
/// - `0 <=s (x ^ y) & ((x + y) ^ x) <s 0`   (LLVM `eq_signs` split-comparison form)
/// - `((x <s 0) == (y <s 0)) & ((x + y <s 0) != (x <s 0))`
///
/// and their `0 <=s ...` / De Morgan `|` complements.
fn signed_overflow_sign_test(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
) -> Result<Option<(bool, Fin)>, Stop> {
    #[derive(Copy, Clone)]
    enum Kind {
        Add(u32, u32),
        Sub(u32, u32),
        SubInc(u32, u32), // b - a - 1  (via ~a + b)
    }
    let is_zero = |id: u32| cx.const_val(id).is_some_and(|v| v.is_zero());
    let sign_lt_zero = |id: u32| -> Option<u32> {
        let nd = cx.node(id);
        (nd.op == OpCode::Slt && is_zero(nd.b)).then_some(nd.a)
    };
    // Recognizes sign-parity comparisons between two equal-width values:
    // `(a, b, diff)` where `diff == true` means `(a <s 0) != (b <s 0)` and `false` means `==`.
    let sign_xor_test = |id: u32| -> Option<(u32, u32, bool)> {
        let nd = cx.node(id);
        match nd.op {
            OpCode::Slt if is_zero(nd.b) => {
                let an = cx.node(nd.a);
                if an.op == OpCode::Xor {
                    Some((an.a, an.b, true))
                } else if an.op == OpCode::Not && cx.node(an.a).op == OpCode::Xor {
                    let xn = cx.node(an.a);
                    Some((xn.a, xn.b, false))
                } else {
                    None
                }
            }
            OpCode::Sle if is_zero(nd.a) => {
                let bn = cx.node(nd.b);
                if bn.op == OpCode::Xor {
                    Some((bn.a, bn.b, false))
                } else if bn.op == OpCode::Not && cx.node(bn.a).op == OpCode::Xor {
                    let xn = cx.node(bn.a);
                    Some((xn.a, xn.b, true))
                } else {
                    None
                }
            }
            OpCode::Eq | OpCode::Ne | OpCode::Xor if nd.width == 1 => {
                let (a, b) = (sign_lt_zero(nd.a)?, sign_lt_zero(nd.b)?);
                if cx.wid(a) != cx.wid(b) {
                    return None;
                }
                Some((a, b, nd.op != OpCode::Eq))
            }
            _ => None,
        }
    };
    // Matches `partner` against `(u, v)` and checks whether `sum_or_diff` is `u+v`, `u-v`, or `~other+partner`.
    let match_result_xor = |same_input_signs: bool,
                            u: u32,
                            v: u32,
                            a: u32,
                            b: u32|
     -> Option<Kind> {
        for (sum_or_diff, partner) in [(a, b), (b, a)] {
            let other = if partner == u {
                v
            } else if partner == v {
                u
            } else {
                continue;
            };
            let sn = cx.node(sum_or_diff);
            if same_input_signs {
                if sn.op == OpCode::Add && ((sn.a == u && sn.b == v) || (sn.a == v && sn.b == u)) {
                    return Some(Kind::Add(u, v));
                }
            } else {
                if sn.op == OpCode::Sub && sn.a == partner && sn.b == other {
                    return Some(Kind::Sub(partner, other));
                }
                if sn.op == OpCode::Add {
                    for (na, nb) in [(sn.a, sn.b), (sn.b, sn.a)] {
                        if nb == partner && cx.node(na).op == OpCode::Not && cx.node(na).a == other
                        {
                            return Some(Kind::SubInc(partner, other));
                        }
                    }
                }
            }
        }
        None
    };
    let node = cx.node(n);
    let (kind, want_overflow) = match node.op {
        OpCode::Slt if is_zero(node.b) => {
            let an = cx.node(node.a);
            if an.op != OpCode::And {
                return Ok(None);
            }
            let match_pair = |p: u32, q: u32| -> Option<Kind> {
                let pn = cx.node(p);
                let qn = cx.node(q);
                if qn.op != OpCode::Xor {
                    return None;
                }
                if pn.op == OpCode::Xor {
                    match_result_xor(false, pn.a, pn.b, qn.a, qn.b)
                } else if pn.op == OpCode::Not && cx.node(pn.a).op == OpCode::Xor {
                    let xn = cx.node(pn.a);
                    match_result_xor(true, xn.a, xn.b, qn.a, qn.b)
                } else {
                    None
                }
            };
            let Some(k) = match_pair(an.a, an.b).or_else(|| match_pair(an.b, an.a)) else {
                return Ok(None);
            };
            (k, true)
        }
        OpCode::Sle if is_zero(node.a) => {
            let an = cx.node(node.b);
            if an.op != OpCode::And {
                return Ok(None);
            }
            let match_pair = |p: u32, q: u32| -> Option<Kind> {
                let pn = cx.node(p);
                let qn = cx.node(q);
                if qn.op != OpCode::Xor {
                    return None;
                }
                if pn.op == OpCode::Xor {
                    match_result_xor(false, pn.a, pn.b, qn.a, qn.b)
                } else if pn.op == OpCode::Not && cx.node(pn.a).op == OpCode::Xor {
                    let xn = cx.node(pn.a);
                    match_result_xor(true, xn.a, xn.b, qn.a, qn.b)
                } else {
                    None
                }
            };
            let Some(k) = match_pair(an.a, an.b).or_else(|| match_pair(an.b, an.a)) else {
                return Ok(None);
            };
            (k, false)
        }
        OpCode::And | OpCode::Or if node.width == 1 => {
            let want_ovf = node.op == OpCode::And;
            let (Some((pa, pb, pd)), Some((qa, qb, qd))) =
                (sign_xor_test(node.a), sign_xor_test(node.b))
            else {
                return Ok(None);
            };
            // For `And` (`want_ovf`): result comparison has `diff == true`;
            // for `Or` (`!want_ovf`): result comparison has `diff == false` (De Morgan).
            let try_dir = |(ia, ib, idiff): (u32, u32, bool),
                           (ra, rb, rdiff): (u32, u32, bool)|
             -> Option<Kind> {
                if rdiff != want_ovf {
                    return None;
                }
                // `Add` needs same input signs (`idiff == false` under `And`, `true` under `Or`).
                let same_signs = idiff != want_ovf;
                match_result_xor(same_signs, ia, ib, ra, rb)
            };
            let Some(k) =
                try_dir((pa, pb, pd), (qa, qb, qd)).or_else(|| try_dir((qa, qb, qd), (pa, pb, pd)))
            else {
                return Ok(None);
            };
            (k, want_ovf)
        }
        _ => return Ok(None),
    };
    let (lhs, rhs) = match kind {
        Kind::Add(x, y) | Kind::Sub(x, y) | Kind::SubInc(x, y) => (x, y),
    };
    let w = cx.wid(lhs);
    if w < 2 || cx.wid(rhs) != w {
        return Ok(None);
    }
    let (fl, fin_l) = super::facts(r, cx, lhs)?;
    let (fr, fin_r) = super::facts(r, cx, rhs)?;
    let (Some(fl), Some(fr)) = (fl, fr) else {
        return Ok(None);
    };
    let signed_tag = |op: BinOp, x: &BitVec, y: &BitVec| -> (BitVec, i8) {
        let res = BitVec::bin_unchecked(op, x, y);
        let (sx, sy, sr) = (x.msb(), y.msb(), res.msb());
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
        (res, tag)
    };
    let (ll, lh) = (fl.srange().lo(), fl.srange().hi());
    let (rl, rh) = (fr.srange().lo(), fr.srange().hi());
    let (lt, ht): (i16, i16) = match kind {
        Kind::Add(..) => (
            i16::from(signed_tag(BinOp::Add, &ll, &rl).1),
            i16::from(signed_tag(BinOp::Add, &lh, &rh).1),
        ),
        Kind::Sub(..) => (
            i16::from(signed_tag(BinOp::Sub, &ll, &rh).1),
            i16::from(signed_tag(BinOp::Sub, &lh, &rl).1),
        ),
        Kind::SubInc(..) => {
            let one = BitVec::one(fl.width());
            let (d1, t1) = signed_tag(BinOp::Sub, &ll, &rh);
            let (_, t2) = signed_tag(BinOp::Sub, &d1, &one);
            let (d3, t3) = signed_tag(BinOp::Sub, &lh, &rl);
            let (_, t4) = signed_tag(BinOp::Sub, &d3, &one);
            (i16::from(t1) + i16::from(t2), i16::from(t3) + i16::from(t4))
        }
    };
    let fin = fin_l.and(fin_r);
    if lt == 0 && ht == 0 {
        Ok(Some((!want_overflow, fin)))
    } else if lt != 0 && lt == ht {
        Ok(Some((want_overflow, fin)))
    } else {
        Ok(None)
    }
}

/// Peel identical enclosing operations from `a` and `b` while tracking the surviving low
/// bit prefix `bits` such that `pa ≡ pb (mod 2^bits)` implies `a == b`. Forward congruence
/// only: equal arguments under a shared operation imply equal outputs, never the converse.
fn peel_congruence(cx: &Context, mut a: u32, mut b: u32) -> (u32, u32, u16) {
    let mut bits = cx.wid(a);
    for _ in 0..MAX_PEEL {
        if a == b || bits == 0 {
            break;
        }
        let (x, y) = (cx.node(a), cx.node(b));
        if x.width != y.width || x.op != y.op {
            break;
        }
        match x.op {
            OpCode::Add => {
                if x.a == y.a {
                    (a, b) = (x.b, y.b);
                } else if x.b == y.b {
                    (a, b) = (x.a, y.a);
                } else if x.a == y.b {
                    (a, b) = (x.b, y.a);
                } else if x.b == y.a {
                    (a, b) = (x.a, y.b);
                } else {
                    break;
                }
            }
            OpCode::Sub => {
                if x.a == y.a {
                    (a, b) = (x.b, y.b);
                } else if x.b == y.b {
                    (a, b) = (x.a, y.a);
                } else {
                    break;
                }
            }
            OpCode::Not | OpCode::Neg => (a, b) = (x.a, y.a),
            OpCode::Zext | OpCode::Sext => {
                let wa = cx.wid(x.a);
                if wa != cx.wid(y.a) {
                    break;
                }
                bits = bits.min(wa);
                (a, b) = (x.a, y.a);
            }
            OpCode::Extract if x.b == y.b => {
                let wa = cx.wid(x.a);
                let Some(need) = u16::try_from(x.b).ok().and_then(|lo| lo.checked_add(bits)) else {
                    break;
                };
                if wa != cx.wid(y.a) || need > wa {
                    break;
                }
                bits = need;
                (a, b) = (x.a, y.a);
            }
            OpCode::Concat => {
                if cx.wid(x.a) != cx.wid(y.a) || cx.wid(x.b) != cx.wid(y.b) {
                    break;
                }
                let w_lo = cx.wid(x.b);
                if x.a == y.a {
                    bits = bits.min(w_lo);
                    (a, b) = (x.b, y.b);
                } else if x.b == y.b {
                    bits = bits.saturating_sub(w_lo);
                    (a, b) = (x.a, y.a);
                } else {
                    break;
                }
            }
            OpCode::Select => {
                if x.a == y.a && x.b == y.b {
                    (a, b) = (x.c, y.c);
                } else if x.a == y.a && x.c == y.c {
                    (a, b) = (x.b, y.b);
                } else if x.b == y.b && x.c == y.c {
                    bits = 1;
                    (a, b) = (x.a, y.a);
                } else {
                    break;
                }
            }
            _ if x.op.as_cmp().is_some() || x.op.as_bin().is_some() => {
                let swapped = x.op.as_bin().is_some_and(BinOp::is_commutative)
                    || x.op.as_cmp().is_some_and(CmpOp::is_commutative);
                let (next_a, next_b, shared, is_lhs) = if x.a == y.a {
                    (x.b, y.b, x.a, false)
                } else if x.b == y.b {
                    (x.a, y.a, x.b, true)
                } else if swapped && x.a == y.b {
                    (x.b, y.a, x.a, false)
                } else if swapped && x.b == y.a {
                    (x.a, y.b, x.b, true)
                } else {
                    break;
                };
                if cx.wid(next_a) != cx.wid(next_b) {
                    break;
                }
                bits = match x.op {
                    OpCode::Mul => {
                        if let Some(k) = cx.const_val(shared) {
                            let tz = crate::facts::known::trailing_zeros(&k).min(u32::from(bits));
                            bits.saturating_sub(tz as u16)
                        } else {
                            bits
                        }
                    }
                    OpCode::And => {
                        if let Some(m) = cx.const_val(shared) {
                            let keep = crate::facts::known::low_mask(m.width(), u32::from(bits));
                            let active = crate::facts::known::bv_and(&m, &keep);
                            (u32::from(m.width().bits())
                                - crate::facts::known::leading_zeros(&active))
                                as u16
                        } else {
                            bits
                        }
                    }
                    OpCode::Or => {
                        if let Some(m) = cx.const_val(shared) {
                            let keep = crate::facts::known::low_mask(m.width(), u32::from(bits));
                            let active = crate::facts::known::bv_and(
                                &crate::facts::known::bv_not(&m),
                                &keep,
                            );
                            (u32::from(m.width().bits())
                                - crate::facts::known::leading_zeros(&active))
                                as u16
                        } else {
                            bits
                        }
                    }
                    OpCode::Xor => bits,
                    OpCode::Shl if is_lhs => {
                        if let Some(c) = cx.const_val(shared).and_then(|v| v.to_u64()) {
                            bits.saturating_sub(c.min(u64::from(bits)) as u16)
                        } else {
                            bits
                        }
                    }
                    OpCode::LShr if is_lhs => {
                        if let Some(c) = cx.const_val(shared).and_then(|v| v.to_u64()) {
                            bits.saturating_add(c.min(u64::from(u16::MAX)) as u16)
                                .min(cx.wid(next_a))
                        } else {
                            cx.wid(next_a)
                        }
                    }
                    _ => cx.wid(next_a),
                };
                (a, b) = (next_a, next_b);
            }
            _ => break,
        }
    }
    (a, b, bits)
}

/// `v == a` and `v + k != b` are complements if `a + k` is identically `b`:
/// adding the same `k` is a bijection even when it wraps or `k` depends on `v`.
/// Subtraction is bijective in either operand too. Only try the polynomial
/// check for a directly shared operand, at most once per Boolean node.
fn translated_complements(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<bool, Stop> {
    let node = cx.node(n);
    let (p, q) = (cx.node(node.a), cx.node(node.b));
    if !matches!(
        (p.op, q.op),
        (OpCode::Eq, OpCode::Ne) | (OpCode::Ne, OpCode::Eq)
    ) {
        return Ok(false);
    }
    for (plain, translated) in [(p, q), (q, p)] {
        for (side, target) in [(translated.a, translated.b), (translated.b, translated.a)] {
            let t = cx.node(side);
            let op = match t.op {
                OpCode::Add => BinOp::Add,
                OpCode::Sub => BinOp::Sub,
                _ => continue,
            };
            for (v, a) in [(plain.a, plain.b), (plain.b, plain.a)] {
                let (x, y) = if t.a == v {
                    (a, t.b)
                } else if t.b == v {
                    (t.a, a)
                } else {
                    continue;
                };
                if cx.is_const(v) {
                    continue;
                }
                let before = cx.len() as u32;
                let value = r.build(cx, |cx| cx.c_bin(op, x, y))?;
                let same = if value == target {
                    Ok(true)
                } else {
                    super::poly::equal(r, cx, value, target)
                };
                super::discard(r, cx, before);
                return same;
            }
        }
    }
    Ok(false)
}

/// A positive unsigned subtraction either borrows (x < y) or lowers the
/// dividend (x - y < x). When y is zero neither predicate holds.
fn subtraction_partition(cx: &Context, left: u32, right: u32, negated: bool) -> Option<u32> {
    let (a, b) = (cx.node(left), cx.node(right));
    let comparison = if negated { OpCode::Ule } else { OpCode::Ult };
    if a.op != comparison || b.op != comparison {
        return None;
    }
    for (order, decrease) in [(a, b), (b, a)] {
        let (x, y, delta, old) = if negated {
            (order.b, order.a, decrease.b, decrease.a)
        } else {
            (order.a, order.b, decrease.a, decrease.b)
        };
        let sub = cx.node(delta);
        if x == old && sub.op == OpCode::Sub && sub.a == x && sub.b == y {
            return Some(y);
        }
    }
    None
}

/// First input whose unsigned high product by `k` reaches `t`: ceil(t·2^W/k).
/// The caller has clipped the output interval, so 0 <= t < k and the answer fits.
fn high_product_cut(r: &mut Runner<'_, '_>, t: &BitVec, k: &BitVec) -> Result<BitVec, Stop> {
    let w = t.width();
    if t.is_zero() {
        return Ok(*t);
    }
    let limbs = u64::from(w.bits().div_ceil(64));
    if let Ok(double) = Width::new(w.bits() * 2) {
        r.meter.charge(Counter::PassWork, limbs * limbs)?;
        // (t·2^W - 1)/k + 1 needs only one division.
        let numerator = BitVec::concat(&dec(t), &BitVec::ones(w)).map_err(crate::Error::from)?;
        let divisor = k.zext(double).map_err(crate::Error::from)?;
        let q = BitVec::bin_unchecked(BinOp::UDiv, &numerator, &divisor);
        return Ok(inc(&q.trunc(w).map_err(crate::Error::from)?));
    }
    // Generate the W fractional bits of t/k when a double-width value would exceed
    // the largest BitVec. The subtraction also handles a carry out of 2·remainder.
    r.meter
        .charge(Counter::PassWork, u64::from(w.bits()) * limbs)?;
    let mut remainder = *t;
    let mut q = BitVec::zero(w);
    for _ in 0..w.bits() {
        q = add(&q, &q);
        let doubled = add(&remainder, &remainder);
        if remainder.msb() || ule(k, &doubled) {
            remainder = sub(&doubled, k);
            q = inc(&q);
        } else {
            remainder = doubled;
        }
    }
    Ok(if remainder.is_zero() { q } else { inc(&q) })
}

/// Pull a constant comparison through floor(x·k/2^W). Its attainable outputs
/// are [0,k-1] for k > 0. Signed order and inequality may give two intervals.
fn high_product_comparison(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    cmp: CmpOp,
) -> Result<Option<Step>, Stop> {
    let node = cx.node(n);
    let (p, c, product_first) = if cx.node(node.a).op == OpCode::UMulHi {
        (cx.node(node.a), cx.const_val(node.b), true)
    } else if cx.node(node.b).op == OpCode::UMulHi {
        (cx.node(node.b), cx.const_val(node.a), false)
    } else {
        return Ok(None);
    };
    let (Some(c), Some(k)) = (c, cx.const_val(p.b)) else {
        return Ok(None);
    };
    let w = k.width();
    let last = if k.is_zero() { k } else { dec(&k) };
    let outputs = intersect(
        &interval_of(cmp, &c, product_first),
        &vec![(BitVec::zero(w), last)],
    );
    let mut inputs = Set::new();
    for (lo, hi) in outputs {
        let first = high_product_cut(r, &lo, &k)?;
        let end = if hi == last {
            BitVec::ones(w)
        } else {
            dec(&high_product_cut(r, &inc(&hi), &k)?)
        };
        inputs.push((first, end));
    }
    let x = p.a;
    let before = cx.len() as u32;
    let Some(e) = emit_values(r, cx, x, &inputs, None)? else {
        return Ok(None);
    };
    // An interior interval may cost as many nodes as the original test. Its
    // subtraction replaces the multiplication and cannot recreate it.
    super::finish_with(
        r,
        cx,
        PassKind::Compares,
        n,
        e,
        before,
        &[x],
        Fin::FINAL,
        true,
    )
    .map(Some)
}

/// Remove the common fill above two widened words. A sign extension preserves
/// both orders. A zero extension preserves unsigned order and turns a signed
/// comparison into an unsigned one when both sides are zero extended.
fn extended_comparison(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    cmp: CmpOp,
) -> Result<Option<Step>, Stop> {
    let node = cx.node(n);
    let (a, b) = (cx.node(node.a), cx.node(node.b));
    if !matches!(a.op, OpCode::Sext | OpCode::Zext) || !matches!(b.op, OpCode::Sext | OpCode::Zext)
    {
        return Ok(None);
    }
    let before = cx.len() as u32;
    let e = if a.a == b.a && a.op != b.op {
        // Clear sign bit means equal. Otherwise the sign extension is
        // unsigned greater and signed less (relation 3), or 2 in reverse.
        let set = pred_set(cmp);
        let clear = set & 1 != 0;
        let negative = set & (1 << if a.op == OpCode::Sext { 3 } else { 2 }) != 0;
        if clear == negative {
            bool_const(r, cx, clear)?
        } else {
            r.build(cx, |cx| {
                let bit = cx.c_extract(a.a, cx.wid(a.a) - 1, 1)?;
                if clear {
                    cx.c_un(UnOp::Not, bit)
                } else {
                    Ok(bit)
                }
            })?
        }
    } else {
        // Mixed inputs need a zero above the unsigned word. Both sides
        // then sign-extend from this common width to the original width.
        let both_zero = a.op == OpCode::Zext && b.op == OpCode::Zext;
        let needed =
            |e: crate::expr::Node| cx.wid(e.a) + u16::from(!both_zero && e.op == OpCode::Zext);
        let width = needed(a).max(needed(b));
        if width == a.width {
            return Ok(None);
        }
        let cmp = match (both_zero, cmp) {
            (true, CmpOp::Slt) => CmpOp::Ult,
            (true, CmpOp::Sle) => CmpOp::Ule,
            _ => cmp,
        };
        r.build(cx, |cx| {
            let shrink = |cx: &mut Context, e: crate::expr::Node| {
                if e.op == OpCode::Sext {
                    cx.c_sext(e.a, width)
                } else {
                    cx.c_zext(e.a, width)
                }
            };
            let x = shrink(cx, a)?;
            let y = shrink(cx, b)?;
            cx.c_cmp(cmp, x, y)
        })?
    };
    // A cast can itself be another root. It has no extra incoming edge in
    // that case, so protect it explicitly when counting the nodes freed.
    let mut atoms = [a.a, b.a, 0, 0];
    let mut count = 2;
    let fin = if super::alone(r) || cx.is_const(e) {
        Fin::FINAL
    } else {
        super::refresh_opaque(r, cx)?;
        let live = &r.life.live;
        for id in [node.a, node.b] {
            if live.others.reach.contains(id) || live.opaque_reach.contains(id) {
                atoms[count] = id;
                count += 1;
            }
        }
        Fin::PROVISIONAL
    };
    // A mixed comparison can keep both casts, but its width strictly falls.
    super::finish_with(
        r,
        cx,
        PassKind::Compares,
        n,
        e,
        before,
        &atoms[..count],
        fin,
        true,
    )
    .map(Some)
}

/// Simplifies signed widening `sdiv` overflow checks in both pre- and post-narrowing forms:
/// 1. `q != sext<W_wide>(trunc<W>(q))` where `q = sdiv(sext<W_wide>(a:W_a), rhs)` (`2 <= W < W_wide`)
/// 2. `sdiv(sext<W_wide>(a:W), sext<W_wide>(b:W)) != sext<W_wide>(sdiv(a:W, b:W))` (`2 <= W < W_wide`)
///
/// - If `W_a < W`: `==` is always `true` (`!=` is `false`).
/// - If `W_a == W`: `!=` iff `(a == INT_MIN_W) & (b == -1)` (and `==` iff `(a != INT_MIN_W) | (b != -1)`),
///   where `b` strips `sext` from `rhs` if present.
///
/// Soundness at `b == 0`: in SMT-LIB / Bitwright, `sdiv(x, 0) = select(x <s 0, 1, -1)`, and both
/// `1` and `-1` fit in `W >= 2` signed bits (at `W == 1`, `+1` overflows signed 1-bit, so `W >= 2`
/// is required).
fn sdiv_sext_overflow(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    is_eq: bool,
) -> Result<Option<Step>, Stop> {
    let node = cx.node(n);
    // Returns `(a, b, w, wa)` for either operand order.
    let match_pair = |q_id: u32, ext_id: u32| -> Option<(u32, u32, u16, u16)> {
        let q = cx.node(q_id);
        let ext = cx.node(ext_id);
        if q.op != OpCode::SDiv || ext.op != OpCode::Sext {
            return None;
        }
        let inner = cx.node(ext.a);
        let w = inner.width;
        if w < 2 || q.width <= w {
            return None;
        }
        let lhs = cx.node(q.a);
        if lhs.op != OpCode::Sext {
            return None;
        }
        let a = lhs.a;
        let wa = cx.wid(a);
        if wa > w {
            return None;
        }
        let rhs_node = cx.node(q.b);
        let b = if rhs_node.op == OpCode::Sext {
            rhs_node.a
        } else {
            q.b
        };
        // Form 1: `sext<W_wide>(trunc<W>(q))`
        if inner.op == OpCode::Extract && inner.b == 0 && inner.a == q_id {
            return Some((a, b, w, wa));
        }
        // Form 2: `sext<W_wide>(sdiv(a:W, b:W))` where `q = sdiv(sext<W_wide>(a), sext<W_wide>(b))`
        if inner.op == OpCode::SDiv
            && wa == w
            && rhs_node.op == OpCode::Sext
            && inner.a == a
            && inner.b == b
        {
            return Some((a, b, w, wa));
        }
        None
    };
    let Some((a, b, w, wa)) = match_pair(node.a, node.b).or_else(|| match_pair(node.b, node.a))
    else {
        return Ok(None);
    };
    let before = cx.len() as u32;
    if wa < w {
        let c = bool_const(r, cx, is_eq)?;
        return finish(r, cx, PassKind::Compares, n, c, before, &[], Fin::FINAL).map(Some);
    }
    let e = r.build(cx, |cx| {
        let smin = cx.mk_const(&BitVec::smin(cx.width_of(a)))?;
        let neg1 = cx.mk_const(&BitVec::ones(cx.width_of(b)))?;
        if is_eq {
            let ca = cx.c_cmp(CmpOp::Ne, a, smin)?;
            let cb = cx.c_cmp(CmpOp::Ne, b, neg1)?;
            cx.c_bin(BinOp::Or, ca, cb)
        } else {
            let ca = cx.c_cmp(CmpOp::Eq, a, smin)?;
            let cb = cx.c_cmp(CmpOp::Eq, b, neg1)?;
            cx.c_bin(BinOp::And, ca, cb)
        }
    })?;
    let mut stops = vec![a, b];
    stops.retain(|&id| id < before && !cx.is_const(id));
    stops.sort_unstable();
    stops.dedup();
    finish(r, cx, PassKind::Compares, n, e, before, &stops, Fin::FINAL).map(Some)
}
/// The compares pass at `n`.
pub(super) fn step(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let node = cx.node(n);
    if matches!(node.op, OpCode::RotL | OpCode::RotR) {
        return lift_rotation_count(r, cx, n);
    }
    if let Some(value) = counts::parity(cx, n)
        && r.hooks.is_none_or(|h| h.fold_known(cx, cx.handle(n)))
    {
        let before = cx.len() as u32;
        let e = r.build(cx, |cx| {
            cx.mk_const(&BitVec::wrapping_from_u64(cx.width_of(n), value))
        })?;
        return finish_word(r, cx, n, e, before, &[], Fin::FINAL, false);
    }
    if node.width == 1
        && let Some(step) = byte_tests::reduce(r, cx, n)?
    {
        return Ok(step);
    }
    let mut cut_fin = if let Some(cmp) = node.op.as_cmp()
        && let Some(step) = high_product_comparison(r, cx, n, cmp)?
    {
        match step {
            Step::Normal(fin) => fin,
            done => return Ok(done),
        }
    } else {
        Fin::FINAL
    };
    if node.width == 1
        && let Some(step) = carry_chains::reduce(r, cx, n)?
    {
        match step {
            Step::Normal(fin) => cut_fin = cut_fin.and(fin),
            done => return Ok(done),
        }
    }
    if let Some(step) = zero_slices::reduce(r, cx, n)? {
        match step {
            Step::Normal(fin) => cut_fin = cut_fin.and(fin),
            done => return Ok(done),
        }
    }
    if let Some(step) = zero_slices::bounded_borrow(r, cx, n)? {
        match step {
            Step::Normal(fin) => cut_fin = cut_fin.and(fin),
            done => return Ok(done),
        }
    }
    if matches!(node.op, OpCode::Ctz | OpCode::Eq | OpCode::Ne)
        && cx.meta[n as usize].ops & super::super::dispatch::bit(OpCode::Ctz) != 0
        && let Some(step) = valuation::reduce(r, cx, n)?
    {
        match step {
            Step::Normal(fin) => cut_fin = cut_fin.and(fin.unchanged()),
            done => return Ok(done),
        }
    }
    let mut varies = false;
    if node.width == 1
        && matches!(node.op, OpCode::Eq | OpCode::Ne | OpCode::And | OpCode::Or)
        && let Some(step) = word::reduce(r, cx, n, &mut varies)?
    {
        match step {
            Step::Normal(fin) => cut_fin = cut_fin.and(fin.unchanged()),
            done => return Ok(done),
        }
    }
    if node.width == 1
        && matches!(
            node.op,
            OpCode::Eq | OpCode::Ne | OpCode::Xor | OpCode::And | OpCode::Or
        )
    {
        let before = cx.len() as u32;
        if let Some((e, atoms)) = super::linear_mba::reduce_predicate(r, cx, n, &mut cut_fin)? {
            match finish_word(r, cx, n, e, before, &atoms, Fin::FINAL, false)? {
                Step::Normal(fin) => cut_fin = cut_fin.and(fin.unchanged()),
                done => return Ok(done),
            }
        }
    }
    if let Some(step) = modular::reduce(r, cx, n)? {
        match step {
            Step::Normal(fin) => cut_fin = cut_fin.and(fin),
            done => return Ok(done),
        }
    }
    if let Some(step) = columns::reduce(r, cx, n)? {
        match step {
            Step::Normal(fin) => cut_fin = cut_fin.and(fin),
            done => return Ok(done),
        }
    }
    if node.width == 1
        && matches!(node.op, OpCode::And | OpCode::Or)
        && let Some(y) = subtraction_partition(cx, node.a, node.b, node.op == OpCode::And)
    {
        let before = cx.len() as u32;
        let zero = r.build(cx, |cx| cx.mk_const(&BitVec::zero(cx.width_of(y))))?;
        let op = if node.op == OpCode::And {
            CmpOp::Eq
        } else {
            CmpOp::Ne
        };
        let result = r.build(cx, |cx| cx.c_cmp(op, y, zero))?;
        return finish(
            r,
            cx,
            PassKind::Compares,
            n,
            result,
            before,
            &[y],
            Fin::FINAL,
        );
    }

    if matches!(node.op, OpCode::Eq | OpCode::Ne)
        && let Some((equal, vfin)) = super::relations::compare(r, cx, node.a, node.b)?
        && r.hooks.is_none_or(|h| h.fold_known(cx, cx.handle(n)))
    {
        let before = cx.len() as u32;
        let c = bool_const(r, cx, equal == (node.op == OpCode::Eq))?;
        return finish(r, cx, PassKind::Compares, n, c, before, &[], vfin);
    }
    if let Some(cmp) = node.op.as_cmp()
        && let Some(step) = extended_comparison(r, cx, n, cmp)?
    {
        match step {
            Step::Normal(fin) => cut_fin = cut_fin.and(fin),
            done => return Ok(done),
        }
    }
    if matches!(node.op, OpCode::Eq | OpCode::Ne)
        && let Some(step) = sdiv_sext_overflow(r, cx, n, node.op == OpCode::Eq)?
    {
        match step {
            Step::Normal(fin) => cut_fin = cut_fin.and(fin),
            done => return Ok(done),
        }
    }
    if node.op == OpCode::Select {
        let (c, t, f) = (node.a, node.b, node.c);
        // Canonicalize `select(a <=s b, 0, K) -> select(b <s a, K, 0)` (and `<=u`, `!=`),
        // placing zero in the `else` arm and `<`/`==` as the condition.
        if cx.const_val(t).is_some_and(|v| v.is_zero())
            && !cx.const_val(f).is_some_and(|v| v.is_zero())
        {
            let cn = cx.node(c);
            let neg_cmp = match cn.op {
                OpCode::Sle => Some((CmpOp::Slt, cn.b, cn.a)),
                OpCode::Ule => Some((CmpOp::Ult, cn.b, cn.a)),
                OpCode::Ne => Some((CmpOp::Eq, cn.a, cn.b)),
                _ => None,
            };
            if let Some((op2, x, y)) = neg_cmp {
                let before = cx.len() as u32;
                let c2 = r.build(cx, |cx| cx.c_cmp(op2, x, y))?;
                let e = r.build(cx, |cx| cx.c_select(c2, f, t))?;
                let mut stops = vec![x, y, f, t];
                stops.retain(|&id| id < before);
                stops.sort_unstable();
                stops.dedup();
                match super::finish_with(
                    r,
                    cx,
                    PassKind::Compares,
                    n,
                    e,
                    before,
                    &stops,
                    Fin::FINAL,
                    true,
                )? {
                    Step::Normal(_) => {}
                    step => return Ok(step),
                }
            }
        }
        // Canonicalize `select(x <=s -1, K, 0) -> select(x <s 0, K, 0)` (after `Info::Values`
        // pulls `sext(x) <s 0` into `x <=s -1`) so both forms unify on `select(x <s 0, K, 0)`.
        if cx.const_val(f).is_some_and(|v| v.is_zero())
            && !cx.const_val(t).is_some_and(|v| v.is_zero())
            && cx.node(c).op == OpCode::Sle
            && cx.const_val(cx.node(c).b).is_some_and(|v| v.is_ones())
        {
            let x = cx.node(c).a;
            let before = cx.len() as u32;
            let z = r.build(cx, |cx| cx.mk_const(&BitVec::zero(cx.width_of(x))))?;
            let c2 = r.build(cx, |cx| cx.c_cmp(CmpOp::Slt, x, z))?;
            let e = r.build(cx, |cx| cx.c_select(c2, t, f))?;
            let mut stops = vec![x, t, f, z];
            stops.retain(|&id| id < before);
            stops.sort_unstable();
            stops.dedup();
            match super::finish_with(
                r,
                cx,
                PassKind::Compares,
                n,
                e,
                before,
                &stops,
                Fin::FINAL,
                true,
            )? {
                Step::Normal(_) => {}
                step => return Ok(step),
            }
        }
        // Canonicalize `select(c, base + K, base) -> base + select(c, K, 0)` for non-leaf `base`
        // and constant `K` so factored and unfactored constant-offset select tables unify.
        if node.width <= 64 && !cx.is_const(f) && cx.meta[f as usize].tree >= 2 {
            let tn = cx.node(t);
            let k_id = if tn.op == OpCode::Add && tn.a == f && cx.is_const(tn.b) {
                Some(tn.b)
            } else if tn.op == OpCode::Add && tn.b == f && cx.is_const(tn.a) {
                Some(tn.a)
            } else {
                None
            };
            if let Some(k) = k_id {
                let before = cx.len() as u32;
                let zero = r.build(cx, |cx| cx.mk_const_u64(node.width, 0))?;
                let sel0 = r.build(cx, |cx| cx.c_select(c, k, zero))?;
                let e = r.build(cx, |cx| cx.c_bin(BinOp::Add, f, sel0))?;
                let mut stops = vec![c, f, k];
                if zero < before {
                    stops.push(zero);
                }
                stops.sort_unstable();
                stops.dedup();
                match super::finish_with(
                    r,
                    cx,
                    PassKind::Compares,
                    n,
                    e,
                    before,
                    &stops,
                    Fin::FINAL,
                    true,
                )? {
                    Step::Normal(_) => {}
                    step => return Ok(step),
                }
            }
        }
        // What `arms_read` declines contributes to the result (see the linear pass's `step`).
        let declined = match arms_read(r, cx, n)? {
            Some(Step::Normal(f)) => f,
            Some(step) => return Ok(step),
            None => Fin::FINAL,
        };
        let ord_fin = match order_step(r, cx, n)? {
            Step::Normal(f) => f.and(declined),
            step => return Ok(step),
        };
        if node.width != 1 {
            return Ok(Step::Normal(ord_fin));
        }
        cut_fin = cut_fin.and(ord_fin);
    }
    if node.width == 1 && node.op == OpCode::Extract {
        return masked_borrow_compare(r, cx, n);
    }
    if node.width != 1
        || !(boolean_op(node.op)
            || node.op == OpCode::Select
            || node.op.as_cmp().is_some()
            || float_cmp(node.op))
    {
        // A word-sized Ctz rewrite can lose on cost only because a sibling
        // keeps the difference alive. Retry it when the set of roots changes.
        return Ok(Step::Normal(cut_fin));
    }
    if matches!(node.op, OpCode::And | OpCode::Or)
        && r.hooks.is_none_or(|h| h.fold_known(cx, cx.handle(n)))
        && translated_complements(r, cx, n)?
    {
        let before = cx.len() as u32;
        let c = bool_const(r, cx, node.op == OpCode::Or)?;
        return finish(r, cx, PassKind::Compares, n, c, before, &[], Fin::FINAL);
    }
    if let Some((mc, fin)) = exhaustive_mask_cases(r, cx, n)? {
        let before = cx.len() as u32;
        let (e, atoms) = match mc {
            MaskCase::Expr(c) => (c, vec![c]),
            MaskCase::Const(b) => (bool_const(r, cx, b)?, Vec::new()),
            MaskCase::Bit { expr, bit, set } => {
                let e = r.build(cx, |cx| {
                    let b = cx.c_extract(expr, bit, 1)?;
                    if set { Ok(b) } else { cx.c_un(UnOp::Not, b) }
                })?;
                (e, vec![expr])
            }
        };
        return finish(r, cx, PassKind::Compares, n, e, before, &atoms, fin);
    }
    if r.hooks.is_none_or(|h| h.fold_known(cx, cx.handle(n)))
        && let Some(step) = small_support_pred(r, cx, n)?
    {
        match step {
            Step::Normal(_) => {}
            done => return Ok(done),
        }
    }
    // A test of one bit through a mask: `(x & 2^k) != 0` is bit k of x.
    if let Some((x, k, set)) = bit_test(cx, n) {
        let before = cx.len() as u32;
        let e = r.build(cx, |cx| {
            let b = cx.c_extract(x, k, 1)?;
            if set { Ok(b) } else { cx.c_un(UnOp::Not, b) }
        })?;
        return finish(r, cx, PassKind::Compares, n, e, before, &[x], Fin::FINAL);
    }
    if let Some((x, k, set, fin)) = sign_extend_sign_test(r, cx, n)? {
        let before = cx.len() as u32;
        let e = r.build(cx, |cx| {
            let b = cx.c_extract(x, k, 1)?;
            if set { Ok(b) } else { cx.c_un(UnOp::Not, b) }
        })?;
        return finish(r, cx, PassKind::Compares, n, e, before, &[x], fin);
    }
    if let Some((val, fin)) = signed_overflow_sign_test(r, cx, n)? {
        let before = cx.len() as u32;
        let e = r.build(cx, |cx| cx.mk_const_u64(1, u64::from(val)))?;
        return finish(r, cx, PassKind::Compares, n, e, before, &[], fin);
    }
    // Population-count boundary comparisons (`popcnt(x) == 0 -> x == 0`, `popcnt(x) != 0 ->
    // x != 0`, `popcnt(x) <=u 0 -> x == 0`, `0 <u popcnt(x) -> x != 0`, and all-ones counterparts
    // `popcnt(x) == W -> x == -1`, `popcnt(x) != W -> x != -1` across casts of `popcnt(x)`).
    if let Some(cmp) = node.op.as_cmp() {
        if !varies
            && r.hooks.is_none_or(|h| h.fold_known(cx, cx.handle(n)))
            && let Some(decided) = super::shuffle::decide_cmp_by_bits(r, cx, cmp, node.a, node.b)?
        {
            let before = cx.len() as u32;
            let c = bool_const(r, cx, decided)?;
            return finish(r, cx, PassKind::Compares, n, c, before, &[], Fin::FINAL);
        }
        let (pop_a, pop_b) = (counts::arg(cx, node.a), counts::arg(cx, node.b));
        if matches!(cmp, CmpOp::Eq | CmpOp::Ne)
            && pop_a.is_some() != pop_b.is_some()
            && let Some(step) = counts::balance(r, cx, n, cmp, pop_a, pop_b)?
        {
            match step {
                Step::Normal(fin) => cut_fin = cut_fin.and(fin.unchanged()),
                done => return Ok(done),
            }
        }
        if let (Some(x), Some(y)) = (pop_a, pop_b)
            && let Some(step) = counts::reduce(r, cx, n, cmp, x, y)?
        {
            match step {
                Step::Normal(fin) => cut_fin = cut_fin.and(fin.unchanged()),
                done => return Ok(done),
            }
        }
        let pop_cmp = if let (Some(x), Some(c)) = (pop_a, cx.const_val(node.b)) {
            Some((x, c, false))
        } else if let (Some(c), Some(x)) = (cx.const_val(node.a), pop_b) {
            Some((x, c, true))
        } else {
            None
        };
        if let Some((x, c, const_lhs)) = pop_cmp {
            let wx = cx.width_of(x);
            let wc = c.width();
            let is_zero = c.is_zero();
            let is_all_bits = (wc.bits() >= 10 || u32::from(wx.bits()) < (1u32 << wc.bits()))
                && c == BitVec::wrapping_from_u64(wc, u64::from(wx.bits()));
            let target = match (cmp, const_lhs) {
                (CmpOp::Eq, _) if is_zero => Some((CmpOp::Eq, BitVec::zero(wx))),
                (CmpOp::Ne, _) if is_zero => Some((CmpOp::Ne, BitVec::zero(wx))),
                (CmpOp::Ule, false) if is_zero => Some((CmpOp::Eq, BitVec::zero(wx))),
                (CmpOp::Ult, true) if is_zero => Some((CmpOp::Ne, BitVec::zero(wx))),
                (CmpOp::Eq, _) if is_all_bits => Some((CmpOp::Eq, BitVec::ones(wx))),
                (CmpOp::Ne, _) if is_all_bits => Some((CmpOp::Ne, BitVec::ones(wx))),
                (CmpOp::Ule, true) if is_all_bits => Some((CmpOp::Eq, BitVec::ones(wx))),
                (CmpOp::Ult, false) if is_all_bits => Some((CmpOp::Ne, BitVec::ones(wx))),
                _ => None,
            };
            if let Some((eq_op, target_bv)) = target {
                let before = cx.len() as u32;
                let e = r.build(cx, |cx| {
                    let kc = cx.mk_const(&target_bv)?;
                    cx.c_cmp(eq_op, x, kc)
                })?;
                let tie = cx.meta[n as usize].tree != u32::MAX
                    && cx.meta[e as usize].tree < cx.meta[n as usize].tree;
                match super::finish_with(
                    r,
                    cx,
                    PassKind::Compares,
                    n,
                    e,
                    before,
                    &[x],
                    Fin::FINAL,
                    tie,
                )? {
                    Step::Normal(_) => {}
                    done => return Ok(done),
                }
            }
        }
    }
    // Canonicalize complemented unsigned comparisons (`~X <u ~Y -> Y <u X`, `(C - U) <u ~Y ->
    // Y <u U + ~C`, and `<=u` counterparts), strictly shrinking by stripping `Not`.
    if matches!(node.op, OpCode::Ult | OpCode::Ule) && cx.wid(node.a) <= 64 {
        let cmp = if node.op == OpCode::Ult {
            CmpOp::Ult
        } else {
            CmpOp::Ule
        };
        #[derive(Clone, Copy)]
        enum CompSide {
            Plain(u32),
            Xor(u32, u32),
            AddConst(u32, BitVec),
        }
        let comp_of = |cx: &Context, id: u32| -> Option<CompSide> {
            let m = cx.node(id);
            if m.op == OpCode::Not {
                return Some(CompSide::Plain(m.a));
            }
            if m.op == OpCode::Xor {
                if cx.node(m.a).op == OpCode::Not {
                    return Some(CompSide::Xor(cx.node(m.a).a, m.b));
                }
                if cx.node(m.b).op == OpCode::Not {
                    return Some(CompSide::Xor(m.a, cx.node(m.b).a));
                }
            }
            if m.op == OpCode::Sub
                && let Some(c) = cx.const_val(m.a)
            {
                return Some(CompSide::AddConst(m.b, BitVec::un_unchecked(UnOp::Not, &c)));
            }
            if m.op == OpCode::Add
                && cx.node(m.a).op == OpCode::Neg
                && let Some(c) = cx.const_val(m.b)
            {
                return Some(CompSide::AddConst(
                    cx.node(m.a).a,
                    BitVec::un_unchecked(UnOp::Not, &c),
                ));
            }
            None
        };
        if let (Some(la), Some(rb)) = (comp_of(cx, node.a), comp_of(cx, node.b))
            && (!matches!(la, CompSide::AddConst(..)) || !matches!(rb, CompSide::AddConst(..)))
        {
            let before = cx.len() as u32;
            let mut stops = Vec::with_capacity(4);
            let build_side = |r: &mut Runner<'_, '_>,
                              cx: &mut Context,
                              side: CompSide,
                              stops: &mut Vec<u32>|
             -> Result<u32, Stop> {
                match side {
                    CompSide::Plain(x) => {
                        stops.push(x);
                        Ok(x)
                    }
                    CompSide::Xor(a, b) => {
                        stops.push(a);
                        stops.push(b);
                        r.build(cx, |cx| cx.c_bin(BinOp::Xor, a, b))
                    }
                    CompSide::AddConst(u, nc) => {
                        stops.push(u);
                        let kv = r.build(cx, |cx| cx.mk_const(&nc))?;
                        if kv < before {
                            stops.push(kv);
                        }
                        r.build(cx, |cx| cx.c_bin(BinOp::Add, u, kv))
                    }
                }
            };
            let new_lhs = build_side(r, cx, rb, &mut stops)?;
            let new_rhs = build_side(r, cx, la, &mut stops)?;
            let e = r.build(cx, |cx| cx.c_cmp(cmp, new_lhs, new_rhs))?;
            match finish(r, cx, PassKind::Compares, n, e, before, &stops, Fin::FINAL)? {
                Step::Normal(_) => {}
                step => return Ok(step),
            }
        }
    }
    let info = info_of(r, cx, n)?;
    let before = cx.len() as u32;
    let mut info_fin = Fin::FINAL;
    let (e, atoms) = match &info {
        Info::Pair(x, y, s) => (emit_pair(r, cx, *x, *y, *s)?, vec![*x, *y]),
        Info::Floats(x, y, f, s) => {
            let (em, ff) = emit_floats(r, cx, *x, *y, *f, *s)?;
            info_fin = ff;
            (em, vec![*x, *y])
        }
        // A set of values of `x`: emitted on the deepest term `x` is a function of where it
        // is one comparison with a constant (`sext(a) <s 5` is `a <s 5`, `zext(a) <u 5` is
        // `a <u 5`), else on `x` (`(x + 3) <u 10` stays: on `x` it is a range check). Decided
        // before anything is built: a candidate built and dropped would count as a use of
        // the nodes it shares with the chosen one.
        Info::Values(x, s, h) => {
            let (nodes, maps) = chain(cx, *x);
            let mut at = 0usize;
            let mut set = s.clone();
            let mut set_fin = Fin::FINAL;
            let mut best = u32::MAX;
            for k in 0..nodes.len() {
                let (t, tf) = if k == 0 {
                    (s.clone(), Fin::FINAL)
                } else {
                    match pull_with_facts(r, cx, &nodes, &maps, k, s)? {
                        Some(pair) => pair,
                        None => continue,
                    }
                };
                // Pulling a standalone comparison across `Map::High` (e.g. `extract<32, 32>(x) == 0`
                // -> `x <=u 0xffffffff`) widens a high-slice test into a full-width magnitude
                // comparator that reads dead low bits. Allow it on a standalone comparison only
                // when the pulled set collapses to a constant or a pure sign-bit test (`x <s 0` /
                // `0 <=s x`), while compound boolean joins (`&`/`|`/`^`/`select`) may freely use it.
                if k > 0
                    && node.op.as_cmp().is_some()
                    && maps[..k].iter().any(|m| matches!(m, Map::High(_)))
                {
                    let nw = cx.width_of(nodes[k]);
                    let is_sign_or_const = t.is_empty()
                        || (t.len() == 1
                            && ((t[0].0.is_zero() && t[0].1.is_ones())
                                || (t[0].0.is_zero() && t[0].1 == BitVec::smax(nw))
                                || (t[0].0 == BitVec::smin(nw) && t[0].1.is_ones())));
                    if !is_sign_or_const {
                        continue;
                    }
                }
                // The term, and one comparison with a constant (two nodes) or a range check
                // (a subtraction, two constants and the comparison).
                let term = match cx.dag_size(&[cx.handle(nodes[k])], 256) {
                    Ok(crate::expr::Bounded::Exact(n)) => n,
                    _ => continue,
                };
                let cost = term
                    + if simple_set(&t, cx.width_of(nodes[k])) {
                        2
                    } else {
                        4
                    };
                if cost < best {
                    (at, set, set_fin, best) = (k, t, tf, cost);
                }
            }
            info_fin = info_fin.and(set_fin);
            let hint = if at == 0 { *h } else { None };
            (emit_values(r, cx, nodes[at], &set, hint)?, vec![nodes[at]])
        }
        Info::Const(v) if boolean_op(node.op) => (Some(bool_const(r, cx, *v)?), Vec::new()),
        Info::Opaque
            if matches!(node.op, OpCode::And | OpCode::Or | OpCode::Xor) && cx.wid(n) == 1 =>
        {
            // Bridge BV `Info::Pair(x, y, s)` and IEEE `Info::Floats(x, y, f, t)` when facts
            // prove neither operand is NaN and signs/zeros align.
            let pair_and_float = match (
                r.compares.get(&node.a).cloned(),
                r.compares.get(&node.b).cloned(),
            ) {
                (Some(Info::Pair(x, y, s)), Some(Info::Floats(x2, y2, f, t)))
                | (Some(Info::Floats(x2, y2, f, t)), Some(Info::Pair(x, y, s)))
                    if x == x2 && y == y2 =>
                {
                    Some((x, y, f, s, t))
                }
                _ => None,
            };
            if let Some((x, y, f, s, t)) = pair_and_float {
                let (fx, fin_x) = super::facts(r, cx, x)?;
                let (fy, fin_y) = super::facts(r, cx, y)?;
                if let (Some(fx), Some(fy)) = (fx, fy) {
                    let ((nan_x, _, zero_x), rel_x) = cx.fp_may_be_at(x, f, &fx, r.assumptions);
                    let ((nan_y, _, zero_y), rel_y) = cx.fp_may_be_at(y, f, &fy, r.assumptions);
                    if !nan_x && !nan_y {
                        let both_nonneg =
                            !fx.known().maybe_one().msb() && !fy.known().maybe_one().msb();
                        let both_neg = fx.known().known_one().msb() && fy.known().known_one().msb();
                        let pf = if both_nonneg {
                            Some((s & 1) | (((s >> 1) & 1) << 1) | (((s >> 4) & 1) << 2))
                        } else if both_neg {
                            Some((s & 1) | (((s >> 4) & 1) << 1) | (((s >> 1) & 1) << 2))
                        } else if (!zero_x || !zero_y) && s == pred_set(CmpOp::Eq) {
                            Some(0b001)
                        } else if (!zero_x || !zero_y) && s == pred_set(CmpOp::Ne) {
                            Some(0b110)
                        } else {
                            None
                        };
                        if let Some(pf) = pf {
                            let tf = t & 0b111;
                            let combined = match node.op {
                                OpCode::And => pf & tf,
                                OpCode::Or => pf | tf,
                                _ => pf ^ tf,
                            } & 0b111;
                            let bridge_fin = fin_x
                                .and(fin_y)
                                .and(Fin::relying(rel_x))
                                .and(Fin::relying(rel_y));
                            let (em, ff) = emit_floats(r, cx, x, y, f, combined)?;
                            info_fin = bridge_fin.and(ff);
                            (em, vec![x, y])
                        } else {
                            (None, Vec::new())
                        }
                    } else {
                        (None, Vec::new())
                    }
                } else {
                    (None, Vec::new())
                }
            } else {
                (None, Vec::new())
            }
        }
        _ => (None, Vec::new()),
    };
    let e = match e {
        Some(e) if e != n => e,
        _ => {
            // Fallback when `Info::Values` skipped `sext(x)` because `dag_size(x) > 256`:
            // strip `sext` in signed/equality tests against `0`.
            if let Some(cmp) = node.op.as_cmp()
                && matches!(cmp, CmpOp::Slt | CmpOp::Sle | CmpOp::Eq | CmpOp::Ne)
            {
                let sext_zero = if cx.node(node.a).op == OpCode::Sext
                    && cx.const_val(node.b).is_some_and(|v| v.is_zero())
                {
                    Some((cx.node(node.a).a, true))
                } else if cx.node(node.b).op == OpCode::Sext
                    && cx.const_val(node.a).is_some_and(|v| v.is_zero())
                {
                    Some((cx.node(node.b).a, false))
                } else {
                    None
                };
                if let Some((x, x_lhs)) = sext_zero {
                    let before = cx.len() as u32;
                    let nw = cx.width_of(x);
                    let z = r.build(cx, |cx| cx.mk_const(&BitVec::zero(nw)))?;
                    let e2 = r.build(cx, |cx| {
                        if x_lhs {
                            cx.c_cmp(cmp, x, z)
                        } else {
                            cx.c_cmp(cmp, z, x)
                        }
                    })?;
                    let mut stops = vec![x];
                    if z < before {
                        stops.push(z);
                    }
                    match super::finish_with(
                        r,
                        cx,
                        PassKind::Compares,
                        n,
                        e2,
                        before,
                        &stops,
                        Fin::FINAL,
                        true,
                    )? {
                        Step::Normal(_) => {}
                        step => return Ok(step),
                    }
                }
            }
            // Multi-term unsigned carry cancellation:
            // `(B + R) <u B => ~B <u R`, `B <=u (B + R) => R <=u ~B`,
            // `B <u (B + R) => B <u -R`, and `(B + R) <=u B => -R <=u B`
            // when `B`'s additive leaves are a sub-multiset of `B + R`.
            if matches!(node.op, OpCode::Ult | OpCode::Ule) {
                let collect_add = |cx: &Context, root: u32| -> Option<Vec<u32>> {
                    let mut out = Vec::with_capacity(8);
                    let mut st = vec![root];
                    while let Some(cur) = st.pop() {
                        if out.len() + st.len() > 16 {
                            return None;
                        }
                        let cn = cx.node(cur);
                        if cn.op == OpCode::Add {
                            st.push(cn.b);
                            st.push(cn.a);
                        } else {
                            out.push(cur);
                        }
                    }
                    Some(out)
                };
                for (sum_id, sub_id, sum_is_lhs) in
                    [(node.a, node.b, true), (node.b, node.a, false)]
                {
                    if cx.node(sum_id).op != OpCode::Add {
                        continue;
                    }
                    if let (Some(mut s_leaves), Some(b_leaves)) =
                        (collect_add(cx, sum_id), collect_add(cx, sub_id))
                        && b_leaves.len() < s_leaves.len()
                        && (b_leaves.len() >= 2 || s_leaves.len() >= 3)
                    {
                        let mut matched_all = true;
                        for &bl in &b_leaves {
                            if let Some(pos) = s_leaves.iter().position(|&x| x == bl) {
                                s_leaves.remove(pos);
                            } else {
                                matched_all = false;
                                break;
                            }
                        }
                        if matched_all && !s_leaves.is_empty() {
                            s_leaves.sort_by(|&a, &b| cx.order(a, b));
                            let before = cx.len() as u32;
                            let mut rem = s_leaves[0];
                            for &t in &s_leaves[1..] {
                                rem = r.build(cx, |cx| cx.c_bin(BinOp::Add, rem, t))?;
                            }
                            let is_ult = node.op == OpCode::Ult;
                            let e2 = if (is_ult && sum_is_lhs) || (!is_ult && !sum_is_lhs) {
                                // `(B + R) <u B => ~B <u R` and `B <=u (B + R) => R <=u ~B`
                                let not_b = r.build(cx, |cx| cx.c_un(UnOp::Not, sub_id))?;
                                r.build(cx, |cx| {
                                    if is_ult {
                                        cx.c_cmp(CmpOp::Ult, not_b, rem)
                                    } else {
                                        cx.c_cmp(CmpOp::Ule, rem, not_b)
                                    }
                                })?
                            } else {
                                // `B <u (B + R) => B <u -R` and `(B + R) <=u B => -R <=u B`
                                let neg_r = r.build(cx, |cx| cx.c_un(UnOp::Neg, rem))?;
                                r.build(cx, |cx| {
                                    if is_ult {
                                        cx.c_cmp(CmpOp::Ult, sub_id, neg_r)
                                    } else {
                                        cx.c_cmp(CmpOp::Ule, neg_r, sub_id)
                                    }
                                })?
                            };
                            let mut stops = s_leaves;
                            if !stops.contains(&sub_id) {
                                stops.push(sub_id);
                            }
                            match super::finish_with(
                                r,
                                cx,
                                PassKind::Compares,
                                n,
                                e2,
                                before,
                                &stops,
                                Fin::FINAL,
                                true,
                            )? {
                                Step::Normal(_) => {}
                                step => return Ok(step),
                            }
                        }
                    }
                }
            }
            // `(A * select(c, 0, k)) ==/!= (B * select(c, 0, k))` (or `select(c, k, 0)`):
            // hoist the zero-annihilating `select` factor out of `Eq`/`Ne` into `select(c, ...)`
            // so `arms_read` can specialize `c` inside `A` and `B`.
            if matches!(node.op, OpCode::Eq | OpCode::Ne)
                && cx.wid(node.a) > 1
                && let Some((sel_id, xa, xb)) = common_product_factor(cx, node.a, node.b)
                && cx.node(sel_id).op == OpCode::Select
            {
                let sn = cx.node(sel_id);
                let zero_arm = if cx.const_val(sn.b).is_some_and(|v| v.is_zero()) {
                    Some((true, sn.c))
                } else if cx.const_val(sn.c).is_some_and(|v| v.is_zero()) {
                    Some((false, sn.b))
                } else {
                    None
                };
                if let Some((true_is_zero, k_other)) = zero_arm {
                    let is_eq = node.op == OpCode::Eq;
                    let cmp_op = if is_eq { CmpOp::Eq } else { CmpOp::Ne };
                    let before = cx.len() as u32;
                    let zero_val = bool_const(r, cx, is_eq)?;
                    let e_sel = r.build(cx, |cx| {
                        let ma = cx.c_bin(BinOp::Mul, xa, k_other)?;
                        let mb = cx.c_bin(BinOp::Mul, xb, k_other)?;
                        let cmp = cx.c_cmp(cmp_op, ma, mb)?;
                        if true_is_zero {
                            cx.c_select(sn.a, zero_val, cmp)
                        } else {
                            cx.c_select(sn.a, cmp, zero_val)
                        }
                    })?;
                    let mut stops = Vec::with_capacity(4);
                    for id in [sn.a, xa, xb, k_other] {
                        if id < before && !cx.is_const(id) && !stops.contains(&id) {
                            stops.push(id);
                        }
                    }
                    match super::finish_with(
                        r,
                        cx,
                        PassKind::Compares,
                        n,
                        e_sel,
                        before,
                        &stops,
                        Fin::FINAL,
                        true,
                    )? {
                        Step::Normal(_) => {}
                        step => return Ok(step),
                    }
                }
            }
            if !varies && matches!(node.op, OpCode::Eq | OpCode::Ne) {
                if cx.wid(node.a) > 1
                    && let Some(equal) = super::poly::compare(r, cx, node.a, node.b)?
                {
                    let before = cx.len() as u32;
                    let c = bool_const(r, cx, equal == (node.op == OpCode::Eq))?;
                    return finish(r, cx, PassKind::Compares, n, c, before, &[], Fin::FINAL);
                }
                if cx.wid(node.a) > 1
                    && let (Some(same), fin) = super::bitwise::equal(r, cx, node.a, node.b)?
                {
                    let before = cx.len() as u32;
                    let c = bool_const(r, cx, same == (node.op == OpCode::Eq))?;
                    return finish(r, cx, PassKind::Compares, n, c, before, &[], fin);
                }
                if let Some(same) = super::gf2::equal(r, cx, node.a, node.b)? {
                    let before = cx.len() as u32;
                    let c = bool_const(r, cx, same == (node.op == OpCode::Eq))?;
                    return finish(r, cx, PassKind::Compares, n, c, before, &[], Fin::FINAL);
                }
                if cx.wid(node.a) > 1 && super::linear_mba::equal(r, cx, node.a, node.b)? {
                    let before = cx.len() as u32;
                    let c = bool_const(r, cx, node.op == OpCode::Eq)?;
                    return finish(r, cx, PassKind::Compares, n, c, before, &[], Fin::FINAL);
                }
                if cx.wid(node.a) > 1
                    && r.hooks.is_none_or(|h| h.fold_known(cx, cx.handle(n)))
                    && let Some(wfin) =
                        super::words::prove_equal(r, cx, node.a, node.b, cx.wid(node.a))?
                {
                    let before = cx.len() as u32;
                    let c = bool_const(r, cx, node.op == OpCode::Eq)?;
                    return finish(r, cx, PassKind::Compares, n, c, before, &[], wfin);
                }
            }
            if matches!(node.op, OpCode::Eq | OpCode::Ne)
                && cx.wid(node.a) > 1
                && !cx.is_const(node.a)
                && !cx.is_const(node.b)
                && (matches!(
                    cx.node(node.a).op,
                    OpCode::Add | OpCode::Sub | OpCode::Neg | OpCode::Mul
                ) || matches!(
                    cx.node(node.b).op,
                    OpCode::Add | OpCode::Sub | OpCode::Neg | OpCode::Mul
                ))
            {
                let fa = super::linear::form_of(r, cx, node.a)?;
                let fb = super::linear::form_of(r, cx, node.b)?;
                let (ka, ta, fin_a) = super::forms::Parts::parts(&fa);
                let (kb, tb, fin_b) = super::forms::Parts::parts(&fb);
                let shares_atom = !ta.is_empty()
                    && !tb.is_empty()
                    && ta
                        .iter()
                        .any(|&(a, _)| tb.binary_search_by_key(&a, |t| t.0).is_ok());
                if shares_atom {
                    let mut merged = ta.to_vec();
                    for &(b_id, b_k) in tb {
                        let neg_bk = BitVec::un_unchecked(UnOp::Neg, &b_k);
                        match merged.binary_search_by_key(&b_id, |t| t.0) {
                            Ok(pos) => {
                                merged[pos].1 =
                                    BitVec::bin_unchecked(BinOp::Add, &merged[pos].1, &neg_bk);
                            }
                            Err(pos) => merged.insert(pos, (b_id, neg_bk)),
                        }
                    }
                    merged.retain(|(_, k)| !k.is_zero());
                    let stops: Vec<u32> = merged.iter().map(|&(a, _)| a).collect();
                    let dk = BitVec::bin_unchecked(BinOp::Sub, ka, kb);
                    let df_fin = fin_a.and(fin_b);
                    let df: super::linear::Form =
                        super::forms::Parts::from_parts(dk, merged, df_fin);
                    let before = cx.len() as u32;
                    let d_node = super::linear::emit(r, cx, &df)?;
                    let z_node = r.build(cx, |cx| cx.mk_const(&BitVec::zero(dk.width())))?;
                    let cmp_op = if node.op == OpCode::Eq {
                        CmpOp::Eq
                    } else {
                        CmpOp::Ne
                    };
                    let e_cmp = r.build(cx, |cx| cx.c_cmp(cmp_op, d_node, z_node))?;
                    match finish(r, cx, PassKind::Compares, n, e_cmp, before, &stops, df_fin)? {
                        Step::Normal(_) => {}
                        step => return Ok(step),
                    }
                }
            }
            if !varies && matches!(node.op, OpCode::Eq | OpCode::Ne) {
                let (pa, pb, bits) = peel_congruence(cx, node.a, node.b);
                let mut fin = Fin::FINAL;
                let mut proved = pa == pb || bits == 0;
                if !proved && (pa != node.a || pb != node.b) && bits > 1 {
                    proved = super::poly::equal_mod(r, cx, pa, pb, bits)?;
                    if !proved && bits == cx.wid(pa) {
                        if let (Some(true), f) = super::bitwise::equal(r, cx, pa, pb)? {
                            proved = true;
                            fin = f;
                        }
                        if !proved {
                            proved = super::linear_mba::equal(r, cx, pa, pb)?;
                        }
                    }
                    if !proved
                        && r.hooks.is_none_or(|h| h.fold_known(cx, cx.handle(n)))
                        && let Some(wfin) = super::words::prove_equal(r, cx, pa, pb, bits)?
                    {
                        proved = true;
                        fin = wfin;
                    }
                }
                #[cfg(feature = "mba")]
                if !proved {
                    if bits == 1 {
                        proved = super::mba::equal_lanes(r, cx, pa, pb, 1)?;
                    } else {
                        proved = super::mba::equal_sums(r, cx, pa, pb, bits)?;
                    }
                }
                // Binary congruence fallback: if `pa` and `pb` share a binary opcode at full width
                // and both operand pairs are independently provably equal (e.g. `(A1 | B1) == (A2 | B2)`
                // where neither half is syntactically identical yet), then `pa == pb`.
                if !proved && bits == cx.wid(pa) {
                    let (nx, ny) = (cx.node(pa), cx.node(pb));
                    if nx.op == ny.op
                        && matches!(
                            nx.op,
                            OpCode::Or
                                | OpCode::And
                                | OpCode::Xor
                                | OpCode::Add
                                | OpCode::Sub
                                | OpCode::Mul
                        )
                        && cx.wid(nx.a) == cx.wid(ny.a)
                    {
                        let pair_eq = |r: &mut Runner<'_, '_>,
                                       cx: &mut Context,
                                       x: u32,
                                       y: u32|
                         -> Result<(bool, Fin), Stop> {
                            if x == y {
                                return Ok((true, Fin::FINAL));
                            }
                            let (qa, qb, qbits) = peel_congruence(cx, x, y);
                            if qa == qb || qbits == 0 {
                                return Ok((true, Fin::FINAL));
                            }
                            if qbits > 1 && super::poly::equal_mod(r, cx, qa, qb, qbits)? {
                                return Ok((true, Fin::FINAL));
                            }
                            if qbits == cx.wid(qa) {
                                if let (Some(true), f) = super::bitwise::equal(r, cx, qa, qb)? {
                                    return Ok((true, f));
                                }
                                if super::linear_mba::equal(r, cx, qa, qb)? {
                                    return Ok((true, Fin::FINAL));
                                }
                            }
                            #[cfg(feature = "mba")]
                            if qbits <= 64 && super::mba::equal_lanes(r, cx, qa, qb, qbits)? {
                                return Ok((true, Fin::FINAL));
                            }
                            Ok((false, Fin::FINAL))
                        };
                        let comm = nx.op.as_bin().is_some_and(BinOp::is_commutative);
                        let (eq_aa, f1) = pair_eq(r, cx, nx.a, ny.a)?;
                        if eq_aa {
                            let (eq_bb, f2) = pair_eq(r, cx, nx.b, ny.b)?;
                            if eq_bb {
                                proved = true;
                                fin = fin.and(f1).and(f2);
                            }
                        } else if comm {
                            let (eq_ab, f1) = pair_eq(r, cx, nx.a, ny.b)?;
                            if eq_ab {
                                let (eq_ba, f2) = pair_eq(r, cx, nx.b, ny.a)?;
                                if eq_ba {
                                    proved = true;
                                    fin = fin.and(f1).and(f2);
                                }
                            }
                        }
                    }
                }
                if proved {
                    let before = cx.len() as u32;
                    let c = bool_const(r, cx, node.op == OpCode::Eq)?;
                    return finish(r, cx, PassKind::Compares, n, c, before, &[], fin);
                }
            }
            if matches!(node.op, OpCode::Eq | OpCode::Ne) {
                // Partial-arm `select` congruence: `select(c, X, A) == select(c, X, B)` is
                // `c | (A == B)` (and `select(c, A, X) == select(c, B, X)` is `!c | (A == B)`),
                // dropping a `select` node and exposing `A == B` directly.
                let (la, rb) = (cx.node(node.a), cx.node(node.b));
                if la.op == OpCode::Select && rb.op == OpCode::Select && la.a == rb.a {
                    let shared_arm = if la.b == rb.b {
                        Some((la.a, false, la.c, rb.c))
                    } else if la.c == rb.c {
                        Some((la.a, true, la.b, rb.b))
                    } else {
                        None
                    };
                    if let Some((cond, neg_cond, arm_a, arm_b)) = shared_arm {
                        let before = cx.len() as u32;
                        let is_eq = node.op == OpCode::Eq;
                        let cmp_op = if is_eq { CmpOp::Eq } else { CmpOp::Ne };
                        let inner_cmp = r.build(cx, |cx| cx.c_cmp(cmp_op, arm_a, arm_b))?;
                        let e = if is_eq {
                            let guard = if neg_cond {
                                r.build(cx, |cx| cx.c_un(UnOp::Not, cond))?
                            } else {
                                cond
                            };
                            r.build(cx, |cx| cx.c_bin(BinOp::Or, guard, inner_cmp))?
                        } else {
                            let guard = if neg_cond {
                                cond
                            } else {
                                r.build(cx, |cx| cx.c_un(UnOp::Not, cond))?
                            };
                            r.build(cx, |cx| cx.c_bin(BinOp::And, guard, inner_cmp))?
                        };
                        let mut stops = vec![cond, arm_a, arm_b];
                        stops.sort_unstable();
                        stops.dedup();
                        match finish(r, cx, PassKind::Compares, n, e, before, &stops, Fin::FINAL)? {
                            Step::Normal(_) => {}
                            step => return Ok(step),
                        }
                    }
                }
                // Aligned `select` comparison push-through:
                // `cmp(select(c, a1, a0), select(c, b1, b0)) -> select(c, cmp(a1, b1), cmp(a0, b0))`.
                if let Some(cmp_op) = node.op.as_cmp()
                    && la.op == OpCode::Select
                    && rb.op == OpCode::Select
                    && let Some(flipped) = cond_rel_cmp(cx, la.a, rb.a)
                {
                    let (cond, a1, a0) = (la.a, la.b, la.c);
                    let (b1, b0) = if flipped { (rb.c, rb.b) } else { (rb.b, rb.c) };
                    let before = cx.len() as u32;
                    let t_cmp = r.build(cx, |cx| cx.c_cmp(cmp_op, a1, b1))?;
                    let f_cmp = r.build(cx, |cx| cx.c_cmp(cmp_op, a0, b0))?;
                    let e = r.build(cx, |cx| cx.c_select(cond, t_cmp, f_cmp))?;
                    let exposes_const = cx.wid(node.a) > 1
                        && (cx.is_const(t_cmp)
                            || cx.is_const(f_cmp)
                            || cx.is_const(a1)
                            || cx.is_const(b1)
                            || cx.is_const(a0)
                            || cx.is_const(b0));
                    let mut stops = vec![cond, a1, a0, b1, b0];
                    stops.retain(|&id| id < before && !cx.is_const(id));
                    stops.sort_unstable();
                    stops.dedup();
                    match super::finish_with(
                        r,
                        cx,
                        PassKind::Compares,
                        n,
                        e,
                        before,
                        &stops,
                        Fin::FINAL,
                        exposes_const,
                    )? {
                        Step::Normal(_) => {}
                        step => return Ok(step),
                    }
                }
                // Single-side `select` equality: `select(c, X, A) == X` is `c | (A == X)` and
                // `select(c, A, X) == X` is `!c | (A == X)` (and `!=` is `!c & (A != X)` /
                // `c & (A != X)`), dropping the wide mux and exposing the active branch condition.
                let one_side = if la.op == OpCode::Select {
                    if la.b == node.b {
                        Some((la.a, false, la.c, node.b))
                    } else if la.c == node.b {
                        Some((la.a, true, la.b, node.b))
                    } else {
                        None
                    }
                } else if rb.op == OpCode::Select {
                    if rb.b == node.a {
                        Some((rb.a, false, rb.c, node.a))
                    } else if rb.c == node.a {
                        Some((rb.a, true, rb.b, node.a))
                    } else {
                        None
                    }
                } else {
                    None
                };
                if let Some((cond, neg_cond, other_arm, target)) = one_side {
                    let before = cx.len() as u32;
                    let is_eq = node.op == OpCode::Eq;
                    let cmp_op = if is_eq { CmpOp::Eq } else { CmpOp::Ne };
                    let inner_cmp = r.build(cx, |cx| cx.c_cmp(cmp_op, other_arm, target))?;
                    let e = if is_eq {
                        let guard = if neg_cond {
                            r.build(cx, |cx| cx.c_un(UnOp::Not, cond))?
                        } else {
                            cond
                        };
                        r.build(cx, |cx| cx.c_bin(BinOp::Or, guard, inner_cmp))?
                    } else {
                        let guard = if neg_cond {
                            cond
                        } else {
                            r.build(cx, |cx| cx.c_un(UnOp::Not, cond))?
                        };
                        r.build(cx, |cx| cx.c_bin(BinOp::And, guard, inner_cmp))?
                    };
                    let mut stops = vec![cond, other_arm, target];
                    stops.sort_unstable();
                    stops.dedup();
                    match super::finish_with(
                        r,
                        cx,
                        PassKind::Compares,
                        n,
                        e,
                        before,
                        &stops,
                        Fin::FINAL,
                        true,
                    )? {
                        Step::Normal(_) => {}
                        step => return Ok(step),
                    }
                }
            }
            let mut spec_fin = cut_fin;
            if matches!(node.op, OpCode::And | OpCode::Or)
                && cx.wid(n) == 1
                && !r.bool_spec_none.contains_key(&n)
                && (cx.meta[n as usize].tree <= 256
                    || matches!(
                        cx.dag_size(&[cx.handle(n)], 256).map_err(Stop::Error)?,
                        crate::expr::Bounded::Exact(_)
                    ))
                && r.hooks.is_none_or(|h| h.fold_known(cx, cx.handle(n)))
            {
                let before = cx.len() as u32;
                if let Some(e_spec) =
                    r.build(cx, |cx| super::context::specialize_bool_bin(cx, n))?
                    && e_spec != n
                {
                    let stops = stops_below(cx, n, e_spec);
                    let tie = cx.meta[n as usize].tree != u32::MAX
                        && cx.meta[e_spec as usize].tree < cx.meta[n as usize].tree;
                    match super::finish_with(
                        r,
                        cx,
                        PassKind::Compares,
                        n,
                        e_spec,
                        before,
                        &stops,
                        Fin::FINAL,
                        tie,
                    )? {
                        Step::Normal(df) => spec_fin = spec_fin.and(df),
                        step => return Ok(step),
                    }
                } else {
                    r.bool_spec_none.insert(n, ());
                    super::discard(r, cx, before);
                }
            }
            #[cfg(feature = "mba")]
            if matches!(node.op, OpCode::Eq | OpCode::Ne | OpCode::And | OpCode::Or)
                && cx.wid(n) == 1
            {
                let before = cx.len() as u32;
                if let Some(e) = super::mba::bit_table_reduce(r, cx, n)?
                    && e != n
                {
                    let stops = stops_below(cx, n, e);
                    return finish(r, cx, PassKind::Compares, n, e, before, &stops, spec_fin);
                }
            }
            // Aligned `select` comparison push-through for ordering comparisons (`Ult`/`Ule`/`Slt`/`Sle`).
            if let Some(cmp_op) = node.op.as_cmp()
                && !matches!(cmp_op, CmpOp::Eq | CmpOp::Ne)
            {
                let (la, rb) = (cx.node(node.a), cx.node(node.b));
                if la.op == OpCode::Select
                    && rb.op == OpCode::Select
                    && let Some(flipped) = cond_rel_cmp(cx, la.a, rb.a)
                {
                    let (cond, a1, a0) = (la.a, la.b, la.c);
                    let (b1, b0) = if flipped { (rb.c, rb.b) } else { (rb.b, rb.c) };
                    let before = cx.len() as u32;
                    let t_cmp = r.build(cx, |cx| cx.c_cmp(cmp_op, a1, b1))?;
                    let f_cmp = r.build(cx, |cx| cx.c_cmp(cmp_op, a0, b0))?;
                    let e = r.build(cx, |cx| cx.c_select(cond, t_cmp, f_cmp))?;
                    let exposes_const = cx.wid(node.a) > 1
                        && (cx.is_const(t_cmp)
                            || cx.is_const(f_cmp)
                            || cx.is_const(a1)
                            || cx.is_const(b1)
                            || cx.is_const(a0)
                            || cx.is_const(b0));
                    let mut stops = vec![cond, a1, a0, b1, b0];
                    stops.retain(|&id| id < before && !cx.is_const(id));
                    stops.sort_unstable();
                    stops.dedup();
                    match super::finish_with(
                        r,
                        cx,
                        PassKind::Compares,
                        n,
                        e,
                        before,
                        &stops,
                        Fin::FINAL,
                        exposes_const,
                    )? {
                        Step::Normal(df) => spec_fin = spec_fin.and(df),
                        step => return Ok(step),
                    }
                }
            }
            match bool_cone_reduce(r, cx, n)? {
                Step::Normal(f) => spec_fin = spec_fin.and(f),
                step => return Ok(step),
            }
            if let Some(step) = recover_signed_flags(r, cx, n)? {
                return Ok(step);
            }
            if let Some(step) = coalesce_bit_slices(r, cx, n)? {
                return Ok(step);
            }
            if let Some(step) = packed_zero_or(r, cx, n)? {
                return Ok(step);
            }
            if !varies && let Some(b) = residue_decide(r, cx, n)? {
                let before = cx.len() as u32;
                let c = bool_const(r, cx, b)?;
                return finish(r, cx, PassKind::Compares, n, c, before, &[], Fin::FINAL);
            }
            if !varies && let Some(b) = super::predicate::decide(r, cx, n)? {
                let before = cx.len() as u32;
                let c = bool_const(r, cx, b)?;
                return finish(r, cx, PassKind::Compares, n, c, before, &[], Fin::FINAL);
            }
            if let Some(rec) = super::predicate::recover(r, cx, n)? {
                match rec {
                    super::predicate::LowBitRecovery::Const(b) => {
                        let before = cx.len() as u32;
                        let c = bool_const(r, cx, b)?;
                        return finish(r, cx, PassKind::Compares, n, c, before, &[], Fin::FINAL);
                    }
                    super::predicate::LowBitRecovery::Window {
                        leaf,
                        lo,
                        width,
                        truth,
                    } => {
                        let before = cx.len() as u32;
                        let t = r.build(cx, |cx| cx.c_extract(leaf, lo, width))?;
                        let e = if width == 1 {
                            // One residue of two is true (the other, or it would be constant, is not).
                            Some(if truth[1] {
                                t
                            } else {
                                r.build(cx, |cx| cx.c_un(UnOp::Not, t))?
                            })
                        } else {
                            emit_values(r, cx, t, &residue_set(&truth, cx.width_of(t)), None)?
                        };
                        if let Some(e) = e {
                            return finish(
                                r,
                                cx,
                                PassKind::Compares,
                                n,
                                e,
                                before,
                                &[leaf],
                                spec_fin,
                            );
                        }
                        super::discard(r, cx, before);
                    }
                }
            }
            match narrow_masked_compare(r, cx, n)? {
                Step::Normal(f) => spec_fin = spec_fin.and(f),
                step => return Ok(step),
            }
            match masked_borrow_compare(r, cx, n)? {
                Step::Normal(f) => spec_fin = spec_fin.and(f),
                step => return Ok(step),
            }
            match lex_limb_compare(r, cx, n)? {
                Step::Normal(f) => spec_fin = spec_fin.and(f),
                step => return Ok(step),
            }
            match super::intervals::step(r, cx, n)? {
                Step::Normal(iv_fin) => {
                    spec_fin = spec_fin.and(iv_fin);
                }
                step => return Ok(step),
            }
            return Ok(match order_step(r, cx, n)? {
                Step::Normal(f) => Step::Normal(f.and(spec_fin)),
                step => step,
            });
        }
    };
    match &info {
        Info::Pair(x, y, s) => r.explain_with(|| crate::engine::Explanation::Relations {
            x: cx.handle(*x),
            y: cx.handle(*y),
            set: *s,
        }),
        Info::Values(x, s, _) => r.explain_with(|| crate::engine::Explanation::Intervals {
            x: cx.handle(*x),
            set: s.clone(),
        }),
        _ => {}
    }
    let step = finish(
        r,
        cx,
        PassKind::Compares,
        n,
        e,
        before,
        &atoms,
        info_fin.and(cut_fin),
    )?;
    let Step::Normal(mut fin) = step else {
        return Ok(step);
    };
    match narrow_masked_compare(r, cx, n)? {
        Step::Normal(f) => fin = fin.and(f),
        to => return Ok(to),
    }
    match masked_borrow_compare(r, cx, n)? {
        Step::Normal(f) => fin = fin.and(f),
        to => return Ok(to),
    }
    if let Some(step) = recover_signed_flags(r, cx, n)? {
        return Ok(match step {
            Step::Normal(f) => Step::Normal(f.and(fin)),
            to => to,
        });
    }
    // Not smaller (`0 <=s x·x` as `x·x <=u smax`): residues may still show it constant.
    if !varies && let Some(b) = super::predicate::decide(r, cx, n)? {
        let before = cx.len() as u32;
        let c = bool_const(r, cx, b)?;
        return Ok(
            match finish(r, cx, PassKind::Compares, n, c, before, &[], Fin::FINAL)? {
                Step::Normal(f) => Step::Normal(f.and(fin)),
                to => to,
            },
        );
    }
    Ok(Step::Normal(fin))
}

/// Whether two 1-bit conditions are identical (`Some(false)`) or logical complements (`Some(true)`).
fn cond_rel_cmp(cx: &Context, ca: u32, cb: u32) -> Option<bool> {
    if ca == cb {
        return Some(false);
    }
    if cx.are_bitwise_complements(ca, cb) {
        return Some(true);
    }
    let (wa, ba, oa) = crate::expr::field::bit_literal(cx, ca);
    let (wb, bb, ob) = crate::expr::field::bit_literal(cx, cb);
    ((wa, ba) == (wb, bb)).then_some(oa != ob)
}

/// Collapses any 1-bit node whose bounded cone (`<= 48` nodes) is a pure function of constants
/// and at most 3 1-bit condition leaves (e.g. flag-mask encodings like
/// `(select(a, 8, 3) & (zext(b) + 7)) == 0 | ...` -> `!(a & b)` or `select(a, b, !c) & c` -> `a & b & c`)
/// into its minimum-size Boolean formula via exact 2^k evaluation.
fn bool_cone_reduce(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    const MAX_CONE: usize = 48;
    const MAX_VARS: usize = 3;
    let root = cx.node(n);
    if root.width != 1
        || cx.is_const(n)
        || !(boolean_op(root.op) || root.op == OpCode::Select || root.op.as_cmp().is_some())
    {
        return Ok(Step::Normal(Fin::FINAL));
    }
    // An operator that makes the cone more than bits combined with bits.
    let mixes = |nd: &crate::expr::Node| {
        nd.op == OpCode::Select || (nd.width > 1 && !matches!(nd.op, OpCode::Zext | OpCode::Sext))
    };
    // Collect a bounded BFS cone below `n`, stopping expansion at wide non-trivial leaves. The
    // cone is small enough to search in place, and the pass reads one at every predicate.
    let mut order: Vec<u32> = Vec::with_capacity(MAX_CONE);
    let mut expanded: Vec<u32> = Vec::with_capacity(MAX_CONE);
    order.push(n);
    let mut at = 0;
    let mut mixed = false;
    while let Some(&u) = order.get(at) {
        at += 1;
        let nd = cx.node(u);
        if cx.is_const(u)
            || nd.op == OpCode::Sym
            || nd.op as u8 > OpCode::Select as u8
            || cx.is_opaque_call(u)
        {
            continue;
        }
        // Only expand children if the total visited set stays within MAX_CONE.
        let need: usize = nd.children().filter(|c| !order.contains(c)).count();
        if order.len() + need > MAX_CONE {
            continue;
        }
        expanded.push(u);
        mixed |= mixes(&nd);
        for c in nd.children() {
            if !order.contains(&c) {
                order.push(c);
            }
        }
    }
    if order.len() < 3 {
        return Ok(Step::Normal(Fin::FINAL));
    }
    r.meter.charge(Counter::PassWork, order.len() as u64)?;
    // Only a cone with such an operator inside is rewritten below.
    if !mixed {
        return Ok(Step::Normal(Fin::FINAL));
    }
    order.sort_by_key(|&u| cx.meta[u as usize].height);
    #[derive(Clone, Copy)]
    enum Dep {
        Open,
        Cond(u8, bool),
        Of(u128),
    }
    let mut vars: Vec<u32> = Vec::with_capacity(16);
    let mut register_cond = |cx: &Context, u: u32| -> Option<(u8, bool)> {
        for (idx, &v) in vars.iter().enumerate() {
            if let Some(flip) = cond_rel_cmp(cx, u, v) {
                return Some((idx as u8, flip));
            }
        }
        if vars.len() >= 128 {
            return None;
        }
        let idx = vars.len() as u8;
        vars.push(u);
        Some((idx, false))
    };
    let mut dep: IdMap<u32, Dep> = IdMap::default();
    for &u in &order {
        let nd = cx.node(u);
        if cx.is_const(u) {
            dep.insert(u, Dep::Of(0));
            continue;
        }
        let pure_expanded = expanded.contains(&u)
            && !matches!(
                nd.op,
                OpCode::UDiv | OpCode::URem | OpCode::SDiv | OpCode::SRem
            );
        if !pure_expanded {
            let d = if nd.width == 1
                && let Some((idx, flip)) = register_cond(cx, u)
            {
                Dep::Cond(idx, flip)
            } else {
                Dep::Open
            };
            dep.insert(u, d);
            continue;
        }
        let mut mask = Some(0u128);
        for c in nd.children() {
            match (&mut mask, dep.get(&c)) {
                (Some(acc), Some(&Dep::Cond(idx, _))) => *acc |= 1u128 << idx,
                (Some(acc), Some(&Dep::Of(m))) => *acc |= m,
                _ => mask = None,
            }
            if mask.is_some_and(|m| m.count_ones() as usize > MAX_VARS) {
                mask = None;
            }
        }
        let d = match mask {
            Some(m) => Dep::Of(m),
            None if nd.width == 1 => match register_cond(cx, u) {
                Some((idx, flip)) => Dep::Cond(idx, flip),
                None => Dep::Open,
            },
            None => Dep::Open,
        };
        dep.insert(u, d);
    }
    let Some(&Dep::Of(root_mask)) = dep.get(&n) else {
        return Ok(Step::Normal(Fin::FINAL));
    };
    let mut root_vars: Vec<u32> = Vec::with_capacity(MAX_VARS);
    let mut pos_of = [u8::MAX; 128];
    for (idx, &v) in vars.iter().enumerate() {
        if (root_mask >> idx) & 1 != 0 {
            pos_of[idx] = root_vars.len() as u8;
            root_vars.push(v);
        }
    }
    if root_vars.len() > MAX_VARS {
        return Ok(Step::Normal(Fin::FINAL));
    }
    // Collect the interior `Dep::Of` nodes actually reachable from `n`, and check that the
    // cone contains a wide op, select, or comparison (so trivial pure-1-bit bitwise cones
    // stay for `bitwise`).
    let mut reach: IdMap<u32, ()> = IdMap::default();
    let mut stack = vec![n];
    let mut has_mixed = false;
    let mut interior_cnt = 0usize;
    while let Some(u) = stack.pop() {
        if reach.insert(u, ()).is_some() {
            continue;
        }
        if matches!(dep.get(&u), Some(Dep::Of(_))) && !cx.is_const(u) {
            let nd = cx.node(u);
            interior_cnt += 1;
            has_mixed |= mixes(&nd);
            stack.extend(nd.children());
        }
    }
    if !has_mixed || interior_cnt < 2 {
        return Ok(Step::Normal(Fin::FINAL));
    }
    let eval_order: Vec<u32> = order
        .into_iter()
        .filter(|u| reach.contains_key(u))
        .collect();
    let k = root_vars.len();
    let cases = 1usize << k;
    let mut table = [false; 8];
    let mut vals: IdMap<u32, BitVec> = IdMap::default();
    for (assign, slot) in table.iter_mut().enumerate().take(cases) {
        vals.clear();
        for &u in &eval_order {
            let v = match dep.get(&u) {
                Some(&Dep::Cond(idx, flip)) => {
                    let pos = pos_of[idx as usize];
                    if pos == u8::MAX {
                        return Ok(Step::Normal(Fin::FINAL));
                    }
                    let bit = ((assign >> pos) & 1 != 0) ^ flip;
                    BitVec::from_bool(bit)
                }
                _ => {
                    let Ok(ev) = cx.eval_node(
                        u,
                        |c| {
                            vals.get(&c)
                                .copied()
                                .unwrap_or_else(|| BitVec::zero(cx.width_of(c)))
                        },
                        |_, _| None,
                    ) else {
                        return Ok(Step::Normal(Fin::FINAL));
                    };
                    ev
                }
            };
            vals.insert(u, v);
        }
        let Some(nv) = vals.get(&n) else {
            return Ok(Step::Normal(Fin::FINAL));
        };
        *slot = !nv.is_zero();
    }
    let mut tt = 0u8;
    for row in 0..8usize {
        let idx = row & (cases - 1);
        if table[idx] {
            tt |= 1u8 << row;
        }
    }
    let before = cx.len() as u32;
    let e = if tt == 0 {
        bool_const(r, cx, false)?
    } else if tt == 0xff {
        bool_const(r, cx, true)?
    } else {
        super::bitwise::emit(r, cx, tt, &root_vars)?
    };
    if e == n {
        super::discard(r, cx, before);
        return Ok(Step::Normal(Fin::FINAL));
    }
    let mut stops = root_vars.clone();
    stops.sort_unstable();
    stops.dedup();
    finish(r, cx, PassKind::Compares, n, e, before, &stops, Fin::FINAL)
}

/// Recognizes lifted native x86-64 (`EFLAGS`: `SF != OF`) and AArch64 (`NZCV`: `N != V`) signed
/// ordering predicates — whether written as an MSB extract / sign test of a `W`-bit bitwise
/// expression (`msb((a - b) ^ ((a ^ b) & (a ^ (a - b))))`) or as a 1-bit Boolean combination of
/// sign tests — and rewrites them to canonical `a <s b` or `b <=s a` across widths `2..=512`.
fn recover_signed_flags(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
) -> Result<Option<Step>, Stop> {
    if cx.wid(n) != 1 || cx.is_const(n) {
        return Ok(None);
    }
    // Unwrap a 1-bit node that tests the MSB of a `W`-bit word (`W >= 2`), returning `(word, inv)`.
    fn msb_word(cx: &Context, id: u32) -> Option<(u32, bool)> {
        let nd = cx.node(id);
        match nd.op {
            OpCode::Extract if nd.width == 1 => {
                let w = cx.wid(nd.a);
                (w >= 2 && nd.b == u32::from(w - 1)).then_some((nd.a, false))
            }
            OpCode::Slt => {
                if cx.const_val(nd.b).is_some_and(|v| v.is_zero()) && cx.wid(nd.a) >= 2 {
                    Some((nd.a, false))
                } else if cx.const_val(nd.a).is_some_and(|v| v.is_ones()) && cx.wid(nd.b) >= 2 {
                    Some((nd.b, true))
                } else {
                    None
                }
            }
            OpCode::Sle => {
                if cx.const_val(nd.a).is_some_and(|v| v.is_zero()) && cx.wid(nd.b) >= 2 {
                    Some((nd.b, true))
                } else if cx.const_val(nd.b).is_some_and(|v| v.is_ones()) && cx.wid(nd.a) >= 2 {
                    Some((nd.a, false))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    // Build a tiny bytecode DAG of MSB truth-table operations from `n`:
    // `Gate`: Const(bool), Atom(usize), Not(g), Bin(op, g1, g2), Select(gc, gt, gf).
    #[derive(Clone, Copy)]
    enum Gate {
        Const(bool),
        Atom(usize),
        Not(usize),
        And(usize, usize),
        Or(usize, usize),
        Xor(usize, usize),
        Select(usize, usize, usize),
    }

    struct Builder<'a> {
        cx: &'a Context,
        word_w: Option<u16>,
        atoms: Vec<u32>,
        gates: Vec<Gate>,
        memo_bit: crate::hash::IdMap<u32, usize>,
        memo_msb: crate::hash::IdMap<u32, usize>,
        steps: usize,
    }

    impl Builder<'_> {
        fn push(&mut self, g: Gate) -> Option<usize> {
            if self.gates.len() >= 48 {
                return None;
            }
            let idx = self.gates.len();
            self.gates.push(g);
            Some(idx)
        }

        fn build_msb(&mut self, id: u32) -> Option<usize> {
            if let Some(&g) = self.memo_msb.get(&id) {
                return Some(g);
            }
            self.steps += 1;
            if self.steps > 32 {
                return None;
            }
            let w = self.cx.wid(id);
            if w < 2 {
                return None;
            }
            match self.word_w {
                None => self.word_w = Some(w),
                Some(prev) if prev != w => return None,
                Some(_) => {}
            }
            if let Some(cv) = self.cx.const_val(id) {
                let g = self.push(Gate::Const(cv.msb()))?;
                self.memo_msb.insert(id, g);
                return Some(g);
            }
            let nd = self.cx.node(id);
            let g = match nd.op {
                OpCode::Not => {
                    let a = self.build_msb(nd.a)?;
                    self.push(Gate::Not(a))?
                }
                OpCode::And => {
                    let (a, b) = (self.build_msb(nd.a)?, self.build_msb(nd.b)?);
                    self.push(Gate::And(a, b))?
                }
                OpCode::Or => {
                    let (a, b) = (self.build_msb(nd.a)?, self.build_msb(nd.b)?);
                    self.push(Gate::Or(a, b))?
                }
                OpCode::Xor => {
                    let (a, b) = (self.build_msb(nd.a)?, self.build_msb(nd.b)?);
                    self.push(Gate::Xor(a, b))?
                }
                _ => {
                    let idx = match self.atoms.iter().position(|&x| x == id) {
                        Some(p) => p,
                        None => {
                            if self.atoms.len() >= 3 {
                                return None;
                            }
                            self.atoms.push(id);
                            self.atoms.len() - 1
                        }
                    };
                    self.push(Gate::Atom(idx))?
                }
            };
            self.memo_msb.insert(id, g);
            Some(g)
        }

        fn build_bit(&mut self, id: u32) -> Option<usize> {
            if let Some(&g) = self.memo_bit.get(&id) {
                return Some(g);
            }
            self.steps += 1;
            if self.steps > 32 {
                return None;
            }
            if let Some(cv) = self.cx.const_val(id) {
                let g = self.push(Gate::Const(!cv.is_zero()))?;
                self.memo_bit.insert(id, g);
                return Some(g);
            }
            if let Some((word, inv)) = msb_word(self.cx, id) {
                let mut g = self.build_msb(word)?;
                if inv {
                    g = self.push(Gate::Not(g))?;
                }
                self.memo_bit.insert(id, g);
                return Some(g);
            }
            let nd = self.cx.node(id);
            if nd.width != 1 {
                return None;
            }
            let g = match nd.op {
                OpCode::Not => {
                    let a = self.build_bit(nd.a)?;
                    self.push(Gate::Not(a))?
                }
                OpCode::And => {
                    let (a, b) = (self.build_bit(nd.a)?, self.build_bit(nd.b)?);
                    self.push(Gate::And(a, b))?
                }
                OpCode::Or => {
                    let (a, b) = (self.build_bit(nd.a)?, self.build_bit(nd.b)?);
                    self.push(Gate::Or(a, b))?
                }
                OpCode::Xor | OpCode::Ne => {
                    let (a, b) = (self.build_bit(nd.a)?, self.build_bit(nd.b)?);
                    self.push(Gate::Xor(a, b))?
                }
                OpCode::Eq => {
                    let (a, b) = (self.build_bit(nd.a)?, self.build_bit(nd.b)?);
                    let x = self.push(Gate::Xor(a, b))?;
                    self.push(Gate::Not(x))?
                }
                OpCode::Select => {
                    let c = self.build_bit(nd.a)?;
                    let t = self.build_bit(nd.b)?;
                    let f = self.build_bit(nd.c)?;
                    self.push(Gate::Select(c, t, f))?
                }
                _ => return None,
            };
            self.memo_bit.insert(id, g);
            Some(g)
        }
    }

    let mut b = Builder {
        cx,
        word_w: None,
        atoms: Vec::new(),
        gates: Vec::new(),
        memo_bit: crate::hash::IdMap::default(),
        memo_msb: crate::hash::IdMap::default(),
        steps: 0,
    };
    let Some(root_g) = b.build_bit(n) else {
        return Ok(None);
    };
    if b.atoms.len() < 2 {
        return Ok(None);
    }

    let eval_gates = |gates: &[Gate], vals: &[bool]| -> bool {
        let mut out = [false; 48];
        for (i, &g) in gates.iter().enumerate() {
            out[i] = match g {
                Gate::Const(v) => v,
                Gate::Atom(k) => vals[k],
                Gate::Not(x) => !out[x],
                Gate::And(x, y) => out[x] && out[y],
                Gate::Or(x, y) => out[x] || out[y],
                Gate::Xor(x, y) => out[x] ^ out[y],
                Gate::Select(c, t, f) => {
                    if out[c] {
                        out[t]
                    } else {
                        out[f]
                    }
                }
            };
        }
        out[root_g]
    };

    r.meter.charge(Counter::PassWork, b.steps as u64)?;
    let mut matched_cmp: Option<(CmpOp, u32, u32)> = None;

    if b.atoms.len() == 3 {
        // Identify which of the 3 atoms is `Sub(lhs, rhs)`.
        for d_idx in 0..3 {
            let d_node = cx.node(b.atoms[d_idx]);
            if d_node.op != OpCode::Sub {
                continue;
            }
            let (Some(a_idx), Some(b_idx)) = (
                b.atoms.iter().position(|&x| x == d_node.a),
                b.atoms.iter().position(|&x| x == d_node.b),
            ) else {
                continue;
            };
            if a_idx == d_idx || b_idx == d_idx || a_idx == b_idx {
                continue;
            }
            let mut all_slt = true;
            let mut all_sge = true;
            let mut vals = [false; 3];
            for a_neg in [false, true] {
                for b_neg in [false, true] {
                    for d_neg in [false, true] {
                        vals[a_idx] = a_neg;
                        vals[b_idx] = b_neg;
                        vals[d_idx] = d_neg;
                        let got = eval_gates(&b.gates, &vals);
                        let want_slt = (a_neg && !b_neg) || (a_neg == b_neg && d_neg);
                        all_slt &= got == want_slt;
                        all_sge &= got == !want_slt;
                    }
                }
            }
            if all_slt {
                matched_cmp = Some((CmpOp::Slt, d_node.a, d_node.b));
                break;
            }
            if all_sge {
                matched_cmp = Some((CmpOp::Sle, d_node.b, d_node.a));
                break;
            }
        }
    } else if b.atoms.len() == 2 {
        // Constant subtrahend / minuend (`d = a - k`, `d = a + (-k)`, or `d = k - a`).
        for d_idx in 0..2 {
            let other_idx = 1 - d_idx;
            let a_id = b.atoms[other_idx];
            let d_node = cx.node(b.atoms[d_idx]);
            let pair: Option<(bool, BitVec)> = match d_node.op {
                OpCode::Sub if d_node.a == a_id => cx.const_val(d_node.b).map(|k| (true, k)),
                OpCode::Sub if d_node.b == a_id => cx.const_val(d_node.a).map(|k| (false, k)),
                OpCode::Add if d_node.a == a_id => cx
                    .const_val(d_node.b)
                    .map(|c| (true, BitVec::un_unchecked(UnOp::Neg, &c))),
                OpCode::Add if d_node.b == a_id => cx
                    .const_val(d_node.a)
                    .map(|c| (true, BitVec::un_unchecked(UnOp::Neg, &c))),
                _ => None,
            };
            let Some((a_minus_k, k_bv)) = pair else {
                continue;
            };
            let k_neg = k_bv.msb();
            let mut all_lt = true;
            let mut all_ge = true;
            let mut vals = [false; 2];
            for a_neg in [false, true] {
                for d_neg in [false, true] {
                    vals[other_idx] = a_neg;
                    vals[d_idx] = d_neg;
                    let got = eval_gates(&b.gates, &vals);
                    let want = if a_minus_k {
                        (a_neg && !k_neg) || (a_neg == k_neg && d_neg)
                    } else {
                        (k_neg && !a_neg) || (k_neg == a_neg && d_neg)
                    };
                    all_lt &= got == want;
                    all_ge &= got == !want;
                }
            }
            if all_lt || all_ge {
                let before = cx.len() as u32;
                let k_id = r.build(cx, |cx| cx.mk_const(&k_bv))?;
                let (op, lhs, rhs) = match (a_minus_k, all_lt) {
                    (true, true) => (CmpOp::Slt, a_id, k_id),
                    (true, false) => (CmpOp::Sle, k_id, a_id),
                    (false, true) => (CmpOp::Slt, k_id, a_id),
                    (false, false) => (CmpOp::Sle, a_id, k_id),
                };
                let e = r.build(cx, |cx| cx.c_cmp(op, lhs, rhs))?;
                return match finish(r, cx, PassKind::Compares, n, e, before, &[a_id], Fin::FINAL)? {
                    Step::Normal(_) => Ok(None),
                    step => Ok(Some(step)),
                };
            }
        }
    }

    let Some((op, lhs, rhs)) = matched_cmp else {
        return Ok(None);
    };
    let before = cx.len() as u32;
    let e = r.build(cx, |cx| cx.c_cmp(op, lhs, rhs))?;
    let mut stops = vec![lhs, rhs];
    stops.sort_unstable();
    stops.dedup();
    match finish(r, cx, PassKind::Compares, n, e, before, &stops, Fin::FINAL)? {
        Step::Normal(_) => Ok(None),
        step => Ok(Some(step)),
    }
}

/// Decompose packed zero-OR equalities `((x1 ^ c1) | (x2 ^ c2) | ...) == 0` into
/// `(x1 == c1) & (x2 == c2) & ...` (and `!= 0` into `!= | !=`) when at least one disjunct peels a
/// constant bijection (`Xor`, `Not`, `Sub`, `Add`).
fn packed_zero_or(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Option<Step>, Stop> {
    let node = cx.node(n);
    if !matches!(node.op, OpCode::Eq | OpCode::Ne) {
        return Ok(None);
    }
    let is_eq = node.op == OpCode::Eq;
    let lhs = if cx.const_val(node.b).is_some_and(|v| v.is_zero()) {
        node.a
    } else if cx.const_val(node.a).is_some_and(|v| v.is_zero()) {
        node.b
    } else {
        return Ok(None);
    };
    let w = cx.wid(lhs);
    if !(2..=512).contains(&w) || cx.node(lhs).op != OpCode::Or {
        return Ok(None);
    }
    let mut leaves = Vec::with_capacity(4);
    let mut stack = vec![lhs];
    while let Some(cur) = stack.pop() {
        let m = cx.node(cur);
        if m.op == OpCode::Or && leaves.len() + stack.len() < 8 {
            stack.push(m.b);
            stack.push(m.a);
        } else {
            leaves.push(cur);
        }
    }
    if !(2..=8).contains(&leaves.len()) {
        return Ok(None);
    }
    let peel_one = |cx: &Context, id: u32| -> Option<(u32, BitVec)> {
        let m = cx.node(id);
        match m.op {
            OpCode::Xor | OpCode::Sub => {
                if let Some(c) = cx.const_val(m.b) {
                    Some((m.a, c))
                } else {
                    cx.const_val(m.a).map(|c| (m.b, c))
                }
            }
            OpCode::Add => {
                if let Some(c) = cx.const_val(m.b) {
                    Some((m.a, BitVec::un_unchecked(UnOp::Neg, &c)))
                } else {
                    cx.const_val(m.a)
                        .map(|c| (m.b, BitVec::un_unchecked(UnOp::Neg, &c)))
                }
            }
            _ => None,
        }
    };
    let mut parts = Vec::with_capacity(leaves.len());
    for &l in &leaves {
        let Some((x, c)) = peel_one(cx, l) else {
            return Ok(None);
        };
        parts.push((x, c));
    }
    let before = cx.len() as u32;
    let cmp_op = if is_eq { CmpOp::Eq } else { CmpOp::Ne };
    let join_op = if is_eq { BinOp::And } else { BinOp::Or };
    let mut stops = Vec::with_capacity(parts.len() * 2);
    let mut acc: Option<u32> = None;
    for (x, c) in parts {
        if !stops.contains(&x) {
            stops.push(x);
        }
        let kv = r.build(cx, |cx| cx.mk_const(&c))?;
        if kv < before && !stops.contains(&kv) {
            stops.push(kv);
        }
        let cmp_id = r.build(cx, |cx| cx.c_cmp(cmp_op, x, kv))?;
        acc = Some(match acc {
            None => cmp_id,
            Some(prev) => r.build(cx, |cx| cx.c_bin(join_op, prev, cmp_id))?,
        });
    }
    let Some(e) = acc else {
        super::discard(r, cx, before);
        return Ok(None);
    };
    match super::finish_with(
        r,
        cx,
        PassKind::Compares,
        n,
        e,
        before,
        &stops,
        Fin::FINAL,
        true,
    )? {
        Step::Normal(_) => Ok(None),
        step => Ok(Some(step)),
    }
}

/// `(x & 2^k) != 0` (`Some((x, k, true))`) or `(x & 2^k) == 0` (`false`).
fn bit_test(cx: &Context, n: u32) -> Option<(u32, u16, bool)> {
    let node = cx.node(n);
    let set = match node.op {
        OpCode::Ne => true,
        OpCode::Eq => false,
        _ => return None,
    };
    if !cx.const_val(node.b)?.is_zero() {
        return None;
    }
    let and = cx.node(node.a);
    if and.op != OpCode::And {
        return None;
    }
    let m = cx.const_val(and.b)?;
    let one = BitVec::apply_un(UnOp::Popcnt, &m).ok()?.to_u64()? == 1;
    let k = BitVec::apply_un(UnOp::Ctz, &m).ok()?.to_u64()? as u16;
    one.then_some((and.a, k, set))
}

/// `e == c` or `e != c` decided by the residues of `e`: when `c`'s low bits are none of the
/// values `e` takes there (`x·x == 2`, `(x·x & 7) == 5`).
fn residue_decide(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Option<bool>, Stop> {
    let node = cx.node(n);
    if !matches!(node.op, OpCode::Eq | OpCode::Ne) {
        return Ok(None);
    }
    let (e, c) = match (cx.const_val(node.a), cx.const_val(node.b)) {
        (None, Some(c)) => (node.a, c),
        (Some(c), None) => (node.b, c),
        _ => return Ok(None),
    };
    let k = u32::from(cx.wid(e)).min(4);
    let Some(t) = super::residue::residues(r, cx, e, k)? else {
        return Ok(None);
    };
    let low = c.limbs()[0] & t.mask;
    if t.values.contains(&low) {
        return Ok(None);
    }
    Ok(Some(node.op == OpCode::Ne))
}

/// The values `r` below `2^W` where `truth[r]`, as an interval set.
fn residue_set(truth: &[bool], w: Width) -> Set {
    let mut out = Set::new();
    let mut r = 0;
    while r < truth.len() {
        if !truth[r] {
            r += 1;
            continue;
        }
        let lo = r;
        while r + 1 < truth.len() && truth[r + 1] {
            r += 1;
        }
        out.push((
            BitVec::wrapping_from_u64(w, lo as u64),
            BitVec::wrapping_from_u64(w, r as u64),
        ));
        r += 1;
    }
    out
}

/// The most nodes above its condition an arm may have for [`arms_read`].
const MAX_ARM: usize = 64;

/// Whether `e` reads `c` among at most [`MAX_ARM`] nodes made after `c`.
fn reads(cx: &Context, e: u32, c: u32) -> bool {
    reads_work(cx, e, c).0
}

fn reads_work(cx: &Context, e: u32, c: u32) -> (bool, u64) {
    let mut work = 0;
    let mut seen = crate::hash::IdMap::<u32, ()>::default();
    let mut todo = vec![e];
    while let Some(v) = todo.pop() {
        work += 1;
        if v == c {
            return (true, work);
        }
        if v < c || seen.insert(v, ()).is_some() || cx.is_opaque_call(v) {
            continue;
        }
        if seen.len() > MAX_ARM {
            return (false, work);
        }
        todo.extend(cx.node(v).children());
    }
    (false, work)
}

/// An equality that will be rewritten in terms of other values may also
/// specialize its selected arm. Use the original expression while it is visible.
pub(in crate::engine) fn arm_first(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    id: u32,
) -> Result<Option<(u32, Fin)>, Stop> {
    let n = cx.node(id);
    let p = cx.node(n.a);
    let arm = match p.op {
        OpCode::Eq => n.b,
        OpCode::Ne => n.c,
        _ => return Ok(None),
    };
    if !cx.const_val(p.b).is_some_and(|v| v.is_zero())
        || cx.is_const(arm)
        || cx.meta[p.a as usize].ops & crate::engine::dispatch::bit(OpCode::Mul) == 0
        || cx.meta[arm as usize].ops & crate::engine::dispatch::bit(OpCode::Mul) == 0
        // The visit frame resumes at this node after walking each child.
        || r.first.insert(id, None).is_some()
    {
        return Ok(None);
    }
    let (uses, work) = reads_work(cx, arm, p.a);
    r.meter.charge(Counter::PassWork, work)?;
    if !uses {
        return Ok(None);
    }
    Ok(match super::step(r, cx, PassKind::Compares, id)? {
        Step::To(to, fin) => Some((to, fin)),
        _ => None,
    })
}

/// `select(c, t, f)` that is one of its values for every input (see
/// [`one_value`]).
fn arms_read(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Option<Step>, Stop> {
    let node = cx.node(n);
    let (c, t, f) = (node.a, node.b, node.c);
    if cx.const_val(c).is_some() {
        return Ok(None);
    }
    // Canonicalize 1-bit Majority `select(a ^ b, t, a)` / `select(a ^ b, t, b)` by sorting its
    // 3 symmetric arguments `[t, a, b]` into `select(tri[1] ^ tri[2], tri[0], tri[1])`.
    let mut maj_fin = Fin::FINAL;
    if cx.wid(n) == 1 && cx.node(c).op == OpCode::Xor {
        let xn = cx.node(c);
        if f == xn.a || f == xn.b {
            let mut tri = [t, xn.a, xn.b];
            tri.sort_by(|&x, &y| cx.order(x, y));
            let before = cx.len() as u32;
            let e = if tri[0] == tri[1] {
                tri[0]
            } else if tri[1] == tri[2] {
                tri[1]
            } else {
                r.build(cx, |cx| {
                    let x = cx.c_bin(BinOp::Xor, tri[1], tri[2])?;
                    cx.c_select(x, tri[0], tri[1])
                })?
            };
            if e != n {
                let mut stops = tri.to_vec();
                stops.sort_unstable();
                stops.dedup();
                match super::finish_with(
                    r,
                    cx,
                    PassKind::Compares,
                    n,
                    e,
                    before,
                    &stops,
                    Fin::FINAL,
                    true,
                )? {
                    Step::Normal(df) => maj_fin = maj_fin.and(df),
                    done => return Ok(Some(done)),
                }
            }
        }
    }
    let before = cx.len() as u32;
    if let Some(e) = one_value(r, cx, c, t, f)? {
        let stops = stops_below(cx, n, e);
        return finish(r, cx, PassKind::Compares, n, e, before, &stops, maj_fin).map(Some);
    }
    super::discard(r, cx, before);
    // Specialize `t` (`c = true`) and `f` (`c = false`) under `c`'s bit-mask and relational
    // guard facts (including `trunc<k>(x) == trunc<k>(y)`, `(x & m) == (y & m)`, `x == y + k`,
    // and `c` / `!c` occurrences), collapsing `select(c, t, f)` unconditionally to `f` when `t`
    // and `f` agree on `c = true` (or to `t` when they agree on `c = false`), and otherwise
    // keeping the specialized `select` when it strictly shrinks the DAG.
    let small_t = matches!(
        cx.dag_size(&[cx.handle(t)], 256).map_err(Stop::Error)?,
        crate::expr::Bounded::Exact(_)
    );
    let small_f = matches!(
        cx.dag_size(&[cx.handle(f)], 256).map_err(Stop::Error)?,
        crate::expr::Bounded::Exact(_)
    );
    if r.hooks.is_none_or(|h| h.fold_known(cx, cx.handle(n))) && (small_t || small_f) {
        let before = cx.len() as u32;
        let t2 = if small_t {
            r.build(cx, |cx| super::context::specialize_arm(cx, t, c, true))?
        } else {
            t
        };
        let f2 = if small_f {
            r.build(cx, |cx| super::context::specialize_arm(cx, f, c, false))?
        } else {
            f
        };
        if small_t && small_f {
            let probe_before = cx.len() as u32;
            let agree_true = if let Some((tc, fc)) = r.build(cx, |cx| {
                super::context::specialize_pair_under(cx, t, f, c, true)
            })? {
                specialized_arms_agree(r, cx, tc, fc)?
            } else {
                false
            };
            super::discard(r, cx, probe_before);
            if agree_true {
                super::discard(r, cx, before);
                let stops = stops_below(cx, n, f);
                match finish(r, cx, PassKind::Compares, n, f, before, &stops, maj_fin)? {
                    Step::Normal(df) => maj_fin = maj_fin.and(df),
                    step => return Ok(Some(step)),
                }
            }
            let probe_before = cx.len() as u32;
            let agree_false = if let Some((tn, fn_)) = r.build(cx, |cx| {
                super::context::specialize_pair_under(cx, t, f, c, false)
            })? {
                specialized_arms_agree(r, cx, tn, fn_)?
            } else {
                false
            };
            super::discard(r, cx, probe_before);
            if agree_false {
                super::discard(r, cx, before);
                let stops = stops_below(cx, n, t);
                match finish(r, cx, PassKind::Compares, n, t, before, &stops, maj_fin)? {
                    Step::Normal(df) => maj_fin = maj_fin.and(df),
                    step => return Ok(Some(step)),
                }
            }
        }
        if t2 != t || f2 != f {
            let e = r.build(cx, |cx| cx.c_select(c, t2, f2))?;
            let stops = stops_below(cx, n, e);
            let tie = cx.meta[n as usize].tree != u32::MAX
                && cx.meta[e as usize].tree < cx.meta[n as usize].tree;
            match super::finish_with(
                r,
                cx,
                PassKind::Compares,
                n,
                e,
                before,
                &stops,
                maj_fin,
                tie,
            )? {
                Step::Normal(df) => maj_fin = maj_fin.and(df),
                step => return Ok(Some(step)),
            }
        } else {
            super::discard(r, cx, before);
        }
    }
    Ok((maj_fin != Fin::FINAL).then_some(Step::Normal(maj_fin)))
}

const ARM_ATOMS: [u64; 6] = [
    0xAAAA_AAAA_AAAA_AAAA,
    0xCCCC_CCCC_CCCC_CCCC,
    0xF0F0_F0F0_F0F0_F0F0,
    0xFF00_FF00_FF00_FF00,
    0xFFFF_0000_FFFF_0000,
    0xFFFF_FFFF_0000_0000,
];

fn flatten_arm_sum(
    cx: &Context,
    id: u32,
    coeff: BitVec,
    depth: u8,
    bias: &mut BitVec,
    parts: &mut Vec<(u32, BitVec)>,
) -> bool {
    if coeff.is_zero() {
        return true;
    }
    if let Some(c) = cx.const_val(id) {
        let prod = BitVec::bin_unchecked(BinOp::Mul, &c, &coeff);
        *bias = BitVec::bin_unchecked(BinOp::Add, bias, &prod);
        return true;
    }
    if parts.len() >= 24 {
        return false;
    }
    let n = cx.node(id);
    if depth > 0 {
        match n.op {
            OpCode::Add => {
                return flatten_arm_sum(cx, n.a, coeff, depth - 1, bias, parts)
                    && flatten_arm_sum(cx, n.b, coeff, depth - 1, bias, parts);
            }
            OpCode::Sub => {
                let neg = BitVec::un_unchecked(UnOp::Neg, &coeff);
                return flatten_arm_sum(cx, n.a, coeff, depth - 1, bias, parts)
                    && flatten_arm_sum(cx, n.b, neg, depth - 1, bias, parts);
            }
            OpCode::Neg => {
                let neg = BitVec::un_unchecked(UnOp::Neg, &coeff);
                return flatten_arm_sum(cx, n.a, neg, depth - 1, bias, parts);
            }
            OpCode::Not => {
                // `~u == -1 - u`
                *bias = BitVec::bin_unchecked(BinOp::Sub, bias, &coeff);
                let neg = BitVec::un_unchecked(UnOp::Neg, &coeff);
                return flatten_arm_sum(cx, n.a, neg, depth - 1, bias, parts);
            }
            OpCode::Mul => match (cx.const_val(n.a), cx.const_val(n.b)) {
                (None, Some(k)) => {
                    let c2 = BitVec::bin_unchecked(BinOp::Mul, &coeff, &k);
                    return flatten_arm_sum(cx, n.a, c2, depth - 1, bias, parts);
                }
                (Some(k), None) => {
                    let c2 = BitVec::bin_unchecked(BinOp::Mul, &coeff, &k);
                    return flatten_arm_sum(cx, n.b, c2, depth - 1, bias, parts);
                }
                _ => {}
            },
            OpCode::Shl => {
                if let Some(s) = cx.const_val(n.b).and_then(|v| v.to_u64()) {
                    let w = coeff.width().bits();
                    if s < u64::from(w) {
                        let c2 = crate::facts::known::bv_shl(&coeff, s as u32);
                        return flatten_arm_sum(cx, n.a, c2, depth - 1, bias, parts);
                    }
                    return true;
                }
            }
            _ => {}
        }
    }
    if let Some((_, existing)) = parts.iter_mut().find(|(t, _)| *t == id) {
        *existing = BitVec::bin_unchecked(BinOp::Add, existing, &coeff);
    } else {
        parts.push((id, coeff));
    }
    true
}

fn collect_arm_bitwise(
    cx: &Context,
    id: u32,
    depth: u8,
    atoms: &mut Vec<u32>,
    consts: &mut Vec<BitVec>,
) -> bool {
    if let Some(c) = cx.const_val(id) {
        if !c.is_zero() && !c.is_ones() && !consts.contains(&c) {
            if consts.len() >= 8 {
                return false;
            }
            consts.push(c);
        }
        return true;
    }
    let n = cx.node(id);
    if depth > 0 && matches!(n.op, OpCode::Not | OpCode::And | OpCode::Or | OpCode::Xor) {
        for ch in n.children() {
            if !collect_arm_bitwise(cx, ch, depth - 1, atoms, consts) {
                return false;
            }
        }
        return true;
    }
    if !atoms.contains(&id) {
        if atoms.len() >= 6 {
            return false;
        }
        atoms.push(id);
    }
    true
}

fn eval_arm_bitwise(
    cx: &Context,
    id: u32,
    depth: u8,
    atoms: &[u32],
    cm: &BitVec,
    all_rows: u64,
) -> u64 {
    if let Some(c) = cx.const_val(id) {
        return if crate::facts::known::bv_and(&c, cm).is_zero() {
            0
        } else {
            all_rows
        };
    }
    let n = cx.node(id);
    if depth > 0 {
        match n.op {
            OpCode::Not => {
                return (!eval_arm_bitwise(cx, n.a, depth - 1, atoms, cm, all_rows)) & all_rows;
            }
            OpCode::And => {
                return eval_arm_bitwise(cx, n.a, depth - 1, atoms, cm, all_rows)
                    & eval_arm_bitwise(cx, n.b, depth - 1, atoms, cm, all_rows);
            }
            OpCode::Or => {
                return eval_arm_bitwise(cx, n.a, depth - 1, atoms, cm, all_rows)
                    | eval_arm_bitwise(cx, n.b, depth - 1, atoms, cm, all_rows);
            }
            OpCode::Xor => {
                return eval_arm_bitwise(cx, n.a, depth - 1, atoms, cm, all_rows)
                    ^ eval_arm_bitwise(cx, n.b, depth - 1, atoms, cm, all_rows);
            }
            _ => {}
        }
    }
    let idx = atoms.iter().position(|&a| a == id).unwrap_or(0);
    ARM_ATOMS[idx] & all_rows
}

/// Exact `1..=512`-bit weighted bitwise Venn-class check for `a == b` (e.g. `(x & ~1) + 1 == (x & ~1) | 1`).
fn weighted_bitwise_equal(cx: &Context, a: u32, b: u32) -> bool {
    let w = cx.width_of(a);
    let mut bias = BitVec::zero(w);
    let mut parts: Vec<(u32, BitVec)> = Vec::new();
    let one = BitVec::one(w);
    let minus_one = BitVec::ones(w);
    if !flatten_arm_sum(cx, a, one, 8, &mut bias, &mut parts)
        || !flatten_arm_sum(cx, b, minus_one, 8, &mut bias, &mut parts)
    {
        return false;
    }
    parts.retain(|(_, k)| !k.is_zero());
    if parts.is_empty() {
        return bias.is_zero();
    }
    let mut atoms: Vec<u32> = Vec::new();
    let mut consts: Vec<BitVec> = Vec::new();
    for &(t, _) in &parts {
        if !collect_arm_bitwise(cx, t, 8, &mut atoms, &mut consts) {
            return false;
        }
    }
    let mut classes: Vec<BitVec> = vec![BitVec::ones(w)];
    for c in &consts {
        let nc = crate::facts::known::bv_not(c);
        let mut next = Vec::with_capacity(classes.len() * 2);
        for cm in classes {
            let p1 = crate::facts::known::bv_and(&cm, c);
            if !p1.is_zero() {
                next.push(p1);
            }
            let p2 = crate::facts::known::bv_and(&cm, &nc);
            if !p2.is_zero() {
                next.push(p2);
            }
        }
        if next.len() > 16 {
            return false;
        }
        classes = next;
    }
    let rows = 1usize << atoms.len();
    let all_rows = if rows == 64 {
        u64::MAX
    } else {
        (1u64 << rows) - 1
    };
    let mut total = bias;
    for cm in &classes {
        let j = crate::facts::known::trailing_zeros(cm);
        let mut counts = vec![BitVec::zero(w); rows];
        for &(t, ref k) in &parts {
            let mut active = eval_arm_bitwise(cx, t, 8, &atoms, cm, all_rows);
            while active != 0 {
                let r_idx = active.trailing_zeros() as usize;
                counts[r_idx] = BitVec::bin_unchecked(BinOp::Add, &counts[r_idx], k);
                active &= active - 1;
            }
        }
        let c0 = counts[0];
        if counts[1..].iter().any(|v| {
            !crate::facts::known::bv_shl(&crate::facts::known::bv_xor(v, &c0), j).is_zero()
        }) {
            return false;
        }
        let contrib = BitVec::bin_unchecked(BinOp::Mul, cm, &c0);
        total = BitVec::bin_unchecked(BinOp::Add, &total, &contrib);
    }
    total.is_zero()
}

/// Tests whether specialized arms `a` and `b` are unconditionally equivalent across `1..=512` bits.
fn specialized_arms_agree(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    a: u32,
    b: u32,
) -> Result<bool, Stop> {
    if a == b {
        return Ok(true);
    }
    if super::poly::equal(r, cx, a, b)? {
        return Ok(true);
    }
    let op_a = cx.node(a).op;
    let op_b = cx.node(b).op;
    if matches!(op_a, OpCode::Xor | OpCode::Not) || matches!(op_b, OpCode::Xor | OpCode::Not) {
        let xa = super::xor::form_of(r, cx, a)?;
        let xb = super::xor::form_of(r, cx, b)?;
        let (ka, ta, _) = super::forms::Parts::parts(&xa);
        let (kb, tb, _) = super::forms::Parts::parts(&xb);
        if ka == kb && ta == tb {
            return Ok(true);
        }
    }
    if matches!(
        op_a,
        OpCode::Add | OpCode::Sub | OpCode::Neg | OpCode::Mul | OpCode::Or | OpCode::Xor
    ) || matches!(
        op_b,
        OpCode::Add | OpCode::Sub | OpCode::Neg | OpCode::Mul | OpCode::Or | OpCode::Xor
    ) {
        r.meter.charge(Counter::PassWork, 8)?;
        if weighted_bitwise_equal(cx, a, b) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The nodes strictly below `n` that `e` reaches first, independent of arena capacity or
/// nodes left behind in `cx` by earlier rejected candidates.
fn stops_below(cx: &Context, n: u32, e: u32) -> Vec<u32> {
    let mut below = crate::hash::IdMap::<u32, ()>::default();
    let mut stack: Vec<u32> = cx.node(n).children().collect();
    while let Some(i) = stack.pop() {
        if below.len() >= 1024 || below.insert(i, ()).is_some() {
            continue;
        }
        stack.extend(cx.node(i).children());
    }
    let mut stops = Vec::new();
    let mut seen = crate::hash::IdMap::<u32, ()>::default();
    let mut todo = vec![e];
    while let Some(i) = todo.pop() {
        if seen.insert(i, ()).is_some() {
            continue;
        }
        if below.contains_key(&i) {
            stops.push(i);
        } else {
            todo.extend(cx.node(i).children());
        }
    }
    stops
}

/// Unify count spellings across a rotation's arms. At power-of-two width W
/// the low log2(W) bits survive both casts. Normalize K - x as ~x + K + 1
/// so a complemented XOR mask and a displacement have one spelling.
fn lift_rotation_count(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let rot = cx.node(n);
    let ext = cx.node(rot.b);
    let skip = Step::Normal(Fin::FINAL);
    if !rot.width.is_power_of_two() || !matches!(ext.op, OpCode::Zext | OpCode::Sext) {
        return Ok(skip);
    }
    let narrow = cx.node(ext.a);
    if u32::from(narrow.width) < rot.width.trailing_zeros() {
        return Ok(skip);
    }
    let mask = u64::from(rot.width - 1);
    let (inner, mut flips, bias) = match narrow.op {
        OpCode::Sub if cx.is_const(narrow.a) => {
            let k = cx.const_val(narrow.a).unwrap().limbs()[0];
            (narrow.b, mask, k.wrapping_add(1) & mask)
        }
        OpCode::Add if cx.is_const(narrow.b) => {
            let k = cx.const_val(narrow.b).unwrap().limbs()[0];
            (narrow.a, 0, k & mask)
        }
        _ => (ext.a, 0, 0),
    };
    let xor = cx.node(inner);
    let low = if xor.op == OpCode::Xor
        && let Some(k) = cx.const_val(xor.b)
    {
        flips ^= k.limbs()[0] & mask;
        cx.node(xor.a)
    } else {
        xor
    };
    if low.op != OpCode::Extract || low.b != 0 || cx.wid(low.a) != rot.width {
        return Ok(skip);
    }
    let w = cx.width_of(n);
    let before = cx.len() as u32;
    let e = r.build(cx, |cx| {
        let mut count = low.a;
        if flips != 0 {
            let k = cx.mk_const(&BitVec::wrapping_from_u64(w, flips))?;
            count = cx.c_bin(BinOp::Xor, count, k)?;
        }
        if bias != 0 {
            let k = cx.mk_const(&BitVec::wrapping_from_u64(w, bias))?;
            count = cx.c_bin(BinOp::Add, count, k)?;
        }
        let op = if rot.op == OpCode::RotL {
            BinOp::RotL
        } else {
            BinOp::RotR
        };
        cx.c_bin(op, rot.a, count)
    })?;
    finish(
        r,
        cx,
        PassKind::Compares,
        n,
        e,
        before,
        &[low.a, rot.a],
        Fin::FINAL,
    )
}

/// Does `p == k` force a variable rotation to agree with the other arm?
/// At power-of-two widths W only log2(W) low bits of the count matter.
/// Evaluate in Z/WZ, stopping at the tested expression even when it is
/// itself a large opaque word. Every traversed operation respects that quotient.
fn rotation_at(
    r: &mut Runner<'_, '_>,
    cx: &Context,
    mut p: u32,
    k: u32,
    held: u32,
    other: u32,
) -> Result<bool, Stop> {
    let rot = cx.node(other);
    if !matches!(rot.op, OpCode::RotL | OpCode::RotR) || !rot.width.is_power_of_two() {
        return Ok(false);
    }
    let mask = u64::from(rot.width - 1);
    let needed = rot.width.trailing_zeros() as u16;
    let left = |op, count: u64| {
        if op == OpCode::RotL {
            count & mask
        } else {
            count.wrapping_neg() & mask
        }
    };
    let target = if held == rot.a {
        0
    } else {
        let arm = cx.node(held);
        if !matches!(arm.op, OpCode::RotL | OpCode::RotR) || arm.a != rot.a {
            return Ok(false);
        }
        let Some(count) = cx.const_val(arm.b) else {
            return Ok(false);
        };
        left(arm.op, count.limbs()[0])
    };
    let mut known = crate::hash::IdMap::<u32, u64>::default();
    let low = cx.const_val(k).unwrap().limbs()[0] & mask;
    // The test may spell its low bits as a truncation, mask, or both.
    for _ in 0..MAX_PEEL {
        let n = cx.node(p);
        if n.width < needed {
            break;
        }
        r.meter.charge(Counter::PassWork, 1)?;
        known.insert(p, low);
        match n.op {
            OpCode::Zext | OpCode::Sext => p = n.a,
            OpCode::Extract if n.b == 0 => p = n.a,
            OpCode::And
                if cx
                    .const_val(n.b)
                    .is_some_and(|v| v.limbs()[0] & mask == mask) =>
            {
                p = n.a
            }
            _ => break,
        }
    }
    let mut stack = vec![(rot.b, false)];
    let mut visits = 0;
    while let Some((id, done)) = stack.pop() {
        if known.contains_key(&id) {
            continue;
        }
        let n = cx.node(id);
        if !done {
            if visits == MAX_ARM || n.width < needed {
                return Ok(false);
            }
            visits += 1;
            r.meter.charge(Counter::PassWork, 1)?;
            if let Some(v) = cx.const_val(id) {
                known.insert(id, v.limbs()[0] & mask);
                continue;
            }
            stack.push((id, true));
            match n.op {
                OpCode::Neg | OpCode::Not | OpCode::Zext | OpCode::Sext => {}
                OpCode::Extract if n.b == 0 => {}
                // Remainder by a multiple of W preserves the residue.
                OpCode::URem if cx.const_val(n.b).is_some_and(|v| v.limbs()[0] & mask == 0) => {}
                OpCode::Add
                | OpCode::Sub
                | OpCode::Mul
                | OpCode::And
                | OpCode::Or
                | OpCode::Xor => {
                    stack.push((n.b, false));
                }
                _ => return Ok(false),
            }
            stack.push((n.a, false));
            continue;
        }
        let a = known[&n.a];
        let v = match n.op {
            OpCode::Add => a.wrapping_add(known[&n.b]),
            OpCode::Sub => a.wrapping_sub(known[&n.b]),
            OpCode::Mul => a.wrapping_mul(known[&n.b]),
            OpCode::And => a & known[&n.b],
            OpCode::Or => a | known[&n.b],
            OpCode::Xor => a ^ known[&n.b],
            OpCode::Neg => a.wrapping_neg(),
            OpCode::Not => !a,
            OpCode::Zext | OpCode::Sext | OpCode::Extract | OpCode::URem => a,
            _ => unreachable!(),
        };
        known.insert(id, v & mask);
    }
    Ok(left(rot.op, known[&rot.b]) == target)
}

/// The one value `select(c, t, f)` takes, when it is one:
///
/// - arms that read `c` (a flag a `setcc` and a carry both spell): `t` with `c` true and `f`
///   with `c` false, when they come out alike (`select(c, zext(c), zext(c) + 1)` is 1);
/// - a value chosen by a test of `p` against a constant `k`: the arm taken when `p != k`,
///   when with `p` at `k` it is the other arm (a shift's flags by its count, `count != 0 ?
///   r == 0 : x == 0`, with `x << 0` being `x`; the shift's result itself likewise).
///
enum ExactBits {
    Exact(u32, BitVec, BitVec),
    Conflict,
    Unknown,
}

/// Peels exact bit-selecting operations from `(u & mask) == val` (invariant: `(val & !mask) == 0`).
/// Every step is a strict bidirectional equivalence.
fn peel_exact_bits(cx: &Context, mut u: u32, mut mask: BitVec, mut val: BitVec) -> ExactBits {
    use crate::facts::known::{bv_and, bv_lshr, bv_not, bv_shl, low_mask};
    for _ in 0..8 {
        if mask.is_zero() {
            return if val.is_zero() {
                ExactBits::Exact(u, mask, val)
            } else {
                ExactBits::Conflict
            };
        }
        if !bv_and(&val, &bv_not(&mask)).is_zero() {
            return ExactBits::Conflict;
        }
        if let Some(cv) = cx.const_val(u) {
            return if bv_and(&cv, &mask) == val {
                ExactBits::Exact(u, BitVec::zero(mask.width()), BitVec::zero(mask.width()))
            } else {
                ExactBits::Conflict
            };
        }
        let n = cx.node(u);
        let uw = cx.width_of(u);
        match n.op {
            OpCode::Not => {
                val = bv_and(&bv_not(&val), &mask);
                u = n.a;
            }
            OpCode::Xor => {
                let pair = match (cx.const_val(n.a), cx.const_val(n.b)) {
                    (None, Some(k)) => Some((n.a, k)),
                    (Some(k), None) => Some((n.b, k)),
                    _ => None,
                };
                if let Some((a, k)) = pair {
                    val = bv_and(&BitVec::bin_unchecked(BinOp::Xor, &val, &k), &mask);
                    u = a;
                } else {
                    break;
                }
            }
            OpCode::And => {
                let pair = match (cx.const_val(n.a), cx.const_val(n.b)) {
                    (None, Some(k)) => Some((n.a, k)),
                    (Some(k), None) => Some((n.b, k)),
                    _ => None,
                };
                if let Some((a, k)) = pair {
                    if !bv_and(&val, &bv_not(&k)).is_zero() {
                        return ExactBits::Conflict;
                    }
                    mask = bv_and(&mask, &k);
                    val = bv_and(&val, &k);
                    u = a;
                } else {
                    break;
                }
            }
            OpCode::Or => {
                let pair = match (cx.const_val(n.a), cx.const_val(n.b)) {
                    (None, Some(k)) => Some((n.a, k)),
                    (Some(k), None) => Some((n.b, k)),
                    _ => None,
                };
                if let Some((a, k)) = pair {
                    if !bv_and(&bv_and(&mask, &k), &bv_not(&val)).is_zero() {
                        return ExactBits::Conflict;
                    }
                    let nk = bv_not(&k);
                    mask = bv_and(&mask, &nk);
                    val = bv_and(&val, &nk);
                    u = a;
                } else {
                    break;
                }
            }
            OpCode::Extract => {
                let sw = cx.width_of(n.a);
                if sw.bits() > 512 || n.b + u32::from(uw.bits()) > u32::from(sw.bits()) {
                    break;
                }
                let Ok(m_w) = mask.zext(sw) else { break };
                let Ok(v_w) = val.zext(sw) else { break };
                mask = bv_shl(&m_w, n.b);
                val = bv_shl(&v_w, n.b);
                u = n.a;
            }
            OpCode::Zext => {
                let sw = cx.width_of(n.a);
                let hi = bv_not(&low_mask(uw, u32::from(sw.bits())));
                if !bv_and(&val, &hi).is_zero() {
                    return ExactBits::Conflict;
                }
                let Ok(m_s) = mask.extract(0, sw) else { break };
                let Ok(v_s) = val.extract(0, sw) else { break };
                mask = m_s;
                val = v_s;
                u = n.a;
            }
            OpCode::LShr => {
                let Some(s) = cx
                    .const_val(n.b)
                    .and_then(|k| k.to_u64())
                    .and_then(|k| u32::try_from(k).ok())
                    .filter(|&s| s < u32::from(uw.bits()))
                else {
                    break;
                };
                let hi = bv_not(&low_mask(uw, u32::from(uw.bits()) - s));
                if !bv_and(&val, &hi).is_zero() {
                    return ExactBits::Conflict;
                }
                mask = bv_shl(&mask, s);
                val = bv_shl(&val, s);
                u = n.a;
            }
            OpCode::Shl => {
                let Some(s) = cx
                    .const_val(n.b)
                    .and_then(|k| k.to_u64())
                    .and_then(|k| u32::try_from(k).ok())
                    .filter(|&s| s < u32::from(uw.bits()))
                else {
                    break;
                };
                let lo = low_mask(uw, s);
                if !bv_and(&val, &lo).is_zero() {
                    return ExactBits::Conflict;
                }
                mask = bv_lshr(&mask, s);
                val = bv_lshr(&val, s);
                u = n.a;
            }
            _ => break,
        }
    }
    if cx.wid(u) <= 512 {
        ExactBits::Exact(u, mask, val)
    } else {
        ExactBits::Unknown
    }
}

/// Extracts exact bit-mask equality constraints from `u == k` (returns `Some(true)` if fully
/// decomposed, `Some(false)` on contradiction, `None` if not an exact bit-slice test).
fn extract_eq_const_bits(
    cx: &Context,
    u: u32,
    k: BitVec,
    out: &mut Vec<(u32, BitVec, BitVec)>,
    depth: u8,
) -> Option<bool> {
    if depth > 12 || cx.wid(u) > 512 {
        return None;
    }
    let n = cx.node(u);
    if k.is_zero() && n.op == OpCode::Or {
        let mark = out.len();
        match extract_eq_const_bits(cx, n.a, k, out, depth + 1) {
            Some(false) => return Some(false),
            Some(true) => match extract_eq_const_bits(cx, n.b, k, out, depth + 1) {
                Some(res) => return Some(res),
                None => {
                    out.truncate(mark);
                    return None;
                }
            },
            None => {
                out.truncate(mark);
                return None;
            }
        }
    }
    if k.is_ones() && n.op == OpCode::And {
        let mark = out.len();
        match extract_eq_const_bits(cx, n.a, k, out, depth + 1) {
            Some(false) => return Some(false),
            Some(true) => match extract_eq_const_bits(cx, n.b, k, out, depth + 1) {
                Some(res) => return Some(res),
                None => {
                    out.truncate(mark);
                    return None;
                }
            },
            None => {
                out.truncate(mark);
                return None;
            }
        }
    }
    match peel_exact_bits(cx, u, BitVec::ones(k.width()), k) {
        ExactBits::Conflict => Some(false),
        ExactBits::Exact(base, m, v) => {
            if !m.is_zero() {
                out.push((base, m, v));
            }
            Some(true)
        }
        ExactBits::Unknown => None,
    }
}

/// Extracts exact bit-mask constraints from a 1-bit guard `leaf == want_eq`.
fn extract_bit_constraints(
    cx: &Context,
    leaf: u32,
    want_eq: bool,
    out: &mut Vec<(u32, BitVec, BitVec)>,
    depth: u8,
) -> Option<bool> {
    use crate::facts::known::bv_shl;
    if depth > 12 || cx.wid(leaf) != 1 {
        return None;
    }
    if let Some(cv) = cx.const_val(leaf) {
        return Some((cv.to_u64() == Some(1)) == want_eq);
    }
    let n = cx.node(leaf);
    match n.op {
        OpCode::Not => extract_bit_constraints(cx, n.a, !want_eq, out, depth + 1),
        OpCode::And if want_eq => {
            let mark = out.len();
            match extract_bit_constraints(cx, n.a, true, out, depth + 1) {
                Some(false) => Some(false),
                Some(true) => match extract_bit_constraints(cx, n.b, true, out, depth + 1) {
                    Some(res) => Some(res),
                    None => {
                        out.truncate(mark);
                        None
                    }
                },
                None => {
                    out.truncate(mark);
                    None
                }
            }
        }
        OpCode::Or if !want_eq => {
            let mark = out.len();
            match extract_bit_constraints(cx, n.a, false, out, depth + 1) {
                Some(false) => Some(false),
                Some(true) => match extract_bit_constraints(cx, n.b, false, out, depth + 1) {
                    Some(res) => Some(res),
                    None => {
                        out.truncate(mark);
                        None
                    }
                },
                None => {
                    out.truncate(mark);
                    None
                }
            }
        }
        OpCode::Extract => {
            let sw = cx.width_of(n.a);
            if sw.bits() > 512 || n.b >= u32::from(sw.bits()) {
                return None;
            }
            let m = bv_shl(&BitVec::one(sw), n.b);
            let v = if want_eq { m } else { BitVec::zero(sw) };
            out.push((n.a, m, v));
            Some(true)
        }
        OpCode::Eq if want_eq => match (cx.const_val(n.a), cx.const_val(n.b)) {
            (None, Some(k)) => extract_eq_const_bits(cx, n.a, k, out, depth + 1),
            (Some(k), None) => extract_eq_const_bits(cx, n.b, k, out, depth + 1),
            _ => None,
        },
        OpCode::Ne if !want_eq => match (cx.const_val(n.a), cx.const_val(n.b)) {
            (None, Some(k)) => extract_eq_const_bits(cx, n.a, k, out, depth + 1),
            (Some(k), None) => extract_eq_const_bits(cx, n.b, k, out, depth + 1),
            _ => None,
        },
        _ => None,
    }
}

/// Coalesces conjunctions (`And`) or disjunctions (`Or`) of exact bit-slice tests on the same
/// variable into a single `(x & M) == V` / `x == V` / `extract<lo, len>(x) == V` (or `!=` for `Or`),
/// collapsing complete/partial bit-slice guards like 32-bit extract chains before SAT.
fn coalesce_bit_slices(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
) -> Result<Option<Step>, Stop> {
    use crate::facts::known::{bv_and, bv_lshr, bv_or, bv_xor, low_mask, trailing_zeros};
    let node = cx.node(n);
    if cx.wid(n) != 1 || !matches!(node.op, OpCode::And | OpCode::Or) {
        return Ok(None);
    }
    let want_eq = node.op == OpCode::And;
    // Flatten `And` (resp. `Or`) spine, plus De Morgan `~(a | b)` inside `And` (and `~(a & b)` inside `Or`).
    let mut leaves: Vec<(u32, bool)> = Vec::new();
    let mut stack: Vec<(u32, bool)> = vec![(node.b, want_eq), (node.a, want_eq)];
    while let Some((cur, pol)) = stack.pop() {
        let cn = cx.node(cur);
        if cn.op == OpCode::Not && leaves.len() + stack.len() < 64 {
            stack.push((cn.a, !pol));
        } else if ((cn.op == OpCode::And && pol) || (cn.op == OpCode::Or && !pol))
            && leaves.len() + stack.len() + 2 <= 64
        {
            stack.push((cn.b, pol));
            stack.push((cn.a, pol));
        } else {
            leaves.push((cur, pol));
        }
    }
    if leaves.len() < 2 {
        return Ok(None);
    }
    // Map each base variable `x -> (mask, val, merged_leaf_count)`.
    let mut groups: Vec<(u32, BitVec, BitVec, usize)> = Vec::new();
    let mut residuals: Vec<(u32, bool)> = Vec::new();
    let mut tmp: Vec<(u32, BitVec, BitVec)> = Vec::new();
    let mut conflict = false;
    let mut total_matched_leaves = 0usize;
    for &(leaf, pol) in &leaves {
        tmp.clear();
        match extract_bit_constraints(cx, leaf, pol, &mut tmp, 0) {
            Some(false) => {
                conflict = true;
                break;
            }
            Some(true) => {
                total_matched_leaves += 1;
                for (base, m, v) in tmp.drain(..) {
                    if let Some(g) = groups.iter_mut().find(|g| g.0 == base) {
                        let overlap = bv_and(&g.1, &m);
                        if !bv_and(&overlap, &bv_xor(&g.2, &v)).is_zero() {
                            conflict = true;
                            break;
                        }
                        g.1 = bv_or(&g.1, &m);
                        g.2 = bv_or(&g.2, &v);
                        g.3 += 1;
                    } else {
                        groups.push((base, m, v, 1));
                    }
                }
                if conflict {
                    break;
                }
            }
            None => residuals.push((leaf, pol)),
        }
    }
    if conflict {
        let before = cx.len() as u32;
        let c = bool_const(r, cx, !want_eq)?;
        return finish(r, cx, PassKind::Compares, n, c, before, &[], Fin::FINAL).map(Some);
    }
    let any_merged = groups.iter().any(|g| g.3 >= 2) || total_matched_leaves > groups.len();
    if !any_merged {
        return Ok(None);
    }
    let before = cx.len() as u32;
    let cmp_op = if want_eq { CmpOp::Eq } else { CmpOp::Ne };
    let join_op = if want_eq { BinOp::And } else { BinOp::Or };
    let mut terms: Vec<u32> = Vec::with_capacity(groups.len() + residuals.len());
    let mut stops: Vec<u32> = Vec::with_capacity(groups.len() + residuals.len());
    for (base, mask, val, _) in groups {
        if mask.is_zero() {
            continue;
        }
        stops.push(base);
        let w = mask.width();
        let cmp = r.build(cx, |cx| {
            if mask.is_ones() {
                let kv = cx.mk_const(&val)?;
                cx.c_cmp(cmp_op, base, kv)
            } else {
                let tz = trailing_zeros(&mask);
                let shifted = bv_lshr(&mask, tz);
                let len = crate::facts::known::count_ones(&mask);
                if len < u32::from(w.bits())
                    && shifted == low_mask(w, len)
                    && let Ok(sw) = Width::new(len as u16)
                {
                    let ext = cx.c_extract(base, tz as u16, len as u16)?;
                    if len == 1 {
                        let v1 = bv_lshr(&val, tz).extract(0, Width::W1).unwrap();
                        let want1 = (v1.to_u64() == Some(1)) == want_eq;
                        if want1 {
                            Ok(ext)
                        } else {
                            cx.c_un(UnOp::Not, ext)
                        }
                    } else {
                        let v_s = bv_lshr(&val, tz).extract(0, sw).unwrap();
                        let kv = cx.mk_const(&v_s)?;
                        cx.c_cmp(cmp_op, ext, kv)
                    }
                } else {
                    let km = cx.mk_const(&mask)?;
                    let masked = cx.c_bin(BinOp::And, base, km)?;
                    let kv = cx.mk_const(&val)?;
                    cx.c_cmp(cmp_op, masked, kv)
                }
            }
        })?;
        terms.push(cmp);
    }
    for (leaf, pol) in residuals {
        stops.push(leaf);
        let t = if pol == want_eq {
            leaf
        } else {
            r.build(cx, |cx| cx.c_un(UnOp::Not, leaf))?
        };
        terms.push(t);
    }
    if terms.is_empty() {
        let c = bool_const(r, cx, want_eq)?;
        return finish(r, cx, PassKind::Compares, n, c, before, &[], Fin::FINAL).map(Some);
    }
    terms.sort_by(|&a, &b| cx.order(a, b));
    let mut e = terms[0];
    for &t in &terms[1..] {
        e = r.build(cx, |cx| cx.c_bin(join_op, e, t))?;
    }
    stops.sort_unstable();
    stops.dedup();
    finish(r, cx, PassKind::Compares, n, e, before, &stops, Fin::FINAL).map(Some)
}

/// Only one value: a select with its arms rewritten is no smaller, and the commit rule would
/// take it on one run and not another.
fn one_value(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    c: u32,
    t: u32,
    f: u32,
) -> Result<Option<u32>, Stop> {
    let with = |r: &mut Runner<'_, '_>, cx: &mut Context, e: u32, from: u32, to: u32| {
        let mut repl = crate::hash::IdMap::default();
        repl.insert(from, to);
        r.build(cx, |cx| Ok(cx.substitute_visible_ids(&[e], &repl)?[0]))
    };
    if reads(cx, t, c) || reads(cx, f, c) {
        let one = bool_const(r, cx, true)?;
        let zero = bool_const(r, cx, false)?;
        let t2 = with(r, cx, t, c, one)?;
        let f2 = with(r, cx, f, c, zero)?;
        if t2 == f2 {
            return Ok(Some(t2));
        }
    }
    // (Of any width: the arm in place of the select is the select's nodes fewer, and the
    // commit rule weighs what it shares with the code around it. A shift's flags are often
    // met after their select has been taken out of the comparisons, `select(count != 0, x
    // << count, x) == 0`.)
    let cn = cx.node(c);
    if !matches!(cn.op, OpCode::Eq | OpCode::Ne) {
        return Ok(None);
    }
    let (p, k) = match (cx.const_val(cn.a), cx.const_val(cn.b)) {
        (None, Some(_)) => (cn.a, cn.b),
        (Some(_), None) => (cn.b, cn.a),
        _ => return Ok(None),
    };
    let (held, other) = if cn.op == OpCode::Eq { (t, f) } else { (f, t) };
    if rotation_at(r, cx, p, k, held, other)? {
        return Ok(Some(other));
    }
    // The value tested, and the same value as the arm may spell it: a test of the low bits
    // `trunc<n>(y)` is of `y & (2^n − 1)` too (the count of a shift, tested at its own
    // width and used at the word's).
    let mut repl = crate::hash::IdMap::default();
    if reads(cx, other, p) {
        repl.insert(p, k);
    }
    let pn = cx.node(p);
    if pn.op == OpCode::Extract
        && pn.b == 0
        && pn.width < 64
        && let Some(kv) = cx.const_val(k).and_then(|v| v.to_u64())
    {
        let (y, low) = (pn.a, (1u64 << pn.width) - 1);
        let mut seen = crate::hash::IdMap::<u32, ()>::default();
        let mut todo = vec![other];
        let mut masks = Vec::new();
        while let Some(v) = todo.pop() {
            if v < y || seen.insert(v, ()).is_some() || seen.len() > MAX_ARM || cx.is_opaque_call(v)
            {
                continue;
            }
            let vn = cx.node(v);
            let masked =
                |a: u32, b: u32| a == y && cx.const_val(b).and_then(|c| c.to_u64()) == Some(low);
            if vn.op == OpCode::And && (masked(vn.a, vn.b) || masked(vn.b, vn.a)) {
                masks.push(v);
                continue;
            }
            todo.extend(vn.children());
        }
        for m in masks {
            let w_m = cx.width_of(m);
            let to = r.build(cx, |cx| cx.mk_const(&BitVec::wrapping_from_u64(w_m, kv)))?;
            repl.insert(m, to);
        }
    }
    if repl.is_empty() {
        return Ok(None);
    }
    let at = r.build(cx, |cx| Ok(cx.substitute_visible_ids(&[other], &repl)?[0]))?;
    Ok((at == held).then_some(other))
}

fn order_step(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let before = cx.len() as u32;
    match super::order::decide(r, cx, n)? {
        Some((e, atoms, fin)) => finish(r, cx, PassKind::Compares, n, e, before, &atoms, fin),
        None => Ok(Step::Normal(Fin::FINAL)),
    }
}

/// Returns `Some(j)` when `k == 2^j - 1` (`0 < j < w`).
fn low_mask_bits(k: &BitVec) -> Option<u16> {
    if k.is_zero() || k.is_ones() {
        return None;
    }
    if !BitVec::bin_unchecked(BinOp::And, k, &inc(k)).is_zero() {
        return None;
    }
    let j = BitVec::un_unchecked(UnOp::Popcnt, k).to_u64()?;
    let j = u16::try_from(j).ok()?;
    (j > 0 && j < k.width().bits()).then_some(j)
}

/// Helper for Upgrade 3: attempts to narrow a comparison `n` of masked arithmetic
/// (`((a + k) & M_j) op c` or `(a & M_j) op (b & M_j)`) to width `j`, returning `(expr, stops)`.
/// Leaves bare `(x & M_j) op c` untouched to preserve canonical FP magnitude tests (`x & ~sign`).
fn try_narrow_masked_expr(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    before: u32,
) -> Result<Option<(u32, Vec<u32>)>, Stop> {
    let node = cx.node(n);
    let Some(cmp) = node.op.as_cmp() else {
        return Ok(None);
    };
    if !matches!(cmp, CmpOp::Eq | CmpOp::Ne | CmpOp::Ult | CmpOp::Ule) {
        return Ok(None);
    }
    let w = cx.width_of(node.a);
    if w.bits() <= 1 {
        return Ok(None);
    }
    let split_low_mask = |cx: &Context, id: u32| -> Option<(u32, u16)> {
        let nd = cx.node(id);
        if nd.op != OpCode::And {
            return None;
        }
        if let Some(k) = cx.const_val(nd.b)
            && let Some(j) = low_mask_bits(&k)
        {
            return Some((nd.a, j));
        }
        if let Some(k) = cx.const_val(nd.a)
            && let Some(j) = low_mask_bits(&k)
        {
            return Some((nd.b, j));
        }
        None
    };

    // Case A: `(a & M_j) op (b & M_j)` -> `extract<0, j>(a) op extract<0, j>(b)`.
    if let (Some((a, ja)), Some((b, jb))) = (split_low_mask(cx, node.a), split_low_mask(cx, node.b))
        && ja == jb
    {
        let ea = r.build(cx, |cx| cx.c_extract(a, 0, ja))?;
        let eb = r.build(cx, |cx| cx.c_extract(b, 0, jb))?;
        let e = r.build(cx, |cx| cx.c_cmp(cmp, ea, eb))?;
        let mut stops = vec![a, b];
        stops.retain(|&id| id < before);
        stops.sort_unstable();
        stops.dedup();
        return Ok(Some((e, stops)));
    }

    // Case B: `(inner & M_j) op c` (or `c op (inner & M_j)`) where `c < 2^j` and `inner` is an
    // arithmetic/bitwise op with a constant whose narrowing drops the wide mask.
    let (inner, j, c_val, inner_lhs) = if let (Some((inner, j)), Some(c)) =
        (split_low_mask(cx, node.a), cx.const_val(node.b))
    {
        (inner, j, c, true)
    } else if let (Some(c), Some((inner, j))) = (cx.const_val(node.a), split_low_mask(cx, node.b)) {
        (inner, j, c, false)
    } else {
        return Ok(None);
    };
    let Ok(jw) = Width::new(j) else {
        return Ok(None);
    };
    let mask_j = dec(&BitVec::bin_unchecked(
        BinOp::Shl,
        &one(w),
        &BitVec::wrapping_from_u64(w, u64::from(j)),
    ));
    if ult(&mask_j, &c_val) {
        return Ok(None);
    }
    let Ok(c_narrow) = c_val.trunc(jw) else {
        return Ok(None);
    };
    let in_node = cx.node(inner);
    let mut stops = Vec::with_capacity(2);
    let narrowed = match in_node.op {
        OpCode::Add | OpCode::Sub | OpCode::Mul | OpCode::Xor | OpCode::Or => {
            let bin = in_node.op.as_bin().expect("binary op");
            if let Some(k) = cx.const_val(in_node.b) {
                let Ok(kn) = k.trunc(jw) else {
                    return Ok(None);
                };
                stops.push(in_node.a);
                let a_n = r.build(cx, |cx| cx.c_extract(in_node.a, 0, j))?;
                let k_n = r.build(cx, |cx| cx.mk_const(&kn))?;
                r.build(cx, |cx| cx.c_bin(bin, a_n, k_n))?
            } else if let Some(k) = cx.const_val(in_node.a) {
                let Ok(kn) = k.trunc(jw) else {
                    return Ok(None);
                };
                stops.push(in_node.b);
                let b_n = r.build(cx, |cx| cx.c_extract(in_node.b, 0, j))?;
                let k_n = r.build(cx, |cx| cx.mk_const(&kn))?;
                r.build(cx, |cx| cx.c_bin(bin, k_n, b_n))?
            } else {
                return Ok(None);
            }
        }
        OpCode::Neg | OpCode::Not => {
            let un = in_node.op.as_un().expect("unary op");
            stops.push(in_node.a);
            let a_n = r.build(cx, |cx| cx.c_extract(in_node.a, 0, j))?;
            r.build(cx, |cx| cx.c_un(un, a_n))?
        }
        _ => return Ok(None),
    };
    let kc = r.build(cx, |cx| cx.mk_const(&c_narrow))?;
    let e = r.build(cx, |cx| {
        if inner_lhs {
            cx.c_cmp(cmp, narrowed, kc)
        } else {
            cx.c_cmp(cmp, kc, narrowed)
        }
    })?;
    stops.retain(|&id| id < before);
    stops.sort_unstable();
    stops.dedup();
    Ok(Some((e, stops)))
}

/// A common multiplier and the two remaining operands, in comparison order.
fn common_product_factor(cx: &Context, a: u32, b: u32) -> Option<(u32, u32, u32)> {
    let (a, b) = (cx.node(a), cx.node(b));
    if a.op != OpCode::Mul || b.op != OpCode::Mul {
        return None;
    }
    for (k, x) in [(a.a, a.b), (a.b, a.a)] {
        if k == b.a {
            return Some((k, x, b.b));
        }
        if k == b.b {
            return Some((k, x, b.a));
        }
    }
    None
}

/// Multiplying by an odd number times (2^t) preserves equality of exactly the low W-t bits.
fn compare_products(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    cmp: CmpOp,
) -> Result<Step, Stop> {
    let node = cx.node(n);
    let w = cx.wid(node.a);
    let (a, b) = (cx.node(node.a), cx.node(node.b));
    let (x, y, t, fin) = if let Some((k, x, y)) = common_product_factor(cx, node.a, node.b) {
        let (known, fin) = super::known(r, cx, k)?;
        let Some(known) = known else {
            return Ok(Step::Normal(fin.unchanged()));
        };
        let t = crate::facts::known::trailing_zeros(&known.maybe_one()) as u16;
        if t < w && known.bit(t) != Some(true) {
            return Ok(Step::Normal(fin.unchanged()));
        }
        (x, y, t, fin)
    } else if a.op == OpCode::Shl
        && b.op == OpCode::Shl
        && a.b == b.b
        && let Some(s) = cx.const_val(a.b).and_then(|v| v.to_u64())
    {
        (a.a, b.a, s.min(u64::from(w)) as u16, Fin::FINAL)
    } else {
        return Ok(Step::Normal(Fin::FINAL));
    };
    let before = cx.len() as u32;
    let e = if t == w {
        bool_const(r, cx, cmp == CmpOp::Eq)?
    } else {
        r.build(cx, |cx| {
            let a = cx.c_extract(x, 0, w - t)?;
            let b = cx.c_extract(y, 0, w - t)?;
            cx.c_cmp(cmp, a, b)
        })?
    };
    super::finish_with(r, cx, PassKind::Compares, n, e, before, &[x, y], fin, true)
}

/// Packing a common set of bits preserves their unsigned order and their equality.
fn compare_packed(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    cmp: CmpOp,
) -> Result<Step, Stop> {
    let node = cx.node(n);
    let (a, b) = (cx.node(node.a), cx.node(node.b));
    let mask = if a.op == OpCode::Pext
        && (b.op == OpCode::Pext && b.b == a.b || cx.const_val(node.b).is_some_and(|v| v.is_zero()))
    {
        a.b
    } else if b.op == OpCode::Pext && cx.const_val(node.a).is_some_and(|v| v.is_zero()) {
        b.b
    } else {
        return Ok(Step::Normal(Fin::FINAL));
    };
    let x = if a.op == OpCode::Pext { a.a } else { node.a };
    let y = if b.op == OpCode::Pext { b.a } else { node.b };
    // The usual cost check counts live parent edges. A packed word can also be a
    // separate output with no other parent, in which case it must stay alive.
    if !super::alone(r)
        && [node.a, node.b]
            .into_iter()
            .any(|id| cx.node(id).op == OpCode::Pext && r.life.live_roots.contains(&id))
    {
        return Ok(Step::Normal(Fin::PROVISIONAL));
    }
    let before = cx.len() as u32;
    let e = r.build(cx, |cx| {
        let left = cx.c_bin(BinOp::And, x, mask)?;
        let right = cx.c_bin(BinOp::And, y, mask)?;
        cx.c_cmp(cmp, left, right)
    })?;
    super::finish_with(
        r,
        cx,
        PassKind::Compares,
        n,
        e,
        before,
        &[x, y, mask],
        Fin::FINAL,
        true,
    )
}

/// Mod-`2^j` comparison narrowing, including comparisons through common products and masks.
fn narrow_masked_compare(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let node = cx.node(n);
    if let Some(cmp @ (CmpOp::Eq | CmpOp::Ne | CmpOp::Ult | CmpOp::Ule)) = node.op.as_cmp() {
        let (a, b) = (cx.node(node.a).op, cx.node(node.b).op);
        if a == OpCode::Pext || b == OpCode::Pext {
            return compare_packed(r, cx, n, cmp);
        }
        if matches!(cmp, CmpOp::Eq | CmpOp::Ne) && a == b && matches!(a, OpCode::Mul | OpCode::Shl)
        {
            return compare_products(r, cx, n, cmp);
        }
    }
    let before = cx.len() as u32;
    let Some((e, stops)) = try_narrow_masked_expr(r, cx, n, before)? else {
        return Ok(Step::Normal(Fin::FINAL));
    };
    finish(r, cx, PassKind::Compares, n, e, before, &stops, Fin::FINAL)
}

/// Upgrade 4: Fact-guarded 2-operand masked borrow comparison.
///
/// When `Facts` prove bits `k..w` of both `x` and `y` are known zero (`x < 2^k` and `y < 2^k`
/// with `0 < k < w`), every bit `b ∈ k..w` of `x - y` is `1` iff `x <u y` (borrow out of `k`-bit
/// subtraction) and `0` iff `y <=u x`.
fn masked_borrow_compare(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let node = cx.node(n);
    let candidate = match node.op {
        OpCode::Extract if node.width == 1 => {
            let b = u16::try_from(node.b).ok();
            b.map(|b| (node.a, b, false))
        }
        OpCode::Slt if cx.const_val(node.b).is_some_and(|v| v.is_zero()) => {
            let w = cx.wid(node.a);
            (w > 1).then_some((node.a, w - 1, false))
        }
        OpCode::Sle if cx.const_val(node.a).is_some_and(|v| v.is_zero()) => {
            let w = cx.wid(node.b);
            (w > 1).then_some((node.b, w - 1, true))
        }
        OpCode::Eq | OpCode::Ne => {
            let non_zero = if cx.const_val(node.b).is_some_and(|v| v.is_zero()) {
                Some(node.a)
            } else if cx.const_val(node.a).is_some_and(|v| v.is_zero()) {
                Some(node.b)
            } else {
                None
            };
            let inv = node.op == OpCode::Eq;
            non_zero.and_then(|lhs| {
                let ln = cx.node(lhs);
                match ln.op {
                    OpCode::And => {
                        let (src, mask_bv) = if let Some(m) = cx.const_val(ln.b) {
                            (ln.a, m)
                        } else {
                            let m = cx.const_val(ln.a)?;
                            (ln.b, m)
                        };
                        if mask_bv.is_zero() {
                            return None;
                        }
                        let tz = BitVec::un_unchecked(UnOp::Ctz, &mask_bv).to_u64()? as u16;
                        Some((src, tz, inv))
                    }
                    OpCode::LShr => {
                        let sh = cx.const_val(ln.b)?.to_u64()?;
                        let w = cx.wid(ln.a);
                        (sh > 0 && sh < u64::from(w)).then_some((ln.a, sh as u16, inv))
                    }
                    _ => None,
                }
            })
        }
        _ => None,
    };
    let Some((diff_id, min_bit, invert)) = candidate else {
        return Ok(Step::Normal(Fin::FINAL));
    };
    if min_bit == 0 {
        return Ok(Step::Normal(Fin::FINAL));
    }
    let dn = cx.node(diff_id);
    let w = cx.width_of(diff_id);
    if min_bit >= w.bits() {
        return Ok(Step::Normal(Fin::FINAL));
    }
    let (x, y) = if dn.op == OpCode::Sub {
        (dn.a, dn.b)
    } else if dn.op == OpCode::Add && cx.node(dn.b).op == OpCode::Neg {
        (dn.a, cx.node(dn.b).a)
    } else if dn.op == OpCode::Add && cx.node(dn.a).op == OpCode::Neg {
        (dn.b, cx.node(dn.a).a)
    } else {
        return Ok(Step::Normal(Fin::FINAL));
    };
    let (fx, fin_x) = super::facts(r, cx, x)?;
    let (fy, fin_y) = super::facts(r, cx, y)?;
    let (Some(fx), Some(fy)) = (fx, fy) else {
        return Ok(Step::Normal(Fin::FINAL));
    };
    let hi_mask = BitVec::un_unchecked(
        UnOp::Not,
        &dec(&BitVec::bin_unchecked(
            BinOp::Shl,
            &one(w),
            &BitVec::wrapping_from_u64(w, u64::from(min_bit)),
        )),
    );
    let x_hi_zero =
        BitVec::bin_unchecked(BinOp::And, &fx.known().known_zero(), &hi_mask) == hi_mask;
    let y_hi_zero =
        BitVec::bin_unchecked(BinOp::And, &fy.known().known_zero(), &hi_mask) == hi_mask;
    if !x_hi_zero || !y_hi_zero {
        return Ok(Step::Normal(Fin::FINAL));
    }
    let fin = fin_x.and(fin_y);
    let before = cx.len() as u32;
    let e = r.build(cx, |cx| {
        if invert {
            cx.c_cmp(CmpOp::Ule, y, x)
        } else {
            cx.c_cmp(CmpOp::Ult, x, y)
        }
    })?;
    let mut stops = vec![x, y];
    stops.sort_unstable();
    stops.dedup();
    finish(r, cx, PassKind::Compares, n, e, before, &stops, fin)
}

#[derive(Clone, Copy)]
enum LimbRef {
    Slice(u32, u16, u16),
    Const(BitVec),
}

fn limb_ref_of(cx: &Context, id: u32, signed: bool) -> Option<LimbRef> {
    if let Some(c) = cx.const_val(id) {
        return Some(LimbRef::Const(c));
    }
    let n = cx.node(id);
    match n.op {
        OpCode::Extract => {
            let off = u16::try_from(n.b).ok()?;
            Some(LimbRef::Slice(n.a, off, n.width))
        }
        OpCode::LShr if !signed => {
            let sh = cx.const_val(n.b)?.to_u64()?;
            let w = cx.wid(n.a);
            (sh > 0 && sh < u64::from(w)).then_some(LimbRef::Slice(n.a, sh as u16, w - sh as u16))
        }
        OpCode::AShr if signed => {
            let sh = cx.const_val(n.b)?.to_u64()?;
            let w = cx.wid(n.a);
            (sh > 0 && sh < u64::from(w)).then_some(LimbRef::Slice(n.a, sh as u16, w - sh as u16))
        }
        OpCode::And if !signed => {
            if let Some(k) = cx.const_val(n.b)
                && let Some(j) = low_mask_bits(&k)
            {
                return Some(LimbRef::Slice(n.a, 0, j));
            }
            if let Some(k) = cx.const_val(n.a)
                && let Some(j) = low_mask_bits(&k)
            {
                return Some(LimbRef::Slice(n.b, 0, j));
            }
            None
        }
        _ => None,
    }
}

fn combine_limbs(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    hi: LimbRef,
    lo: LimbRef,
    hi_w: u16,
    lo_w: u16,
) -> Result<Option<(u32, Option<u32>)>, Stop> {
    match (hi, lo) {
        (LimbRef::Slice(bx, hoff, hlen), LimbRef::Slice(by, loff, llen))
            if bx == by && hlen == hi_w && llen == lo_w && hoff == loff + lo_w =>
        {
            let total = hi_w + lo_w;
            let base_w = cx.wid(bx);
            if loff == 0 && total == base_w {
                Ok(Some((bx, Some(bx))))
            } else {
                let ex = r.build(cx, |cx| cx.c_extract(bx, loff, total))?;
                Ok(Some((ex, Some(bx))))
            }
        }
        (LimbRef::Const(ch), LimbRef::Const(cl)) => {
            let total = hi_w + lo_w;
            let Ok(tw) = Width::new(total) else {
                return Ok(None);
            };
            let Ok(hw) = Width::new(hi_w) else {
                return Ok(None);
            };
            let Ok(lw) = Width::new(lo_w) else {
                return Ok(None);
            };
            let (Some(ch_t), Some(cl_t)) = (ch.trunc(hw).ok(), cl.trunc(lw).ok()) else {
                return Ok(None);
            };
            let (Ok(ch_z), Ok(cl_z)) = (ch_t.zext(tw), cl_t.zext(tw)) else {
                return Ok(None);
            };
            let sh = BitVec::wrapping_from_u64(tw, u64::from(lo_w));
            let combined = BitVec::bin_unchecked(
                BinOp::Or,
                &BitVec::bin_unchecked(BinOp::Shl, &ch_z, &sh),
                &cl_z,
            );
            let k = r.build(cx, |cx| cx.mk_const(&combined))?;
            Ok(Some((k, None)))
        }
        _ => Ok(None),
    }
}

/// Upgrade 5: Lexicographic multi-limb comparison collapse:
/// - `(hi_a < hi_b) | ((hi_a == hi_b) & (lo_a <u/<=u lo_b))` -> `combined_a </<= combined_b`
/// - `(hi_a <= hi_b) & ((hi_a != hi_b) | (lo_a <u/<=u lo_b))` -> `combined_a </<= combined_b`
fn lex_limb_compare(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let node = cx.node(n);
    if node.width != 1 || !matches!(node.op, OpCode::Or | OpCode::And) {
        return Ok(Step::Normal(Fin::FINAL));
    }
    let is_or = node.op == OpCode::Or;
    let mut best_fin = Fin::FINAL;
    for (hi_side, compound_side) in [(node.a, node.b), (node.b, node.a)] {
        let cn = cx.node(compound_side);
        if (is_or && cn.op != OpCode::And) || (!is_or && cn.op != OpCode::Or) {
            continue;
        }
        let hn = cx.node(hi_side);
        let (hi_signed, hi_a, hi_b) = match (is_or, hn.op) {
            (true, OpCode::Ult) | (false, OpCode::Ule) => (false, hn.a, hn.b),
            (true, OpCode::Slt) | (false, OpCode::Sle) => (true, hn.a, hn.b),
            _ => continue,
        };
        let eq_op = if is_or { OpCode::Eq } else { OpCode::Ne };
        for (eq_side, lo_side) in [(cn.a, cn.b), (cn.b, cn.a)] {
            let en = cx.node(eq_side);
            if en.op != eq_op {
                continue;
            }
            let same_hi = (en.a == hi_a && en.b == hi_b) || (en.a == hi_b && en.b == hi_a);
            if !same_hi {
                continue;
            }
            let ln = cx.node(lo_side);
            let (lo_strict, lo_a, lo_b) = match ln.op {
                OpCode::Ult => (true, ln.a, ln.b),
                OpCode::Ule => (false, ln.a, ln.b),
                _ => continue,
            };
            let (Some(h_ref_a), Some(h_ref_b)) = (
                limb_ref_of(cx, hi_a, hi_signed),
                limb_ref_of(cx, hi_b, hi_signed),
            ) else {
                continue;
            };
            let (Some(l_ref_a), Some(l_ref_b)) =
                (limb_ref_of(cx, lo_a, false), limb_ref_of(cx, lo_b, false))
            else {
                continue;
            };
            let hi_w = match (h_ref_a, h_ref_b) {
                (LimbRef::Slice(_, _, w), _) | (_, LimbRef::Slice(_, _, w)) => w,
                _ => continue,
            };
            let lo_w = match (l_ref_a, l_ref_b) {
                (LimbRef::Slice(_, _, w), _) | (_, LimbRef::Slice(_, _, w)) => w,
                _ => continue,
            };
            let const_ok = |rf: LimbRef, sw: u16, signed_hi: bool| -> bool {
                let LimbRef::Const(c) = rf else {
                    return true;
                };
                if c.width().bits() == sw {
                    return true;
                }
                let Ok(w_sw) = Width::new(sw) else {
                    return false;
                };
                let Ok(t) = c.trunc(w_sw) else {
                    return false;
                };
                let ext = if signed_hi {
                    t.sext(c.width()).ok()
                } else {
                    t.zext(c.width()).ok()
                };
                ext == Some(c)
            };
            if !const_ok(h_ref_a, hi_w, hi_signed)
                || !const_ok(h_ref_b, hi_w, hi_signed)
                || !const_ok(l_ref_a, lo_w, false)
                || !const_ok(l_ref_b, lo_w, false)
            {
                continue;
            }
            let before = cx.len() as u32;
            let (Some((lhs, stop_l)), Some((rhs, stop_r))) = (
                combine_limbs(r, cx, h_ref_a, l_ref_a, hi_w, lo_w)?,
                combine_limbs(r, cx, h_ref_b, l_ref_b, hi_w, lo_w)?,
            ) else {
                super::discard(r, cx, before);
                continue;
            };
            let out_op = match (hi_signed, lo_strict) {
                (false, true) => CmpOp::Ult,
                (false, false) => CmpOp::Ule,
                (true, true) => CmpOp::Slt,
                (true, false) => CmpOp::Sle,
            };
            let e = r.build(cx, |cx| cx.c_cmp(out_op, lhs, rhs))?;
            let mut stops = Vec::with_capacity(2);
            if let Some(s) = stop_l {
                stops.push(s);
            }
            if let Some(s) = stop_r
                && !stops.contains(&s)
            {
                stops.push(s);
            }
            stops.sort_unstable();
            match finish(r, cx, PassKind::Compares, n, e, before, &stops, Fin::FINAL)? {
                Step::Normal(f) => best_fin = best_fin.and(f),
                step => return Ok(step),
            }
        }
    }
    Ok(Step::Normal(best_fin))
}

#[cfg(all(test, feature = "prove"))]
mod extra_tests {
    use crate::{Context, ParseOptions, Width};

    #[test]
    fn compares_handles_bit_tables_sign_extend_tests_and_binary_congruence() {
        let mut cx = Context::new();
        let opt = ParseOptions::width(Width::W64);
        let prover = crate::prove::Simplifiers::new();
        let cfg = crate::prove::Config::default().with_simplify_fuel(1 << 14);
        for text in [
            // Exhaustive mask cases -> single-bit extract
            "let y = (x & 255) >>u 5; ((y == 1) | (y == 3) | (y == 5) | (y == 7)) == extract<5, 1>(x)",
            "let y = (x & 255) >>u 5; ((y == 0) | (y == 2) | (y == 4) | (y == 6)) == ~extract<5, 1>(x)",
            // Sign-extend sign test when high bits are known zero
            "let y = x & 255; (((y ^ 128) - 128) <s 0) == extract<7, 1>(x)",
            "let y = x & 255; (0 <=s ((y ^ 128) - 128)) == ~extract<7, 1>(x)",
            // Binary congruence fallback on Or of two independently equal operands
            "let l1 = (a ^ (b ^ a) & c) * 33 + d; let l2 = ((b & c) | (~c & a)) * 33 + d; \
             let r1 = (e ^ (f ^ e) & g) * 65 + h; let r2 = ((f & g) | (~g & e)) * 65 + h; \
             (l1 | r1) == (l2 | r2)",
            // Packed zero-OR equality decomposition
            "(((a ^ 0x123456789abcdef0) | (b ^ 59)) == 0) == ((a == 0x123456789abcdef0) & (b == 59))",
            // Complemented Ult + affine singleton equality -> Ule
            "let s14 = ~(x41 ^ x42); let u = ~(x9 + x10) - 0x526933fb38aafe58; \
             ((x9 + (x10 - s14) == 0) | (x9 + x10 <u s14)) \
             == ((0xad96cc04c75501a7 - u <u (~x41 ^ x42)) \
                 | ((x41 ^ x42) - u == 0x526933fb38aafe58))",
            // 2-bit masked single_bit_cube collapses to single extract
            "let m = x & 5; ((m == 1) | (m == 5)) == extract<0, 1>(x)",
            // sext<64>(x32:32) <s 0 strips sign-extension and canonicalizes in select
            "select(sext<64>(x32:32) <s 0, 7:64, 0) == select(x32 <s 0, 7:64, 0)",
            // Partial-arm select congruence when one arm already matches syntactically
            "let c = k == 0; select(c, (a ^ b) + 2 * (a & b), z) == select(c, a + b, z)",
            // Upgrade 1: Fact-bounded Map::Low(35) preimage collapses masked zext-add check
            "(((zext<64>(n32:32) + 0x7ffffffd7) & 0x7ffffffff) <u 0x7ffffffd7) == (0x29:32 <=u n32)",
            // Upgrade 2: Map::LShr and Map::AShr in peel/preimage
            "((x >>u 4) <u 3) == (x <=u 47)",
            "((x >>s 4) == -1) == (0xfffffffffffffff0 <=u x)",
            // Upgrade 3: Mod-2^j comparison narrowing
            "(((x + 5) & 0xff) <u 10) == ((trunc<8>(x) + 5) <u 10)",
            // Upgrade 4: Fact-guarded masked borrow comparison
            "(((zext<64>(a32:32) - zext<64>(b32:32)) & 0x100000000) != 0) == (a32 <u b32)",
            // Upgrade 5: Lexicographic multi-limb unsigned and signed comparison collapse
            "((extract<32, 32>(x) <u extract<32, 32>(y)) | ((extract<32, 32>(x) == extract<32, 32>(y)) & (trunc<32>(x) <u trunc<32>(y)))) == (x <u y)",
            "((extract<32, 32>(x) <s extract<32, 32>(y)) | ((extract<32, 32>(x) == extract<32, 32>(y)) & (trunc<32>(x) <=u trunc<32>(y)))) == (x <=s y)",
        ] {
            let e = cx.parse(text, &opt).unwrap();
            let out = crate::prove::valid_under_with(&mut cx, e, None, &cfg, &prover).unwrap();
            assert!(
                matches!(out, crate::prove::Outcome::Proved(_)),
                "expected Proved for {text}, got {out:?}"
            );
        }
    }

    #[test]
    fn compares_rejects_unsound_sign_extend_when_high_bits_unknown() {
        let mut cx = Context::new();
        let opt = ParseOptions::width(Width::W64);
        let prover = crate::prove::Simplifiers::new();
        let cfg = crate::prove::Config::default().with_simplify_fuel(1 << 14);
        for text in [
            // Without `& 255`, high bits of `x` are unknown: `((x ^ 128) - 128) <s 0` != bit 7 of x
            "(((x ^ 128) - 128) <s 0) == extract<7, 1>(x)",
            "(((x & 511 ^ 128) - 128) <s 0) == extract<7, 1>(x)",
            // Binary congruence must reject unequal operands
            "((a * 33 + d) | (e * 65 + h)) == ((a * 33 + d) | (e * 65 + h + 1))",
            // Non-single-bit 2-bit masked subset (XOR of bits 0 and 2) is NOT extract<0, 1>(x)
            "let m = x & 5; ((m == 1) | (m == 4)) == extract<0, 1>(x)",
            // Partial-arm select congruence must reject unequal arms
            "let c = k == 0; select(c, a + b, z) == select(c, a + b + 1, z)",
        ] {
            let e = cx.parse(text, &opt).unwrap();
            let out = crate::prove::valid_under_with(&mut cx, e, None, &cfg, &prover).unwrap();
            assert!(
                matches!(out, crate::prove::Outcome::Refuted(_)),
                "expected Refuted for {text}, got {out:?}"
            );
        }
    }

    #[test]
    fn compares_algebraic_upgrades_simplify_directly_in_engine() {
        let engine = crate::engine::Engine::standard();
        let mut cx = Context::new();
        let opt = ParseOptions::width(Width::W64);
        let cases = [
            (
                "((zext<64>(n32:32) + 0x7ffffffd7) & 0x7ffffffff) <u 0x7ffffffd7",
                "0x29:32 <=u n32",
            ),
            ("(x >>u 4) <u 3", "x <u 48"),
            ("(x >>s 4) == -1", "0xfffffffffffffff0 <=u x"),
            ("((x + 5) & 0xff) <u 10", "trunc<8>(x) + 5 <u 10"),
            (
                "((zext<64>(a32:32) - zext<64>(b32:32)) & 0x100000000) != 0",
                "a32 <u b32",
            ),
            (
                "(extract<32, 32>(x) <u extract<32, 32>(y)) | ((extract<32, 32>(x) == extract<32, 32>(y)) & (trunc<32>(x) <u trunc<32>(y)))",
                "x <u y",
            ),
            (
                "(extract<32, 32>(x) <s extract<32, 32>(y)) | ((extract<32, 32>(x) == extract<32, 32>(y)) & (trunc<32>(x) <=u trunc<32>(y)))",
                "x <=s y",
            ),
        ];
        for (src, target) in cases {
            let e = cx.parse(src, &opt).unwrap();
            let expected = cx.parse(target, &opt).unwrap();
            let simp = engine.simplify(&mut cx, e).unwrap().expr;
            let expected_s = engine.simplify(&mut cx, expected).unwrap().expr;
            assert_eq!(
                simp,
                expected_s,
                "expected `{src}` to simplify to `{}` but got `{}`",
                cx.display(expected_s),
                cx.display(simp)
            );
        }
    }

    #[test]
    fn compares_collapses_bool_cones_aligned_select_cmps_and_high_extracts() {
        let engine = crate::engine::Engine::standard();
        let prover = crate::prove::Simplifiers::new();
        let cfg = crate::prove::Config::default().with_simplify_fuel(1 << 16);
        let mut cx = Context::new();
        let opt = ParseOptions::width(Width::W32);
        let cases = [
            // 2-input flag-mask boolean cone collapse: `!(a & b)` (`~((x <u y) & (y <s 0))`, 7 DAG nodes).
            (
                "let a = x <u y; let b = y <s 0:32; let m = select(a, 8:4, 3:4) & (zext<4>(b) + 7:4); (m == 0:4) | (m == 3:4)",
                "~(x <u y) | (0:32 <=s y)",
                7u32,
            ),
            // Aligned select ordering + Map::High + 3-var bool_cone_reduce + restricted Trunc intersection.
            (
                "let c = trunc<28>(x) == 0x0fffffff:28; \
                 let v32 = 0xfffffffe:32 - x; \
                 let v41 = 0x8ffffffe:32 - x; \
                 let v45 = select(c, 7:4, extract<28, 4>(v32)) <u select(c, extract<28, 4>(v41), 8:4); \
                 let v49 = v32 <s 0:32; \
                 ~(v45 & v49)",
                "x != 0xffffffff:32",
                4u32,
            ),
            // High extract ordering maps directly via `Map::High`.
            ("extract<28, 4>(x) <u 8:4", "0:32 <=s x", 4u32),
        ];
        for (src, target, max_nodes) in cases {
            let e = cx.parse(src, &opt).unwrap();
            let want = cx.parse(target, &opt).unwrap();
            let simp = engine.simplify(&mut cx, e).unwrap().expr;
            let eq1 = cx.eq(e, simp).unwrap();
            let eq2 = cx.eq(simp, want).unwrap();
            assert!(matches!(
                crate::prove::valid_under_with(&mut cx, eq1, None, &cfg, &prover).unwrap(),
                crate::prove::Outcome::Proved(_)
            ));
            assert!(matches!(
                crate::prove::valid_under_with(&mut cx, eq2, None, &cfg, &prover).unwrap(),
                crate::prove::Outcome::Proved(_)
            ));
            let sz = match cx.dag_size(&[simp], 256).unwrap() {
                crate::expr::Bounded::Exact(n) => n,
                other => panic!("unexpected dag_size: {other:?}"),
            };
            assert!(
                sz <= max_nodes,
                "expected `{src}` <= {max_nodes} nodes, got {sz} (`{}`)",
                cx.display(simp)
            );
        }
    }

    #[test]
    fn small_support_predicates_conjunct_propagation_and_nested_rotate_collapse() {
        let engine = crate::engine::Engine::builder()
            .builtin()
            .strategy(crate::engine::Strategy::deobfuscate())
            .build()
            .unwrap();
        let prover = crate::prove::Simplifiers::new();
        let cfg = crate::prove::Config::default().with_simplify_fuel(1 << 16);
        let mut cx = Context::new();
        let o64 = ParseOptions::width(Width::W64);

        // 1. 2-bit nonlinear multiplier equalities collapse directly.
        let p_2bit = cx
            .parse(
                "(v & 24) * 0x3dd2facba7a1e91d == (v & 16) * 0xdd2facba7a1e91e",
                &o64,
            )
            .unwrap();
        let s_2bit = engine.simplify(&mut cx, p_2bit).unwrap().expr;
        let want_2bit = cx.parse("(v & 24) == 0", &o64).unwrap();
        let eq_2bit = cx.eq(s_2bit, want_2bit).unwrap();
        assert!(matches!(
            crate::prove::valid_under_with(&mut cx, eq_2bit, None, &cfg, &prover).unwrap(),
            crate::prove::Outcome::Proved(_)
        ));
        assert!(matches!(
            cx.dag_size(&[s_2bit], 32).unwrap(),
            crate::expr::Bounded::Exact(n) if n <= 5
        ));

        let p_2bit_shift = cx
            .parse(
                "let %0 = (x >>u 3) & 3; \
                 %0 * 0x8b414c79af49f84 + (%0 * 4 ^ 0x3dd2facb5695c3cb) * 0xc22d0531e6bd27e0 \
                   + 0x19b17f00c7c54688 == 0x1806cc42c",
                &o64,
            )
            .unwrap();
        let s_2bit_shift = engine.simplify(&mut cx, p_2bit_shift).unwrap().expr;
        let eq_2bit_shift = cx.eq(p_2bit_shift, s_2bit_shift).unwrap();
        assert!(matches!(
            crate::prove::valid_under_with(&mut cx, eq_2bit_shift, None, &cfg, &prover).unwrap(),
            crate::prove::Outcome::Proved(_)
        ));
        assert!(
            !cx.display(s_2bit_shift).to_string().contains('*'),
            "expected multiplier-free 2-bit predicate, got `{}`",
            cx.display(s_2bit_shift)
        );

        // 2. 8-bit carry-counting bit-table predicate reduces standalone AND folds under sibling conjunct `x & 0xffffffff == 84`.
        let bit_table_pred = "\
            let %0 = trunc<8>(x5 & 1) == 0; \
            let %1 = extract<1, 1>(x5); \
            let %2 = extract<2, 1>(x5); \
            let %3 = trunc<8>(x5) + 108; \
            let %4 = extract<3, 1>(%3); \
            let %5 = select(%2, select(%4, 0x81e5dc5b37cd2caa:64, 0), select(%4, 0x34d0bddbc2cd6652:64, 0xb2eae1808b0039a8)); \
            let %6 = %5 + select(%0, select(%1, 0x7098b1ffb15545fa:64, 0), select(%1, 0x4fcf333c7cab72ad:64, 0xdf36813ccb562cb3)); \
            let %7 = extract<4, 1>(%3); \
            let %8 = extract<5, 1>(%3); \
            let %9 = extract<6, 1>(%3); \
            let %10 = -128 <=u %3; \
            let %11 = select(%7, select(%8, 0xd5057c4389ca79b4:64, 0xfaa0e25aae9f34ce), select(%8, 0xda6499e8db2b44e6:64, 0)); \
            let %12 = select(%9, select(%10, 0xb856fe22abaea798:64, 0xab25c7771c504a74), select(%3 <u -128, 0:64, 0xd3136ab8f5e5d24)); \
            let %13 = %6 + %11 + %12; \
            let %14 = %13 + 0x768c224dd2984b32; \
            (select(%0, 0, zext<64>(%1) + 3) + select(%2, 0, zext<64>(%4) + 1) + zext<64>(%6 <u %5) \
              + select(%7, select(%8, 6:64, 1), zext<64>(%8) << 2) \
              + select(%9, select(%10, 8:64, 3), zext<64>(%10) * 5) \
              + zext<64>((~%8 & %10 | %9) & %7 | (%3 & 96 == 96)) \
              + zext<64>(%13 <u %12 + %11) + zext<64>(0xde46f73e03dc1b4e <=u %13) \
              + zext<64>(%14 <u 0x54d3198bd6746680) + 47 ^ 56 | %14 ^ 0x2ee320707e46f2ca == 0)";
        let p_alone = cx.parse(bit_table_pred, &o64).unwrap();
        let s_alone = engine.simplify(&mut cx, p_alone).unwrap().expr;
        let want_alone = cx.parse("trunc<8>(x5) == 84:8", &o64).unwrap();
        let eq_alone = cx.eq(s_alone, want_alone).unwrap();
        assert!(matches!(
            crate::prove::valid_under_with(&mut cx, eq_alone, None, &cfg, &prover).unwrap(),
            crate::prove::Outcome::Proved(_)
        ));
        assert!(matches!(
            cx.dag_size(&[s_alone], 32).unwrap(),
            crate::expr::Bounded::Exact(n) if n <= 5
        ));

        let conj_src = format!("{bit_table_pred} & (x5 & 0xffffffff == 84)");
        let p_conj = cx.parse(&conj_src, &o64).unwrap();
        let s_conj = engine.simplify(&mut cx, p_conj).unwrap().expr;
        let want_conj = cx.parse("trunc<32>(x5) == 84:32", &o64).unwrap();
        let eq_conj = cx.eq(s_conj, want_conj).unwrap();
        assert!(matches!(
            crate::prove::valid_under_with(&mut cx, eq_conj, None, &cfg, &prover).unwrap(),
            crate::prove::Outcome::Proved(_)
        ));
        assert!(matches!(
            cx.dag_size(&[s_conj], 32).unwrap(),
            crate::expr::Bounded::Exact(n) if n <= 4
        ));

        // 3. Nested constant rotate over shift-or/xor folds at construction; nested `rotl` folds via `core.shift`.
        let sym_x = cx.parse("x", &o64).unwrap();
        let r_or = cx.parse("rotl(x << 35 | x >>u 29, 29)", &o64).unwrap();
        assert_eq!(r_or, sym_x);
        let r_xor = cx.parse("rotl(x << 35 ^ x >>u 29, 5)", &o64).unwrap();
        let want_rot = cx.parse("rotl(x, 40)", &o64).unwrap();
        assert_eq!(r_xor, want_rot);
        let r_nest = cx.parse("rotl(rotl(x, 19), 45)", &o64).unwrap();
        assert_eq!(engine.simplify(&mut cx, r_nest).unwrap().expr, sym_x);
    }

    #[cfg(feature = "prove")]
    #[test]
    fn demorgan_const_select_masks_and_nested_shared_default_range_bit_select() {
        let engine = crate::engine::Engine::standard();
        let prover = crate::prove::Simplifiers::new();
        let cfg = crate::prove::Config::default().with_simplify_fuel(1 << 14);
        let o64 = ParseOptions::width(Width::W64);
        let mut cx = Context::new();

        // 3. De Morgan over bitwise-inverted constant-arm `select` masks (`~(&)` and `~(|)`).
        let dm_and = cx
            .parse(
                "~(select(c1:1, 0xfffffffffffffffe:64, 0xffffffffffffffdf) \
                   & select(c2:1, 0xfffffffffffffffe:64, 0xffffffffffffffbf) \
                   & ~x:64)",
                &o64,
            )
            .unwrap();
        let dm_and_out = engine.simplify(&mut cx, dm_and).unwrap().expr;
        let dm_and_want = cx
            .parse(
                "select(c1:1, 1:64, 0x20) | select(c2:1, 1:64, 0x40) | x:64",
                &o64,
            )
            .unwrap();
        let eq1 = cx.eq(dm_and_out, dm_and_want).unwrap();
        assert!(matches!(
            crate::prove::valid_under_with(&mut cx, eq1, None, &cfg, &prover).unwrap(),
            crate::prove::Outcome::Proved(_)
        ));
        let disp1 = cx.display(dm_and_out).to_string();
        assert!(
            !disp1.contains('~'),
            "expected De Morgan to eliminate `~`, got `{disp1}`"
        );
        assert!(matches!(
            cx.dag_size(&[dm_and_out], 32).unwrap(),
            crate::expr::Bounded::Exact(n) if n <= 10
        ));

        let dm_or = cx
            .parse(
                "~(select(c1:1, -2:64, -33) | select(c2:1, -2:64, -65))",
                &o64,
            )
            .unwrap();
        let dm_or_out = engine.simplify(&mut cx, dm_or).unwrap().expr;
        let dm_or_want = cx
            .parse("select(c1:1, 1:64, 0x20) & select(c2:1, 1:64, 0x40)", &o64)
            .unwrap();
        let eq2 = cx.eq(dm_or_out, dm_or_want).unwrap();
        assert!(matches!(
            crate::prove::valid_under_with(&mut cx, eq2, None, &cfg, &prover).unwrap(),
            crate::prove::Outcome::Proved(_)
        ));
        assert!(!cx.display(dm_or_out).to_string().contains('~'));

        // 4. Nested single-variable range + bit `select` with shared default collapses to one `select`.
        for src in [
            "select(4:8 <=u v:8, 0x200:64, select(((v >>u 1) & 1) != 0, 1:64, 0x200))",
            "select(4:8 <=u v:8, 0x200:64, select(extract<1, 1>(v), 1:64, 0x200))",
        ] {
            let e = cx.parse(src, &o64).unwrap();
            let got = engine.simplify(&mut cx, e).unwrap().expr;
            let want = cx
                .parse("select((v:8 >>u 1) == 1, 1:64, 0x200)", &o64)
                .unwrap();
            let eq = cx.eq(got, want).unwrap();
            assert!(matches!(
                crate::prove::valid_under_with(&mut cx, eq, None, &cfg, &prover).unwrap(),
                crate::prove::Outcome::Proved(_)
            ));
            let disp = cx.display(got).to_string();
            assert_eq!(
                disp.matches("select(").count(),
                1,
                "expected single select for `{src}`, got `{disp}`"
            );
            assert!(matches!(
                cx.dag_size(&[got], 32).unwrap(),
                crate::expr::Bounded::Exact(n) if n <= 7
            ));
        }
    }
}

#[cfg(test)]
mod low_bit_and_sdiv_tests {
    use crate::ops::BinOp;
    use crate::{BitVec, Context, FnEnv, ParseOptions, SymbolKey, Width};

    #[test]
    fn single_leaf_low_bit_bool_mba_recovery_and_constant_folding() {
        let engine = crate::engine::Engine::standard();
        let o64 = ParseOptions::width(Width::W64);
        let mut cx = Context::new();
        let hi_patterns: [u64; 4] = [0, 1u64 << 7, 0xdead_beef_cafe_ba80, u64::MAX << 7];

        // 1a. Constant-folding single-leaf low-7-bit Boolean MBA: inner disjunct is identically `1:1`;
        // whole expression collapses to `trunc<3>(v75) == -3`.
        let p_319b_const = cx
            .parse(
                "let %0 = v75:64 * 0xb48be4cf42b4eced; \
                 let %1 = %0 + 0xe51a5e7d40f5d90c; \
                 let %2 = extract<4, 1>(%1); \
                 let %3 = ~%2; \
                 let %4 = extract<5, 1>(%1); \
                 let %5 = extract<6, 8>(%1); \
                 let %6 = extract<4, 8>(%1); \
                 let %7 = %6 & 1; \
                 let %8 = extract<3, 8>(%1); \
                 let %9 = %5 & 1 & %8; \
                 let %10 = extract<5, 8>(%1); \
                 let %11 = extract<6, 1>(%1); \
                 let %12 = extract<3, 1>(%1); \
                 (~((concat(extract<53, 1>(%1), extract<56, 2>(%1)) == 0) \
                    & (%1 & 0x4dfffffffffff80 == 0x4d9169ab712bf80) \
                    & (0xf7ffffffffffffff <u %0 + 0x351a5e7d40f5d90c)) \
                  | ((%3 != (%1 & 72 == 72)) \
                     | (%4 == (~((~%5 & %7) + %9 - (%9 & %10) - 2 \
                       ^ (~((%10 & %8) + (%6 & %10) + (%7 & %8) - (%10 & %5 & %6 & %8) \
                         ^ (zext<8>(~%11 | %12) & %10 ^ zext<8>(%3))) & 1 \
                         ^ (trunc<8>(%1) >>u 4 & 1 ^ zext<8>(87 <u %0 + 76 & 127) ^ 1))) \
                       == zext<8>((~%12 | %4) & %11 & %2))))) & (trunc<3>(v75) == -3)",
                &o64,
            )
            .unwrap();
        let s_319b_const = engine.simplify(&mut cx, p_319b_const).unwrap().expr;
        let w_319b = cx.parse("trunc<3>(v75:64) == -3:3", &o64).unwrap();
        assert!(
            matches!(
                cx.dag_size(&[s_319b_const], 16).unwrap(),
                crate::expr::Bounded::Exact(n) if n <= 4
            ),
            "expected constant-folding 319b0646 variant to collapse to trunc<3>(v75) == -3, got `{}`",
            cx.display(s_319b_const)
        );
        for hi in hi_patterns {
            for lo in 0u64..128 {
                let v = hi | lo;
                let env = FnEnv(|_: &SymbolKey, w| Some(BitVec::wrapping_from_u64(w, v)));
                let got = cx
                    .eval(&[p_319b_const, s_319b_const, w_319b], &env)
                    .unwrap();
                assert_eq!(
                    got[0], got[1],
                    "319b_const orig vs simp mismatch at v={v:#x}"
                );
                assert_eq!(
                    got[1], got[2],
                    "319b_const simp vs want mismatch at v={v:#x}"
                );
            }
        }

        // 1b. Exact `319b0646` `## root 0`: inner 55-op MBA is `extract<3, 4>(%1) != 5` (false at
        // `v75 = 0x5b8dc00226829e05` where `trunc<3>(v75) == -3` is true, so it must NOT fold to
        // `trunc<3>(v75) == -3`), and collapses cleanly via bijective sub-node basis recovery.
        let p_319b_exact = cx
            .parse(
                "let %0 = v75:64 * 0xb48be4cf42b4eced; \
                 let %1 = %0 + 0xe51a5e7d40f5d90c; \
                 let %2 = extract<4, 1>(%1); \
                 let %3 = ~%2; \
                 let %4 = extract<5, 1>(%1); \
                 let %5 = extract<6, 8>(%1); \
                 let %6 = extract<4, 8>(%1); \
                 let %7 = %6 & 1; \
                 let %8 = extract<3, 8>(%1); \
                 let %9 = %5 & 1 & %8; \
                 let %10 = extract<5, 8>(%1); \
                 let %11 = extract<6, 1>(%1); \
                 let %12 = extract<3, 1>(%1); \
                 (~((concat(extract<53, 1>(%1), extract<56, 2>(%1)) == 0) \
                    & (%1 & 0x4dfffffffffff80 == 0x4d9169ab712bf80) \
                    & (0xf7ffffffffffffff <u %0 + 0x351a5e7d40f5d90c)) \
                  | ((%3 != (%1 & 72 == 72)) \
                     | %4 == (~((~%5 & %7) + %9 - (%9 & %10) - 2 \
                       ^ (~((%10 & %8) + (%6 & %10) + (%7 & %8) - (%10 & %5 & %6 & %8) \
                         ^ (zext<8>(~%11 | %12) & %10 ^ zext<8>(%3))) & 1 \
                         ^ (trunc<8>(%1) >>u 4 & 1 ^ zext<8>(87 <u %0 + 76 & 127) ^ 1))) \
                       == zext<8>((~%12 | %4) & %11 & %2)))) & (trunc<3>(v75) == -3)",
                &o64,
            )
            .unwrap();
        let s_319b_exact = engine.simplify(&mut cx, p_319b_exact).unwrap().expr;
        assert!(
            matches!(
                cx.dag_size(&[s_319b_exact], 40).unwrap(),
                crate::expr::Bounded::Exact(n) if n <= 35
            ),
            "expected exact 319b0646 to collapse inner 55-op MBA, got `{}`",
            cx.display(s_319b_exact)
        );
        for v in [0x5b8dc00226829e05u64, 5, 0, 12, 32, 0xdead_beef_cafe_ba85] {
            let env = FnEnv(|_: &SymbolKey, w| Some(BitVec::wrapping_from_u64(w, v)));
            let got = cx.eval(&[p_319b_exact, s_319b_exact], &env).unwrap();
            assert_eq!(got[0], got[1], "319b_exact mismatch at v={v:#x}");
        }
        let ce_env =
            FnEnv(|_: &SymbolKey, w| Some(BitVec::wrapping_from_u64(w, 0x5b8dc00226829e05)));
        let ce = cx.eval(&[p_319b_exact, s_319b_exact], &ce_env).unwrap();
        assert_eq!(ce[0], BitVec::zero(Width::W1));
        assert_eq!(ce[1], BitVec::zero(Width::W1));

        // 2. c63141a7: inner low-7-bit Boolean formula collapses to `trunc<7>(v75) == 5`.
        let p_c631 = cx
            .parse(
                "let %0 = v75:64 * 0xb48be4cf42b4eced + 0xe51a5e7d40f5d90c; \
                 let %1 = extract<4, 1>(%0); \
                 let %2 = ~%1; \
                 let %3 = trunc<3>(v75); \
                 let %4 = %3 == -3; \
                 let %5 = extract<3, 1>(%0); \
                 let %6 = %4 & %5; \
                 let %7 = extract<6, 1>(%0); \
                 let %8 = extract<5, 1>(%0); \
                 let %9 = %0 & 88; \
                 let %10 = %6 & %1; \
                 let %11 = %4 & %8; \
                 let %12 = ~%7; \
                 let %13 = %0 & 120; \
                 let %14 = %13 == 40; \
                 let %15 = %3 != -3; \
                 (%2 ^ %6 & %7 | %8) & (%4 ^ (%9 == 8) ^ (%10 & %7 ^ (%11 & %1 & %7 ^ (%11 & %5 & %1 ^ (%10 ^ (%6 ^ ((%12 | %1) & %8 ^ %14 ^ (%0 & 40 == 40)) ^ (%0 & 24 == 24) ^ (%0 & 56 == 56))))) ^ (%13 == 120)) \
                 ^ ((((~(%8 | %7) | %1) & %5 == (%1 | %7) & %8) & (%13 != 40) & %15 | (%14 | %4) & ((%4 & (%9 == 64) ^ (%6 ^ %1 | %7)) & %8 ^ (~(%4 | %8 | %7) | %1) & %5)) ^ (%2 ^ (%12 | %15 ^ %5) & %8)))",
                &o64,
            )
            .unwrap();
        let s_c631 = engine.simplify(&mut cx, p_c631).unwrap().expr;
        let w_c631 = cx.parse("trunc<7>(v75:64) == 5:7", &o64).unwrap();
        assert!(
            matches!(
                cx.dag_size(&[s_c631], 16).unwrap(),
                crate::expr::Bounded::Exact(n) if n <= 4
            ),
            "expected c63141a7 inner formula to collapse to trunc<7>(v75) == 5, got `{}`",
            cx.display(s_c631)
        );
        for hi in hi_patterns {
            for lo in 0u64..128 {
                let v = hi | lo;
                let env = FnEnv(|_: &SymbolKey, w| Some(BitVec::wrapping_from_u64(w, v)));
                let got = cx.eval(&[p_c631, s_c631, w_c631], &env).unwrap();
                assert_eq!(got[0], got[1], "c631 orig vs simp mismatch at v={v:#x}");
                assert_eq!(got[1], got[2], "c631 simp vs want mismatch at v={v:#x}");
            }
        }

        // 3. b8f5daac: inner low-7-bit Boolean formula (with `extract<k, 8>(...) & zext<8>(bit1)`)
        // collapses to `extract<3, 4>(v75) != 0`.
        let p_b8f5 = cx
            .parse(
                "let %0 = extract<3, 1>(v75:64); \
                 let %1 = ~%0; \
                 let %2 = (v75 & -8) * 0xb48be4cf42b4eced; \
                 let %3 = %2 + 0x6bd5d6898e7e79ad; \
                 let %4 = extract<6, 1>(%3); \
                 let %5 = extract<5, 1>(%3); \
                 let %6 = extract<5, 8>(%3); \
                 let %7 = extract<4, 1>(%3); \
                 let %8 = %5 | %0; \
                 let %9 = %3 & 80 == 80; \
                 (((%1 & %4 != extract<4, 1>(%2 + 0x6bd5d6898e7e79bd)) \
                   | %5 == (zext<8>(~(%4 & %0)) & %6 ^ ((~extract<4, 8>(%3) & zext<8>(%4)) + zext<8>(%7) - zext<8>(%8 & %4) - 2 ^ zext<8>(%9 | (%0 == %7)) & %6 ^ zext<8>(%1 & %7)) ^ zext<8>(trunc<7>(%2) + 21 <=u 39) ^ -2 == zext<8>(%8 & %9))))",
                &o64,
            )
            .unwrap();
        let s_b8f5 = engine.simplify(&mut cx, p_b8f5).unwrap().expr;
        let w_b8f5 = cx.parse("extract<3, 4>(v75:64) != 0:4", &o64).unwrap();
        assert!(
            matches!(
                cx.dag_size(&[s_b8f5], 16).unwrap(),
                crate::expr::Bounded::Exact(n) if n <= 4
            ),
            "expected b8f5daac inner formula to collapse to extract<3, 4>(v75) != 0, got `{}`",
            cx.display(s_b8f5)
        );
        for hi in hi_patterns {
            for lo in 0u64..128 {
                let v = hi | lo;
                let env = FnEnv(|_: &SymbolKey, w| Some(BitVec::wrapping_from_u64(w, v)));
                let got = cx.eval(&[p_b8f5, s_b8f5, w_b8f5], &env).unwrap();
                assert_eq!(got[0], got[1], "b8f5 orig vs simp mismatch at v={v:#x}");
                assert_eq!(got[1], got[2], "b8f5 simp vs want mismatch at v={v:#x}");
            }
        }
    }

    #[test]
    fn signed_widening_sdiv_overflow_check_exhaustive_and_edge_cases() {
        // Confirm Bitwright's SMT-LIB `sdiv(x, 0) = select(x <s 0, 1, -1)` semantics.
        for w in [Width::W1, Width::new(2).unwrap(), Width::W8, Width::W16] {
            let zero = BitVec::zero(w);
            let one = BitVec::wrapping_from_u64(w, 1);
            let neg1 = BitVec::ones(w);
            let smin = BitVec::smin(w);
            assert_eq!(BitVec::bin_unchecked(BinOp::SDiv, &zero, &zero), neg1);
            assert_eq!(BitVec::bin_unchecked(BinOp::SDiv, &smin, &zero), one);
            if w.bits() >= 2 {
                assert_eq!(BitVec::bin_unchecked(BinOp::SDiv, &one, &zero), neg1);
            }
        }

        let engine = crate::engine::Engine::standard();
        let o64 = ParseOptions::width(Width::W64);
        let mut cx = Context::new();

        // 1. Exhaustive 8->16 bit verification across all 256 x 256 pairs (both `!=` and `==`, both operand orders).
        for (src, is_eq) in [
            (
                "let q = sdiv(sext<16>(a:8), sext<16>(b:8)); q != sext<16>(trunc<8>(q))",
                false,
            ),
            (
                "let q = sdiv(sext<16>(a:8), sext<16>(b:8)); sext<16>(trunc<8>(q)) != q",
                false,
            ),
            (
                "let q = sdiv(sext<16>(a:8), sext<16>(b:8)); q == sext<16>(trunc<8>(q))",
                true,
            ),
            (
                "let q = sdiv(sext<16>(a:8), sext<16>(b:8)); sext<16>(trunc<8>(q)) == q",
                true,
            ),
        ] {
            let orig = cx.parse(src, &o64).unwrap();
            let simp = engine.simplify(&mut cx, orig).unwrap().expr;
            let disp = cx.display(simp).to_string();
            assert!(
                !disp.contains("sdiv"),
                "expected sdiv to be eliminated for `{src}`, got `{disp}`"
            );
            for av in 0u64..256 {
                for bv in 0u64..256 {
                    let env = FnEnv(|k: &SymbolKey, w| {
                        let v = if matches!(k, SymbolKey::Str(s) if s.as_ref() == "a") {
                            av
                        } else {
                            bv
                        };
                        Some(BitVec::wrapping_from_u64(w, v))
                    });
                    let got = cx.eval(&[orig, simp], &env).unwrap();
                    let overflow = av == 0x80 && bv == 0xff;
                    let expect = BitVec::wrapping_from_u64(
                        Width::W1,
                        u64::from(if is_eq { !overflow } else { overflow }),
                    );
                    assert_eq!(
                        got[0], expect,
                        "orig mismatch at a={av}, b={bv} for `{src}`"
                    );
                    assert_eq!(
                        got[1], expect,
                        "simp mismatch at a={av}, b={bv} for `{src}`"
                    );
                }
            }
        }

        // 2. W = 2 -> W_wide = 3 boundary case (minimal valid signed width W = 2, W_wide = W + 1).
        for (src, is_eq) in [
            (
                "let q = sdiv(sext<3>(a2:2), sext<3>(b2:2)); q != sext<3>(trunc<2>(q))",
                false,
            ),
            (
                "let q = sdiv(sext<3>(a2:2), sext<3>(b2:2)); q == sext<3>(trunc<2>(q))",
                true,
            ),
        ] {
            let orig = cx.parse(src, &o64).unwrap();
            let simp = engine.simplify(&mut cx, orig).unwrap().expr;
            assert!(
                !cx.display(simp).to_string().contains("sdiv"),
                "expected W=2 sdiv overflow rewrite for `{src}`, got `{}`",
                cx.display(simp)
            );
            for av in 0u64..4 {
                for bv in 0u64..4 {
                    let env = FnEnv(|k: &SymbolKey, w| {
                        let v = if matches!(k, SymbolKey::Str(s) if s.as_ref() == "a2") {
                            av
                        } else {
                            bv
                        };
                        Some(BitVec::wrapping_from_u64(w, v))
                    });
                    let got = cx.eval(&[orig, simp], &env).unwrap();
                    let overflow = av == 2 && bv == 3;
                    let expect = BitVec::wrapping_from_u64(
                        Width::W1,
                        u64::from(if is_eq { !overflow } else { overflow }),
                    );
                    assert_eq!(got[0], expect, "W=2 orig mismatch at a={av}, b={bv}");
                    assert_eq!(got[1], expect, "W=2 simp mismatch at a={av}, b={bv}");
                }
            }
        }

        // 3. W = 1 -> W_wide = 2 edge case: MUST NOT unsoundly rewrite to `(a == -1) & (b == -1)`
        // because at `a = 1:1 (-1), b = 0:1`, `sdiv(-1:2, 0:2) = +1:2`, which overflows signed 1-bit!
        for src in [
            "let q = sdiv(sext<2>(a1:1), sext<2>(b1:1)); q != sext<2>(trunc<1>(q))",
            "let q = sdiv(sext<2>(a1:1), sext<2>(b1:1)); q == sext<2>(trunc<1>(q))",
        ] {
            let orig = cx.parse(src, &o64).unwrap();
            let simp = engine.simplify(&mut cx, orig).unwrap().expr;
            for av in 0u64..2 {
                for bv in 0u64..2 {
                    let env = FnEnv(|k: &SymbolKey, w| {
                        let v = if matches!(k, SymbolKey::Str(s) if s.as_ref() == "a1") {
                            av
                        } else {
                            bv
                        };
                        Some(BitVec::wrapping_from_u64(w, v))
                    });
                    let got = cx.eval(&[orig, simp], &env).unwrap();
                    assert_eq!(
                        got[0],
                        got[1],
                        "W=1 soundness violation at a={av}, b={bv} for `{src}` -> `{}`",
                        cx.display(simp)
                    );
                }
            }
        }

        // 4. 64->128-bit widening sdiv overflow check (as in 376fda413b13eb19).
        for (src, is_eq) in [
            (
                "let q = sdiv(sext<128>(a64:64), sext<128>(b64:64)); q != sext<128>(trunc<64>(q))",
                false,
            ),
            (
                "let q = sdiv(sext<128>(a64:64), sext<128>(b64:64)); q == sext<128>(trunc<64>(q))",
                true,
            ),
        ] {
            let orig = cx.parse(src, &o64).unwrap();
            let simp = engine.simplify(&mut cx, orig).unwrap().expr;
            assert!(
                !cx.display(simp).to_string().contains("sdiv"),
                "expected 64->128 sdiv overflow rewrite for `{src}`, got `{}`",
                cx.display(simp)
            );
            for (av, bv) in [
                (i64::MIN as u64, u64::MAX),
                (i64::MIN as u64, 0),
                (i64::MIN as u64, 1),
                (0, 0),
                (1, 0),
                (u64::MAX, 0),
                (i64::MAX as u64, u64::MAX),
                (42, 7),
            ] {
                let env = FnEnv(|k: &SymbolKey, w| {
                    let v = if matches!(k, SymbolKey::Str(s) if s.as_ref() == "a64") {
                        av
                    } else {
                        bv
                    };
                    Some(BitVec::wrapping_from_u64(w, v))
                });
                let got = cx.eval(&[orig, simp], &env).unwrap();
                let overflow = av == (i64::MIN as u64) && bv == u64::MAX;
                let expect = BitVec::wrapping_from_u64(
                    Width::W1,
                    u64::from(if is_eq { !overflow } else { overflow }),
                );
                assert_eq!(
                    got[0], expect,
                    "64->128 orig mismatch at a={av:#x}, b={bv:#x}"
                );
                assert_eq!(
                    got[1], expect,
                    "64->128 simp mismatch at a={av:#x}, b={bv:#x}"
                );
            }
        }
    }
}
