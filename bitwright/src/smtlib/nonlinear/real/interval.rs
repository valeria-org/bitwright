//! Refute small real systems using only bounds true throughout this check.
//! A closed interval overapproximates every value, including irrational ones.
//! An overflow drops that consequence. No trial assignment enters this proof.

use super::{Atom, Factors, Form, Number, Range, Unknown, Work};

#[path = "bernstein.rs"]
mod bernstein;
#[path = "order.rs"]
mod order;

const COLUMNS: usize = 128;
const FACTS: usize = 64;
const WIDTH: usize = 8;

/// Keep denominators in nested products manageable. Euclidean division
/// rounds downward even when the numerator is negative. Failure to scale
/// leaves the original exact bound in place.
fn outward(x: Number, lower: bool) -> Number {
    const SCALE: i128 = 1 << 20;
    if x.den <= SCALE {
        return x;
    }
    let Some(n) = x.num.checked_mul(SCALE) else {
        return x;
    };
    let floor = n.div_euclid(x.den);
    let bump = !lower && n.rem_euclid(x.den) != 0;
    Number::new(floor + i128::from(bump), SCALE)
}

fn tighten(r: &mut Range, lower: bool, v: Number, strict: bool) -> bool {
    let end = if lower { r.hi } else { r.lo };
    if end.is_some_and(|x| if v == x { strict } else { (v > x) == lower }) {
        return true;
    }
    if lower {
        r.lo = Some(r.lo.map_or(v, |x| x.max(v)));
    } else {
        r.hi = Some(r.hi.map_or(v, |x| x.min(v)));
    }
    false
}

/// In c*x + rest >= k, use the upper bound on rest. For <= use
/// the lower bound. Dividing by a negative c reverses the inequality.
fn isolate(a: &Atom, bounds: &[Range], i: u32, c: Number) -> Option<Number> {
    let mut residual = a.bound;
    for &(j, k) in &*a.row {
        if i != j {
            let r = bounds[j as usize];
            let end = if a.lower == (k.num > 0) { r.hi } else { r.lo }?;
            residual = residual.add_product(k.negate().ok()?, end).ok()?;
        }
    }
    residual.divide(c).ok()
}

fn interval(r: Range) -> Option<[Number; 2]> {
    Some([outward(r.lo?, true), outward(r.hi?, false)])
}

fn enclose(a: Range, b: Range) -> Option<[Number; 2]> {
    let [l, h] = interval(a)?;
    let [m, n] = interval(b)?;
    let corners = [
        l.times(m).ok()?,
        l.times(n).ok()?,
        h.times(m).ok()?,
        h.times(n).ok()?,
    ];
    Some([
        outward(*corners.iter().min()?, true),
        outward(*corners.iter().max()?, false),
    ])
}

// If either interval is unbounded, known signs can still supply one
// endpoint. The closest points to zero minimize the absolute product.
pub(super) fn product(x: Range, y: Range) -> Range {
    if let Some([l, h]) = enclose(x, y) {
        return Range {
            lo: Some(l),
            hi: Some(h),
        };
    }
    let nearest = |r: Range| {
        if let Some(lo) = r.lo.filter(|c| c.num >= 0) {
            Some((true, lo))
        } else {
            Some((false, r.hi.filter(|c| c.num <= 0)?))
        }
    };
    let (Some((a, p)), Some((b, q))) = (nearest(x), nearest(y)) else {
        return Range::default();
    };
    let Ok(bound) = p.times(q) else {
        return Range::default();
    };
    let mut r = Range::default();
    tighten(&mut r, a == b, outward(bound, a == b), false);
    r
}

// floor(sqrt(floor(x*d²))) / d rounds downward. The next step is
// an upper bound. Large values can fall back to unit precision.
pub(super) fn root(x: Number, lower: bool) -> Option<Number> {
    if let Some(v) = super::sqrt(x) {
        return Some(v);
    }
    let scale = 1i128 << 20;
    let (n, d) = x
        .num
        .checked_mul(scale * scale)
        .map_or((x.num, 1), |n| (n, scale));
    let floor = n.div_euclid(x.den).checked_isqrt()?;
    Some(Number::new(floor + i128::from(!lower), d))
}

// An upper bound on f² bounds f on both sides. A lower bound on
// f² is useful only on a known side of zero. Retain both branches
// otherwise, even when f² has an irrational square root.
fn inverse(f: &Form, square: Range, bounds: &mut [Range]) -> bool {
    let &[(i, k)] = &*f.row else {
        return false;
    };
    let r = Range::affine(f, bounds);
    let mut apply = |v: Number, lower: bool| {
        let lower = lower == (k.num > 0);
        f.offset
            .negate()
            .and_then(|b| v.plus(b))
            .and_then(|p| p.divide(k))
            .is_ok_and(|x| tighten(&mut bounds[i as usize], lower, outward(x, lower), false))
    };
    if let Some(h) = square.hi.and_then(|x| root(x, false))
        && (apply(h, false) || h.negate().is_ok_and(|v| apply(v, true)))
    {
        return true;
    }
    if let Some(l) = square.lo.filter(|x| x.num > 0).and_then(|x| root(x, true)) {
        if r.lo.is_some_and(|x| x.num >= 0) {
            return apply(l, true);
        }
        if r.hi.is_some_and(|x| x.num <= 0) {
            return l.negate().is_ok_and(|v| apply(v, false));
        }
    }
    false
}

pub(super) fn refutes(
    facts: &[Atom],
    initial: &[Range],
    rows: &[(usize, &Factors)],
    relaxation: &mut super::Relaxation<true>,
    work: &mut Work<'_>,
    cap: usize,
) -> Result<bool, Unknown> {
    if initial.len() > COLUMNS || facts.len() > FACTS || facts.is_empty() || rows.is_empty() {
        return Ok(false);
    }
    work.charge(initial.len() + facts.len())?;
    if !initial.iter().any(|r| r.lo.is_some() || r.hi.is_some()) {
        return Ok(false);
    }
    // Range::asserted collected only unconditional comparisons.
    let mut bounds = initial.to_vec();
    if bounds
        .iter()
        .any(|r| matches!((r.lo, r.hi), (Some(lo), Some(hi)) if lo > hi))
    {
        return Ok(true);
    }
    for _ in 0..3 {
        for a in facts {
            if a.row.len() > WIDTH {
                continue;
            }
            work.charge(1 + a.row.len() * a.row.len())?;
            for &(i, c) in &*a.row {
                if let Some(v) = isolate(a, &bounds, i, c)
                    && tighten(&mut bounds[i as usize], a.lower == (c.num > 0), v, a.strict)
                {
                    return Ok(true);
                }
            }
        }
        for &(i, (x, y)) in rows {
            if x.row.len() > WIDTH || y.row.len() > WIDTH {
                continue;
            }
            work.charge(6 + x.row.len() + y.row.len())?;
            if x == y {
                work.charge(6)?;
                if tighten(&mut bounds[i], true, Number::ZERO, false)
                    || inverse(x, bounds[i], &mut bounds)
                {
                    return Ok(true);
                }
            }
            let r = product(Range::affine(x, &bounds), Range::affine(y, &bounds));
            if r.lo
                .is_some_and(|l| tighten(&mut bounds[i], true, l, false))
                || r.hi
                    .is_some_and(|h| tighten(&mut bounds[i], false, h, false))
            {
                return Ok(true);
            }
        }
    }
    if bernstein::extension::refutes(facts, &bounds, rows, work)? {
        return Ok(true);
    }
    let mut room = bernstein::CAP;
    if bernstein::refutes(facts, &bounds, rows, relaxation, work, cap, &mut room)? {
        return Ok(true);
    }
    // Inferred bounds can hide a stronger relation. For example
    // d >= 1 + x implies d >= 1 when x >= 0. Another product may
    // imply an upper bound too. Prefer a one-sided pivot and retry
    // once with the original free coordinate, sharing the same cap.
    if room > 0 {
        work.charge(2 * facts.len())?;
        let pivot = facts
            .iter()
            .filter(|a| a.row.len() == 2)
            .flat_map(|a| a.row.iter().map(|&(i, _)| i as usize))
            .filter(|&x| {
                initial[x].lo.is_none()
                    && initial[x].hi.is_none()
                    && (bounds[x].lo.is_some() || bounds[x].hi.is_some())
                    && rows.binary_search_by_key(&x, |&(j, _)| j).is_err()
            })
            .min_by_key(|&x| bounds[x].lo.is_some() && bounds[x].hi.is_some());
        if let Some(x) = pivot {
            let previous = std::mem::replace(&mut bounds[x], initial[x]);
            if bernstein::refutes(facts, &bounds, rows, relaxation, work, cap, &mut room)? {
                return Ok(true);
            }
            bounds[x] = previous;
        }
    }
    order::refutes(facts, &bounds, rows, work)
}
