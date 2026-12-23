//! Decide existing comparisons of two coordinates with fixed centered
//! squares. A missing sign is allowed if both extremes agree.
//! This proof uses only rationals and does not construct a model.

use super::{Factors, IdMap, Number, Range, Relaxation, Result, Unknown, Work};
use std::cmp::Ordering;

#[derive(Clone, Copy)]
struct Coordinate {
    center: Number,
    // If x = center + u, store u|u|. This map is odd and strictly increasing.
    signed: Number,
    // The squared magnitude is known but either root is still possible.
    both: bool,
}

impl Coordinate {
    // A one-sided bound can rule out a root even if it crosses the
    // center. The range is closed, so equality cannot exclude a root.
    fn restrict(&mut self, r: Range) {
        let (Ok(shift), Ok(negative)) = (self.center.negate(), self.signed.negate()) else {
            return;
        };
        let compare = |s, bound: Number| order(s, Number::ZERO, bound.plus(shift)?);
        if r.lo
            .is_some_and(|x| compare(negative, x).is_ok_and(|o| o.is_lt()))
        {
            self.both = false;
        } else if r
            .hi
            .is_some_and(|x| compare(self.signed, x).is_ok_and(|o| o.is_gt()))
        {
            self.signed = negative;
            self.both = false;
        }
    }
}

fn coordinate(pair: &Factors, d: Number, bounds: &[Range]) -> Option<(u32, Coordinate)> {
    let (a, b) = pair;
    let [(i, k)] = *a.row else {
        return None;
    };
    if d.num < 0 || k.num == 0 || a != b {
        return None;
    }
    // (k*x+c)² = d fixes (x - center)² = d/k².
    let center = a.offset.divide(k).ok()?.negate().ok()?;
    let square = d.divide(k).ok()?.divide(k).ok()?;
    signed(i, center, square, bounds)
}

fn signed(i: u32, center: Number, square: Number, bounds: &[Range]) -> Option<(u32, Coordinate)> {
    let r = bounds[i as usize];
    let (signed, both) = if square.num == 0 || r.lo.is_some_and(|x| x >= center) {
        (square, false)
    } else if r.hi.is_some_and(|x| x <= center) {
        (square.negate().ok()?, false)
    } else {
        (square, true)
    };
    Some((
        i,
        Coordinate {
            center,
            signed,
            both,
        },
    ))
}

fn abs(v: Number) -> Result<Number> {
    if v.num < 0 { v.negate() } else { Ok(v) }
}

// Compare u+v with q, given a=u|u| and b=v|v|. First compare signs.
// For equal nonzero signs compare (u+v)² and q², reversing for negatives.
// Thus compare 2uv with t=q²-|a|-|b|, or equivalently 4ab with t|t|.
fn order(a: Number, b: Number, q: Number) -> Result<Ordering> {
    let sign = if b.num >= 0 {
        a.cmp(&b.negate()?)
    } else if a.num >= 0 {
        b.cmp(&a.negate()?)
    } else {
        Ordering::Less
    };
    let target = q.cmp(&Number::ZERO);
    if sign != target || sign.is_eq() {
        return Ok(sign.cmp(&target));
    }
    let cmp = gap(a, b, q).unwrap_or_else(|_| wide_gap(a, b, q));
    Ok(if sign.is_lt() { cmp.reverse() } else { cmp })
}

fn gap(a: Number, b: Number, q: Number) -> Result<Ordering> {
    let t = q
        .times(q)?
        .plus(abs(a)?.negate()?)?
        .plus(abs(b)?.negate()?)?;
    Ok(a.times(b)?
        .times(Number::integer(4))?
        .cmp(&t.times(abs(t)?)?))
}

// Multiply through by D = a.den * b.den * q.den². Then X=|a|D,
// Y=|b|D and Z=q²D are each below 2^508. Z-X-Y fits in 510 signed
// bits. Compare 4XY and |Z-X-Y|² by their full high and low halves.
#[cold]
fn wide_gap(a: Number, b: Number, q: Number) -> Ordering {
    use crate::value::wide::{self, Limbs};
    fn magnitude(n: i128) -> Limbs {
        let v = n.unsigned_abs();
        let mut x = [0; wide::MAX_LIMBS];
        x[0] = v as u64;
        x[1] = (v >> 64) as u64;
        x
    }
    fn product(x: &Limbs, y: &Limbs) -> [u64; 16] {
        let mut result = [0; 16];
        result[..8].copy_from_slice(&wide::mul(512, x, y));
        result[8..].copy_from_slice(&wide::umulhi(512, x, y));
        result.reverse();
        result
    }
    let mul = |x: i128, y: i128| wide::mul(512, &magnitude(x), &magnitude(y));
    let den = mul(q.den, q.den);
    let x = wide::mul(512, &mul(a.num, b.den), &den);
    let y = wide::mul(512, &mul(b.num, a.den), &den);
    let z = wide::mul(512, &mul(q.num, q.num), &mul(a.den, b.den));
    let mut t = wide::sub(512, &z, &wide::add(512, &x, &y));
    let lhs = (a.num.signum() * b.num.signum()).cmp(&0);
    let rhs = if wide::is_zero(&t) {
        Ordering::Equal
    } else if wide::msb(&t, 512) {
        t = wide::neg(512, &t);
        Ordering::Less
    } else {
        Ordering::Greater
    };
    if lhs != rhs || lhs.is_eq() {
        return lhs.cmp(&rhs);
    }
    let cmp = product(&wide::add(512, &x, &x), &wide::add(512, &y, &y)).cmp(&product(&t, &t));
    if lhs.is_lt() { cmp.reverse() } else { cmp }
}

impl Relaxation<true> {
    pub(super) fn signed_squares(
        &mut self,
        rows: &[(usize, &Factors)],
        bounds: &[Range],
        derived: &[(u32, Number, Number)],
        work: &mut Work<'_>,
        cap: usize,
    ) -> std::result::Result<(), Unknown> {
        if !(2..=64).contains(&rows.len())
            || self.atoms.len() > 256
            || work.limit.saturating_sub(work.propagations) < 8192
        {
            return Ok(());
        }
        let extended = work.limit.saturating_sub(work.propagations) >= 16_384;
        let mut known = IdMap::default();
        let mut record = |j, c: Coordinate| {
            // A second representation with an ambiguous sign must not
            // discard one whose sign was already forced.
            if !c.both {
                known.insert(j, c);
            } else if extended {
                known.entry(j).or_insert(c);
            }
        };
        for &(i, pair) in rows {
            work.step()?;
            let Some(d) = bounds[i].lo.filter(|&d| bounds[i].hi == Some(d)) else {
                continue;
            };
            work.charge(6)?;
            if let Some((j, c)) = coordinate(pair, d, bounds) {
                record(j, c);
            }
        }
        for &(i, center, square) in derived {
            work.step()?;
            if let Some((j, c)) = signed(i, center, square, bounds) {
                record(j, c);
            }
        }
        if known.len() < 2 {
            return Ok(());
        }
        if extended {
            for (&i, c) in &mut known {
                let r = bounds[i as usize];
                if c.both && (r.lo.is_some() || r.hi.is_some()) {
                    if work.expired() {
                        return Ok(());
                    }
                    work.charge(48)?;
                    c.restrict(r);
                }
            }
        }
        // Budget at most 64 extra lower endpoint comparisons. Keep the
        // original single-order test for every known-sign pair.
        let mut extra = 64;
        for (atom, sym) in &self.atoms {
            work.step()?;
            if self.cx.len() >= cap {
                break;
            }
            let [(i, Number::ONE), (j, k)] = *atom.row else {
                continue;
            };
            let (Some(a), Some(b)) = (known.get(&i), known.get(&j)) else {
                continue;
            };
            if work.expired() {
                break;
            }
            let uncertain = a.both || b.both;
            if uncertain {
                if extra == 0 {
                    continue;
                }
                extra -= 1;
            }
            work.charge(if uncertain { 48 } else { 24 })?;
            let compare = || -> Result<Option<bool>> {
                let c = a.center.add_product(k, b.center)?;
                let q = atom.bound.plus(c.negate()?)?;
                // For an unknown sign, the upper endpoint of k*v is
                // |k|*|v| for either coefficient sign. Its lower endpoint
                // is the negation. A known sign contributes a singleton.
                let scale = abs(k)?;
                let y = b
                    .signed
                    .times(if b.both { scale } else { k })?
                    .times(scale)?;
                let upper = atom.accepts(order(a.signed, y, q)?);
                if uncertain {
                    let x = if a.both { a.signed.negate()? } else { a.signed };
                    let y = if b.both { y.negate()? } else { y };
                    // Each individual comparison is monotone in the sum.
                    // Even dependent roots lie within these two bounds.
                    if upper != atom.accepts(order(x, y, q)?) {
                        return Ok(None);
                    }
                }
                Ok(Some(upper))
            };
            if let Ok(Some(value)) = compare() {
                if value {
                    self.roots.push(*sym);
                } else if let Ok(no) = self.cx.not(*sym) {
                    self.roots.push(no);
                }
            }
        }
        Ok(())
    }
}

// If (x-center)^2 = d, any real solution is center±sqrt(d).
// Reject a root only when a mandatory single-coordinate comparison
// excludes it. A negative d rules out both roots immediately.
pub(super) fn no_root(
    (i, center, d): (u32, Number, Number),
    facts: &[super::Atom],
    room: &mut usize,
) -> Option<bool> {
    if d.num < 0 {
        return Some(true);
    }
    *room = room.checked_sub(facts.len())?;
    let shift = center.negate().ok()?;
    let mut plus = true;
    let mut minus = d.num != 0;
    let negative = d.negate().ok()?;
    for a in facts {
        if a.row.as_ref() != [(i, Number::ONE)] {
            continue;
        }
        *room = room.checked_sub(48)?;
        let Ok(q) = a.bound.plus(shift) else {
            continue;
        };
        let excludes = |s| order(s, Number::ZERO, q).is_ok_and(|ord| !a.accepts(ord));
        plus = plus && !excludes(d);
        minus = minus && !excludes(negative);
        if !plus && !minus {
            return Some(true);
        }
    }
    Some(false)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn signs_zero_and_rational_ties() -> Result<()> {
        for i in -8..=8i128 {
            for j in -8..=8i128 {
                for k in -40..=40i128 {
                    let a = Number::new(i * i.abs(), 9);
                    let b = Number::new(j * j.abs(), 16);
                    let q = Number::new(k, 12);
                    assert_eq!(order(a, b, q)?, (4 * i + 3 * j).cmp(&k));
                    assert_eq!(wide_gap(a, b, q), gap(a, b, q)?);
                }
            }
        }
        Ok(())
    }

    #[test]
    fn signed_values_and_checked_overflow() -> Result<()> {
        let n = Number::integer;
        assert_eq!(order(n(2), n(3), n(3))?, Ordering::Greater);
        assert_eq!(order(n(-2), n(-3), Number::new(-13, 4))?, Ordering::Greater);
        assert_eq!(order(n(2), n(-3), Number::new(-1, 3))?, Ordering::Greater);
        assert_eq!(order(n(2), n(-3), Number::new(-1, 4))?, Ordering::Less);
        assert_eq!(order(n(2), n(-2), n(0))?, Ordering::Equal);
        assert_eq!(order(n(i128::MAX), n(1), n(i128::MAX))?, Ordering::Less);
        assert_eq!(order(n(i128::MIN), n(-1), n(i128::MIN))?, Ordering::Greater);
        assert_eq!(order(n(i128::MAX), n(i128::MIN), n(0))?, Ordering::Less);
        Ok(())
    }
}
