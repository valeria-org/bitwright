//! Propagate absolute bounds from sums of nonnegative squares. The
//! premises come from the asserted conjunction in this check. A guarded
//! square or a sum with a negative term cannot justify these bounds.

use super::super::super::Products;
use super::directions::Directions;
use super::{
    Atom, Factors, Form, Number, Range, Relaxation, Unknown, Work, column, sqrt, unsupported,
};
use std::collections::BTreeMap;

fn abs(n: Number) -> Option<Number> {
    if n.num < 0 { n.negate().ok() } else { Some(n) }
}

#[derive(Clone, Copy)]
struct Limit {
    value: Number,
    strict: bool,
}

/// One coordinate x = center + radius*u in an asserted diagonal
/// quadratic bound. Squared normalized coordinates from the same
/// source sum to at most one.
struct Coordinate {
    source: usize,
    center: Number,
    radius_squared: Number,
    strict: bool,
}

#[derive(Default)]
pub(super) struct Magnitudes {
    limits: BTreeMap<u32, Limit>,
    source: usize,
    coordinates: BTreeMap<u32, Coordinate>,
    pub(super) directions: Directions,
}

impl Magnitudes {
    fn insert(&mut self, v: u32, bound: Limit) {
        let old = self.limits.entry(v).or_insert(bound);
        if bound.value < old.value || bound.value == old.value && bound.strict {
            *old = bound;
        }
    }

    pub(super) fn collect(
        &mut self,
        a: &Atom,
        products: &Products,
        bounds: &mut [Range],
        work: &mut Work<'_>,
    ) -> Result<(), Unknown> {
        if a.lower || a.bound.num < 0 || a.row.len() > 4096 {
            return Ok(());
        }
        work.charge(a.row.len())?;
        // Check the whole sum before using one term. A positive weight
        // c on f² gives |f| <= sqrt(bound/c) with the original strictness.
        let mut terms = Vec::new();
        for &(i, c) in &*a.row {
            if c.num <= 0 {
                return Ok(());
            }
            let Ok(j) = products.rows.binary_search_by_key(&i, |&(v, _)| v) else {
                return Ok(());
            };
            let (f, g) = &*products.rows[j].1;
            work.charge(1 + f.row.len())?;
            if f != g {
                return Ok(());
            }
            if let &[(v, k)] = &*f.row {
                terms.push((v, k, f.offset, c));
            }
        }
        if !a.strict && a.bound.num > 0 && terms.len() == a.row.len() {
            self.directions.record(a.bound, &terms);
        }
        let joint = terms.len() > 1 && a.bound.num > 0;
        self.source += 1;
        for (v, k, b, c) in terms {
            let Ok(norm) = a.bound.divide(c) else {
                continue;
            };
            let Ok(center) = b.negate().and_then(|d| d.divide(k)) else {
                continue;
            };
            // Store squared radii even if a single radius is irrational.
            // Two such radii can still have an exact rational product.
            if joint
                && let Ok(radius_squared) = norm.divide(k).and_then(|d| d.divide(k))
                // A weaker copy of the same axis must not erase a
                // strict estimate recorded earlier in this check.
                && !self.coordinates.get(&v).is_some_and(|old| {
                    old.strict && !a.strict && old.center==center && old.radius_squared==radius_squared
                })
            {
                self.coordinates.insert(
                    v,
                    Coordinate {
                        source: self.source,
                        center,
                        radius_squared,
                        strict: a.strict,
                    },
                );
            }
            let Some(radius) = sqrt(norm).and_then(|r| r.divide(k).ok()).and_then(abs) else {
                continue;
            };
            if let Some(value) = abs(center).and_then(|d| d.plus(radius).ok()) {
                self.insert(
                    v,
                    Limit {
                        value,
                        strict: a.strict,
                    },
                );
            }
            // Project the whole interval, retaining the translation.
            // Closing an open endpoint is sufficient for linear cuts.
            let range = &mut bounds[v as usize];
            if let Ok(lo) = radius.negate().and_then(|d| center.plus(d)) {
                range.lo = Some(range.lo.map_or(lo, |x| x.max(lo)));
            }
            if let Ok(hi) = center.plus(radius) {
                range.hi = Some(range.hi.map_or(hi, |x| x.min(hi)));
            }
        }
        Ok(())
    }

    /// Write the factors as A + r*u and B + s*v with r,s nonnegative.
    /// When both coordinates come from one sum of squares,
    /// 2|uv| <= u² + v² <= 1. Thus the product magnitude is at most
    /// |A*B| + |A|s + |B|r + r*s/2. Keep the two source terms distinct.
    fn coupled(&self, x: &Form, y: &Form) -> Option<Limit> {
        let factor = |f: &Form| {
            let &[(v, k)] = &*f.row else { return None };
            let c = self.coordinates.get(&v)?;
            let r2 = c.radius_squared.times(k).ok()?.times(k).ok()?;
            let a = f.offset.add_product(k, c.center).ok()?;
            Some((v, c, r2, abs(a)?))
        };
        let (i, a, r2, u) = factor(x)?;
        let (j, b, s2, v) = factor(y)?;
        if i == j || a.source != b.source {
            return None;
        }
        let rs = sqrt(r2.times(s2).ok()?)?;
        let mut value = u.times(v).ok()?.add_product(rs, Number::new(1, 2)).ok()?;
        for (c, n) in [(u, s2), (v, r2)] {
            if c != Number::ZERO {
                value = value.add_product(c, sqrt(n)?).ok()?;
            }
        }
        Some(Limit {
            value,
            strict: a.strict,
        })
    }

    fn affine(&self, f: &Form, bounds: &[Range]) -> Option<Limit> {
        let mut value = abs(f.offset)?;
        let mut strict = false;
        for &(v, c) in &*f.row {
            let r = if let Some(&known) = self.limits.get(&v) {
                known
            } else {
                let b = bounds[v as usize];
                Limit {
                    value: abs(b.lo?)?.max(abs(b.hi?)?),
                    strict: false,
                }
            };
            value = value.add_product(abs(c)?, r.value).ok()?;
            strict |= r.strict;
        }
        Some(Limit { value, strict })
    }

    pub(super) fn apply(
        mut self,
        r: &mut Relaxation<true>,
        rows: &[(usize, &Factors)],
        bounds: &[Range],
        work: &mut Work<'_>,
        cap: usize,
    ) -> Result<(), Unknown> {
        if self.limits.is_empty() && self.coordinates.is_empty() {
            return Ok(());
        }
        for &(i, (x, y)) in rows {
            work.charge(1 + x.row.len() + y.row.len())?;
            if let Some(limit) = self.coupled(x, y) {
                self.insert(i as u32, limit);
            }
            if let Some(a) = self.affine(x, bounds)
                && let Some(b) = self.affine(y, bounds)
                // If a narrow fractional product cannot be represented,
                // multiplication by a factor bounded by one still cannot
                // increase the other magnitude.
                && let Some(value) = a.value.times(b.value).ok()
                    .or_else(|| (a.value <= Number::ONE).then_some(b.value))
                    .or_else(|| (b.value <= Number::ONE).then_some(a.value))
            {
                // A zero factor can attain a product of zero regardless
                // of a strict upper bound on the other factor.
                let strict = value.num > 0 && (a.strict || b.strict);
                self.insert(i as u32, Limit { value, strict });
            }
        }
        for (v, b) in self.limits {
            work.step()?;
            if r.cx.len() >= cap {
                break;
            }
            let term = column(v as usize);
            let range = bounds[v as usize];
            let min = b.value.negate().map_err(unsupported)?;
            let lo = Form::constant(range.lo.map_or(min, |x| x.max(min)));
            let hi = Form::constant(range.hi.map_or(b.value, |x| x.min(b.value)));
            for (x, y, edge) in [
                (&lo, &term, lo.offset == min),
                (&term, &hi, hi.offset == b.value),
            ] {
                let pred = if edge && b.strict {
                    let ge = r.le(y, x).map_err(unsupported)?;
                    r.cx.not(ge).map_err(unsupported)?
                } else {
                    r.le(x, y).map_err(unsupported)?
                };
                r.roots.push(pred);
            }
        }
        Ok(())
    }
}
