//! Refute homogeneous quadratic comparisons on a three-dimensional cone.
//!
//! Write the mandatory homogeneous linear inequalities as A x >= 0.
//! If A has rank three, x -> A x is injective. Normalizing the sum of
//! the entries of A x to one gives a compact polygon since its image
//! is closed in the simplex. Each vertex is cut out
//! by at least two independent active rows, even for a segment or point.
//! Thus every feasible nonzero x is a nonnegative combination of oriented
//! cross products of row pairs. Using the closed cone here is safe.
//!
//! For Q(x) = B(x,x), nonnegative B on all pairs implies Q(x) >= 0.
//! If every diagonal B(v,v) is strictly positive, Q(x) > 0 for x != 0.
//! A strict homogeneous linear premise excludes x = 0. The same holds
//! with all signs reversed. Equalities contribute both weak comparisons.
//! Rank deficiency, overflow or exhausted work leave the question open.

use super::super::super::super::{Field, Scalar};
use super::{Factors, Number, Unknown, Work, field, witness::Facts};
use std::cmp::Ordering;
use std::collections::BTreeMap;

type Vector = [Scalar; 3];
const ZERO: Vector = [Scalar::ZERO; 3];
const CAP: usize = 96_000;

struct Proof<'a> {
    field: Field,
    room: usize,
    expired: &'a dyn Fn() -> bool,
}

impl Proof<'_> {
    fn charge(&mut self, cost: usize) -> Option<()> {
        self.room = self.room.checked_sub(cost)?;
        (!(self.expired)()).then_some(())
    }
    fn dot(&self, x: Vector, y: Vector) -> Option<Scalar> {
        x.into_iter().zip(y).try_fold(Scalar::ZERO, |s, (a, b)| {
            s.plus(self.field.times(a, b).ok()?).ok()
        })
    }
    fn cross(&self, x: Vector, y: Vector) -> Option<Vector> {
        let mut r = ZERO;
        for (i, t) in r.iter_mut().enumerate() {
            let j = (i + 1) % 3;
            let k = (i + 2) % 3;
            *t = self
                .field
                .times(x[j], y[k])
                .ok()?
                .plus(self.field.times(x[k], y[j]).ok()?.negate().ok()?)
                .ok()?;
        }
        Some(r)
    }
    fn rays(&mut self, rows: &[Vector]) -> Option<Vec<Vector>> {
        let mut rays = Vec::new();
        let mut rank_three = false;
        for (i, &x) in rows.iter().enumerate() {
            for &y in &rows[..i] {
                self.charge(12)?;
                let mut r = self.cross(x, y)?;
                if r == ZERO {
                    continue;
                }
                let mut lo = false;
                let mut hi = false;
                for &a in rows {
                    self.charge(6)?;
                    match self.field.compare(self.dot(a, r)?, Scalar::ZERO) {
                        Ordering::Less => lo = true,
                        Ordering::Greater => hi = true,
                        Ordering::Equal => continue,
                    }
                    rank_three = true;
                    if lo && hi {
                        break;
                    }
                }
                if lo == hi {
                    continue;
                }
                if lo {
                    for v in &mut r {
                        *v = v.negate().ok()?;
                    }
                }
                if rays.len() >= 32 {
                    return None;
                }
                rays.push(r);
            }
        }
        rank_three.then_some(rays)
    }
    fn excludes(
        &mut self,
        q: &Polynomial,
        rays: &[Vector],
        lower: bool,
        strict: bool,
    ) -> Option<bool> {
        // For a lower bound, Q >= 0 (or Q > 0) can be contradicted
        // only if every polarization is nonpositive. Reverse for upper.
        let allowed = if lower {
            Ordering::Greater
        } else {
            Ordering::Less
        };
        for (i, &v) in rays.iter().enumerate() {
            for (other, &w) in rays[..=i].iter().enumerate() {
                self.charge(1 + 6 * q.0.len())?;
                // Evaluate 2 B(v,w), including both copies of a diagonal.
                let mut b = Scalar::ZERO;
                for (&(j, k), &c) in &q.0 {
                    let a = self.field.times(v[j - 1], w[k - 1]).ok()?;
                    let d = self.field.times(w[j - 1], v[k - 1]).ok()?;
                    b = b.plus(self.field.times(a.plus(d).ok()?, c).ok()?).ok()?;
                }
                let s = self.field.compare(b, Scalar::ZERO);
                if s == allowed || (s.is_eq() && i == other && !strict) {
                    return Some(false);
                }
            }
        }
        // Full rank with no rays means the closed cone contains only zero.
        Some(true)
    }
}

// Sorted pairs denote monomials. Index 0 is the constant factor 1.
// Only degree at most two is supported. Never truncate a higher term.
#[derive(Default)]
struct Polynomial(BTreeMap<(usize, usize), Scalar>);
impl Polynomial {
    fn add(&mut self, key: (usize, usize), value: Scalar) -> Option<()> {
        let c = self
            .0
            .get(&key)
            .copied()
            .unwrap_or_default()
            .plus(value)
            .ok()?;
        if c == Scalar::ZERO {
            self.0.remove(&key);
        } else {
            self.0.insert(key, c);
        }
        Some(())
    }
    fn affine(
        row: &[(u32, Number)],
        offset: Number,
        columns: &[Option<Self>],
        proof: &mut Proof<'_>,
    ) -> Option<Self> {
        proof.charge(1 + row.len())?;
        let mut out = Self::default();
        out.add((0, 0), Scalar::rational(offset))?;
        for &(i, k) in row {
            let p = columns.get(i as usize)?.as_ref()?;
            proof.charge(3 * p.0.len())?;
            for (&key, &c) in &p.0 {
                out.add(key, proof.field.times(Scalar::rational(k), c).ok()?)?;
            }
        }
        Some(out)
    }
    fn product(pair: &Factors, columns: &[Option<Self>], proof: &mut Proof<'_>) -> Option<Self> {
        let x = Self::affine(&pair.0.row, pair.0.offset, columns, proof)?;
        let y = Self::affine(&pair.1.row, pair.1.offset, columns, proof)?;
        proof.charge(1 + 4 * x.0.len() * y.0.len())?;
        let mut out = Self::default();
        for (&(i, j), &a) in &x.0 {
            for (&(k, l), &b) in &y.0 {
                let key = if j == 0 {
                    (k, l)
                } else if l == 0 {
                    (i, j)
                } else if i == 0 && k == 0 {
                    (j.min(l), j.max(l))
                } else {
                    return None;
                };
                out.add(key, proof.field.times(a, b).ok()?)?;
            }
        }
        Some(out)
    }
}

// Select a fourth coordinate only if a mandatory equation fixes its
// square and an independent one-coordinate bound fixes its sign. Both
// facts must refer to the same free input, never a sampled value. The
// coefficients of every subsequent polynomial use this single field.
fn fixed_root(
    facts: &Facts,
    axes: &[usize],
    products: &[(usize, &Factors)],
    proof: &mut Proof<'_>,
) -> Option<(usize, Scalar)> {
    for eq in &facts.equations {
        proof.charge(1)?;
        let [(column, k)] = *eq.row else {
            continue;
        };
        proof.charge(products.len())?;
        let Some((_, pair)) = products.iter().find(|(i, _)| *i == column as usize) else {
            continue;
        };
        let (a, b) = pair;
        let ([(i, c)], [(j, d)]) = (&*a.row, &*b.row) else {
            continue;
        };
        let axis = *i as usize;
        if i != j || a.offset != Number::ZERO || b.offset != Number::ZERO || !axes.contains(&axis) {
            continue;
        }
        let divisor = k.times(*c).ok()?.times(*d).ok()?;
        if divisor == Number::ZERO {
            continue;
        }
        let square = eq.bound.divide(divisor).ok()?;
        if square.num <= 0 {
            continue;
        }
        proof.charge(facts.bounds.len())?;
        let Some(positive) = facts.bounds.iter().find_map(|r| {
            let [(v, Number::ONE)] = *r.row else {
                return None;
            };
            (v == *i
                && (if r.lower {
                    r.bound.num >= 0
                } else {
                    r.bound.num <= 0
                }))
            .then_some(r.lower)
        }) else {
            continue;
        };
        let f = field::active(Field::new(square));
        let root = f.root(square)?;
        let x = if positive { root } else { root.negate().ok()? };
        if f.times(x, x).ok()? != Scalar::rational(square)
            || f.compare(x, Scalar::ZERO).is_gt() != positive
        {
            return None;
        }
        proof.field = f;
        return Some((axis, x));
    }
    None
}

fn prove(
    facts: &Facts,
    live: &[bool],
    products: &[(usize, &Factors)],
    proof: &mut Proof<'_>,
) -> Option<bool> {
    proof.charge(live.len() + products.len())?;
    let mut free = live.to_vec();
    for &(i, _) in products {
        free[i] = false;
    }
    let mut axes: Vec<_> = (1..free.len()).filter(|&i| free[i]).collect();
    if !(3..=4).contains(&axes.len()) {
        return None;
    }
    let mut columns: Vec<_> = (0..live.len()).map(|_| None).collect();
    if axes.len() == 4 {
        let (axis, x) = fixed_root(facts, &axes, products, proof)?;
        axes.retain(|&i| i != axis);
        columns[axis] = Some(Polynomial(BTreeMap::from([((0, 0), x)])));
    }
    debug_assert_eq!(axes.len(), 3);
    for (j, &i) in axes.iter().enumerate() {
        columns[i] = Some(Polynomial(BTreeMap::from([((0, j + 1), Scalar::ONE)])));
    }
    for &(i, pair) in products {
        columns[i] = Some(Polynomial::product(pair, &columns, proof)?);
    }
    let mut rows = Vec::new();
    let mut strict = false;
    let mut tests = Vec::new();
    for a in &facts.bounds {
        let p = Polynomial::affine(&a.row, a.bound.negate().ok()?, &columns, proof)?;
        if !p.0.is_empty() && p.0.keys().all(|&(i, _)| i != 0) {
            tests.push((p, a.lower, a.strict));
            continue;
        }
        if p.0.is_empty() || p.0.keys().any(|&(i, j)| i != 0 || j == 0) {
            continue;
        }
        let mut row = ZERO;
        for ((_, j), v) in p.0 {
            row[j - 1] = if a.lower { v } else { v.negate().ok()? };
        }
        rows.push(row);
        strict |= a.strict;
        if rows.len() > 24 {
            return None;
        }
    }
    if rows.len() < 3 || !tests.iter().any(|&(_, _, open)| strict || open) {
        return None;
    }
    let rays = proof.rays(&rows)?;
    for (q, lower, open) in tests {
        if (strict || open) && proof.excludes(&q, &rays, lower, open)? {
            return Some(true);
        }
    }
    Some(false)
}

pub(super) fn refutes(
    facts: &Facts,
    live: &[bool],
    products: &[(usize, &Factors)],
    work: &mut Work<'_>,
) -> Result<bool, Unknown> {
    if live.len() > 256
        || facts.bounds.len() < 4
        || !facts.bounds.iter().any(|a| a.strict)
        || products.is_empty()
        || work.expired()
    {
        return Ok(false);
    }
    let cap = ((work.limit.saturating_sub(work.propagations) / 16).min(CAP as u64)) as usize;
    if cap < 4096 {
        return Ok(false);
    }
    let mut proof = Proof {
        field: field::active(None),
        room: cap,
        expired: &|| work.expired(),
    };
    let result = prove(facts, live, products, &mut proof);
    work.charge(cap - proof.room)?;
    if work.expired() {
        return Err(Unknown::Deadline);
    }
    Ok(result == Some(true))
}
