//! Prove signs on a bounded coordinate without bounding every variable.
//! For x in [a,b], write x = a*s + b*t where s,t >= 0 and s+t = 1.
//! The homogeneous Bernstein coefficients can themselves be polynomials.
//! Certify each using a known inequality plus an affine residual.

use super::super::Range;
use super::{Aliases, Atom, Number, Polynomial, Products, Unknown, Work};

type Known<'a> = (&'a Atom, Polynomial);

impl Polynomial {
    fn add_scaled(&mut self, p: &Self, k: Number, room: &mut usize) -> Option<()> {
        if k != Number::ZERO {
            *room = room.checked_sub(p.0.len() + 1)?;
            for (&(i, j), &a) in &p.0 {
                self.add(i, j, a.times(k).ok()?)?;
            }
        }
        Some(())
    }

    // Write self as q + (x-a)*r. All columns left in q or r retain their
    // original meanings, even if they depend on x.
    fn split(
        &self,
        x: u32,
        a: Number,
        products: &Products,
        room: &mut usize,
    ) -> Option<(Self, Option<Self>)> {
        *room = room.checked_sub(self.0.len() + 1)?;
        let mut q = Self::default();
        let mut row = Vec::new();
        let mut bound = Number::ZERO;
        for (&(i, j), &c) in &self.0 {
            let other = if i == x {
                j
            } else if j == x {
                i
            } else {
                q.add(i, j, c)?;
                continue;
            };
            let ca = c.times(a).ok()?;
            if other == x {
                // x² = a² + (x-a)*(x+a).
                q.add(0, 0, ca.times(a).ok()?)?;
                bound = bound.plus(ca.negate().ok()?).ok()?;
            } else {
                q.add(0, other, ca)?;
            }
            if other == 0 {
                bound = bound.plus(c.negate().ok()?).ok()?;
            } else {
                row.push((other, c));
            }
        }
        if bound == Number::ZERO && row.is_empty() {
            return Some((q, None));
        }
        let a = Atom {
            row: row.into(),
            bound,
            lower: false,
            strict: false,
        };
        let (r, _) = Self::expanded(&a, products, &Aliases::default(), room)?;
        Some((q, Some(r)))
    }

    fn floor(&self, bounds: &[Range]) -> Option<bool> {
        let mut sum = Number::ZERO;
        for (&(i, j), &c) in &self.0 {
            if i != 0 {
                return None;
            }
            let r = bounds[j as usize];
            let end = if j == 0 {
                Number::ONE
            } else if c.num > 0 {
                r.lo?
            } else {
                r.hi?
            };
            sum = sum.add_product(c, end).ok()?;
        }
        (sum.num >= 0).then_some(sum.num > 0)
    }

    fn nonnegative(&self, known: &[Known<'_>], bounds: &[Range], room: &mut usize) -> Option<bool> {
        *room = room.checked_sub(self.0.len() + 1)?;
        if let Some(strict) = self.floor(bounds) {
            return Some(strict);
        }
        let (&key, &c) = self.0.range((1, 0)..).next()?;
        for (a, f) in known {
            *room = room.checked_sub(1)?;
            let Some(&v) = f.0.get(&key) else { continue };
            let ratio = c.divide(v).ok()?;
            if (ratio.num > 0) != a.lower {
                continue;
            }
            let mut r = Self::default();
            r.add_scaled(self, Number::ONE, room)?;
            r.add_scaled(f, ratio.negate().ok()?, room)?;
            if let Some(strict) = r.floor(bounds) {
                return Some(strict || a.strict);
            }
        }
        None
    }
}

fn coefficients(
    p: &Polynomial,
    axis: u32,
    range: (Number, Number),
    products: &Products,
    room: &mut usize,
) -> Option<Vec<Polynomial>> {
    let (a, b) = range;
    let width = b.plus(a.negate().ok()?).ok()?;
    let (first, mut next) = p.split(axis, a, products, room)?;
    let mut parts = vec![first];
    while let Some(p) = next {
        if parts.len() > 6 {
            return None;
        }
        let (c, r) = p.split(axis, a, products, room)?;
        parts.push(c);
        next = r;
    }
    if parts.len() < 3 {
        return None;
    }
    let mut values = vec![parts.pop()?];
    while let Some(q) = parts.pop() {
        // Homogenize q + (x-a)*r as q*(s+t)^d + (b-a)*t*r.
        let d = values.len();
        let mut raised = Vec::with_capacity(d + 1);
        let mut choose = 1;
        for j in 0..=d {
            let mut c = Polynomial::default();
            c.add_scaled(&q, Number::integer(choose as i128), room)?;
            if j > 0 {
                c.add_scaled(&values[j - 1], width, room)?;
            }
            raised.push(c);
            choose = choose * (d - j) / (j + 1);
        }
        values = raised;
    }
    Some(values)
}

fn impossible(
    (a, p): &Known<'_>,
    known: &[Known<'_>],
    bounds: &[Range],
    products: &Products,
    room: &mut usize,
) -> Option<bool> {
    let (x, lo, hi) = p.0.keys().find_map(|&(i, j)| {
        if i == 0 {
            return None;
        }
        [(i, j), (j, i)].into_iter().find_map(|(x, y)| {
            let r = bounds[x as usize];
            let (lo, hi) = (r.lo?, r.hi?);
            (lo < hi && products.rows.binary_search_by_key(&y, |&(v, _)| v).is_ok())
                .then_some((x, lo, hi))
        })
    })?;
    let values = coefficients(p, x, (lo, hi), products, room)?;
    let mut positive = false;
    let mut ends = [false; 2];
    for (j, value) in values.iter().enumerate() {
        let mut q = Polynomial::default();
        q.add_scaled(
            value,
            if a.lower {
                Number::MINUS_ONE
            } else {
                Number::ONE
            },
            room,
        )?;
        let strict = q.nonnegative(known, bounds, room)?;
        positive |= strict;
        if j == 0 {
            ends[0] = strict;
        }
        if j + 1 == values.len() {
            ends[1] = strict;
        }
    }
    if a.strict {
        return Some(true);
    }
    // A positive coefficient gives strict positivity in the interior.
    // At an included endpoint its own coefficient must be positive.
    *room = room.checked_sub(known.len())?;
    for (b, _) in known {
        if b.strict && b.row.as_ref() == [(x, Number::ONE)] {
            ends[0] |= b.lower && b.bound == lo;
            ends[1] |= !b.lower && b.bound == hi;
        }
    }
    Some(positive && ends.into_iter().all(|v| v))
}

pub(in super::super) fn refutes(
    facts: &[Atom],
    bounds: &[Range],
    products: &Products,
    work: &mut Work<'_>,
) -> Result<bool, Unknown> {
    const CAP: usize = 8192;
    if bounds.len() > 64
        || !(2..=32).contains(&facts.len())
        || products.rows.len() < 2
        || work.limit.saturating_sub(work.propagations) < CAP as u64
    {
        return Ok(false);
    }
    work.charge(bounds.len() + facts.len())?;
    if !bounds
        .iter()
        .any(|r| matches!((r.lo,r.hi),(Some(lo),Some(hi)) if lo<hi))
    {
        return Ok(false);
    }
    let mut room = CAP;
    let mut known = Vec::new();
    for a in facts {
        let before = room;
        if let Some((p, _)) = Polynomial::expanded(a, products, &Aliases::default(), &mut room) {
            known.push((a, p));
        }
        work.charge(before - room)?;
    }
    for a in &known {
        let before = room;
        let found = impossible(a, &known, bounds, products, &mut room);
        work.charge(before - room)?;
        if found == Some(true) {
            return Ok(true);
        }
    }
    Ok(false)
}
