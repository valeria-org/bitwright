//! Small exact sign certificates from a single polynomial variable.
//! Reduce a bounded-degree expansion by fixed quadratic equations.
//! Keep only coefficients over the rationals. A surviving univariate
//! comparison can have a fixed sign or be a scaled perfect square.

use super::{Atom, Factors, Number, Range, Unknown, Work};

const DEGREE: usize = 16;
type Relation = (Number, Number);

// (a*x + b)(c*x + d) = k entails x² = alpha*x + beta, even when
// the two roots are irrational. Neither a sign nor a root is chosen.
fn relation((x, y): &Factors, k: Number) -> Option<(usize, Relation)> {
    let (&[(i, a)], &[(j, c)]) = (&*x.row, &*y.row) else {
        return None;
    };
    if i != j {
        return None;
    }
    let ac = a.times(c).ok()?;
    let linear = a.times(y.offset).ok()?.add_product(c, x.offset).ok()?;
    let alpha = linear.negate().ok()?.divide(ac).ok()?;
    let beta = k
        .add_product(x.offset.negate().ok()?, y.offset)
        .ok()?
        .divide(ac)
        .ok()?;
    Some((i as usize, (alpha, beta)))
}

struct Polynomial {
    variable: usize,
    // Coefficients in ascending degree. Constants have variable zero.
    terms: Vec<Number>,
}

impl Polynomial {
    fn constant(x: Number) -> Self {
        Self {
            variable: 0,
            terms: vec![x],
        }
    }

    fn include(&mut self, other: &Self) -> Option<()> {
        if self.variable == 0 {
            self.variable = other.variable;
        }
        (other.variable == 0 || self.variable == other.variable).then_some(())
    }

    fn trim(mut self) -> Self {
        while self.terms.len() > 1 && self.terms.last() == Some(&Number::ZERO) {
            self.terms.pop();
        }
        if self.terms.len() == 1 {
            self.variable = 0;
        }
        self
    }

    fn affine(
        row: &[(u32, Number)],
        offset: Number,
        columns: &[Option<Self>],
        room: &mut usize,
    ) -> Option<Self> {
        if row.len() > 32 {
            return None;
        }
        *room = room.checked_sub(1 + row.len())?;
        let mut p = Self::constant(offset);
        for &(i, k) in row {
            let other = columns.get(i as usize)?.as_ref()?;
            p.include(other)?;
            *room = room.checked_sub(other.terms.len())?;
            if p.terms.len() < other.terms.len() {
                p.terms.resize(other.terms.len(), Number::ZERO);
            }
            for (dst, &v) in p.terms.iter_mut().zip(&other.terms) {
                *dst = dst.add_product(k, v).ok()?;
            }
        }
        Some(p.trim())
    }

    fn multiply(
        (x, y): &Factors,
        columns: &[Option<Self>],
        equations: &[Option<Relation>],
        room: &mut usize,
    ) -> Option<Self> {
        let a = Self::affine(&x.row, x.offset, columns, room)?;
        let b = Self::affine(&y.row, y.offset, columns, room)?;
        let n = a.terms.len() + b.terms.len() - 1;
        if n > DEGREE + 1 {
            return None;
        }
        *room = room.checked_sub(a.terms.len() * b.terms.len() + 2 * n)?;
        let mut p = Self {
            variable: a.variable,
            terms: vec![Number::ZERO; n],
        };
        p.include(&b)?;
        for (i, &u) in a.terms.iter().enumerate() {
            for (j, &v) in b.terms.iter().enumerate() {
                p.terms[i + j] = p.terms[i + j].add_product(u, v).ok()?;
            }
        }
        if let Some((alpha, beta)) = equations[p.variable] {
            while p.terms.len() > 2 {
                let t = p.terms.pop()?;
                let n = p.terms.len();
                p.terms[n - 1] = p.terms[n - 1].add_product(alpha, t).ok()?;
                p.terms[n - 2] = p.terms[n - 2].add_product(beta, t).ok()?;
            }
        }
        Some(p.trim())
    }

    /// Check p = x^k*(c*q² + b) with monic q and a known sign for x^k.
    /// The leading coefficients determine q. Verify each remaining
    /// coefficient exactly. A nonzero b can prove a strict sign.
    fn square(&self, a: &Atom, r: Range, nonzero: bool, room: &mut usize) -> Option<bool> {
        let start = self.terms.iter().position(|v| v.num != 0)?;
        if !a.strict && start > 0 && !nonzero {
            return Some(false);
        }
        let t = &self.terms[start..];
        let lower = if start.is_multiple_of(2) || r.lo.is_some_and(|x| x.num >= 0) {
            a.lower
        } else if r.hi.is_some_and(|x| x.num <= 0) {
            !a.lower
        } else {
            return Some(false);
        };
        let c = *t.last()?;
        if t.len() < 3 || t.len().is_multiple_of(2) || (c.num < 0) != lower {
            return Some(false);
        }
        *room = room.checked_sub(t.len() * t.len())?;
        let n = t.len() / 2;
        let mut q = vec![Number::ONE];
        for (i, &v) in t.iter().rev().enumerate().skip(1) {
            let mut s = Number::ZERO;
            for j in i.saturating_sub(n).max(1)..=n.min(i - 1) {
                s = s.add_product(q[j], q[i - j]).ok()?;
            }
            if i <= n {
                let h = v.divide(c).ok()?.plus(s.negate().ok()?).ok()?;
                q.push(h.times(Number::new(1, 2)).ok()?);
            } else {
                let expected = c.times(s).ok()?;
                if v != expected {
                    return Some(i + 1 == t.len() && (v < expected) == lower);
                }
            }
        }
        Some(a.strict)
    }

    fn excludes(&self, a: &Atom, bounds: &[Range], nonzero: &[bool], room: &mut usize) -> bool {
        let r = bounds[self.variable];
        let positive = r.lo.is_some_and(|x| x.num >= 0);
        let negative = r.hi.is_some_and(|x| x.num <= 0);
        let sign = self.terms.iter().enumerate().all(|(i, c)| {
            if c.num == 0 {
                return true;
            }
            if i % 2 == 0 || positive {
                return (c.num < 0) == a.lower;
            }
            negative && (c.num > 0) == a.lower
        });
        if sign
            && (a.strict || self.terms[0].num != 0 || self.variable != 0 && nonzero[self.variable])
        {
            return true;
        }
        self.square(a, r, nonzero[self.variable], room) == Some(true)
    }
}

pub(super) fn refutes(
    facts: &[Atom],
    bounds: &[Range],
    rows: &[(usize, &Factors)],
    work: &mut Work<'_>,
) -> Result<bool, Unknown> {
    const CAP: usize = 8192;
    if bounds.len() > 128
        || facts.len() > 64
        || facts.is_empty()
        || rows.len() < 2
        || work.limit.saturating_sub(work.propagations) < CAP as u64
    {
        return Ok(false);
    }
    work.charge(bounds.len() + facts.len() + rows.len())?;
    let fixed = |i: usize| bounds[i].lo.filter(|&x| bounds[i].hi == Some(x));
    let mut equations = vec![None; bounds.len()];
    let mut nonzero: Vec<_> = bounds
        .iter()
        .map(|r| r.lo.is_some_and(|x| x.num > 0) || r.hi.is_some_and(|x| x.num < 0))
        .collect();
    for a in facts {
        if a.strict
            && a.bound == Number::ZERO
            && let &[(i, _)] = &*a.row
        {
            nonzero[i as usize] = true;
        }
    }
    for &(i, pair) in rows {
        if let Some(t) = fixed(i)
            && let Some((v, eq)) = relation(pair, t)
        {
            equations[v] = Some(eq);
        }
    }
    let mut room = CAP;
    let mut columns = Vec::with_capacity(bounds.len());
    let mut products = rows.iter().copied().peekable();
    for i in 0..bounds.len() {
        let before = room;
        let product = products.next_if(|&(v, _)| v == i);
        let p = if let Some(value) = fixed(i) {
            Some(Polynomial::constant(value))
        } else if let Some((_, pair)) = product {
            Polynomial::multiply(pair, &columns, &equations, &mut room)
        } else {
            Some(Polynomial {
                variable: i,
                terms: vec![Number::ZERO, Number::ONE],
            })
        };
        columns.push(p);
        work.charge(before - room)?;
    }
    for a in facts {
        let Ok(offset) = a.bound.negate() else {
            continue;
        };
        let before = room;
        let impossible = Polynomial::affine(&a.row, offset, &columns, &mut room)
            .is_some_and(|p| p.excludes(a, bounds, &nonzero, &mut room));
        work.charge(before - room)?;
        if impossible {
            return Ok(true);
        }
    }
    Ok(false)
}
