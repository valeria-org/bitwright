//! Small exact sign certificates from a single polynomial variable.
//! Reduce a bounded-degree expansion by fixed quadratic equations.
//! Keep only coefficients over the rationals. A surviving univariate
//! comparison can have a fixed sign or be a scaled perfect square.

use super::super::super::super::Root;
use super::{Atom, Factors, Form, Number, Range, Relaxation, Unknown, Work, column};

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

    // If f=0 and g!=0 on the current check, an exact identity
    // f = a*g*(x²+b*x+c)^m with a!=0 and m in {1,2} forces that
    // quadratic to vanish. Never discard an unverified remainder.
    fn forced_square(&self, g: &Self, room: &mut usize) -> Option<(u32, Number, Number)> {
        if self.variable == 0 || self.variable != g.variable {
            return None;
        }
        let degree = self.terms.len().checked_sub(g.terms.len())?;
        if !matches!(degree, 2 | 4) {
            return None;
        }
        *room = room.checked_sub(24 + self.terms.len() + 2 * (degree + 1) * g.terms.len())?;
        let mut r = self.terms.clone();
        let mut q = [Number::ZERO; 5];
        let last = g.terms.len() - 1;
        for i in (0..=degree).rev() {
            q[i] = r[i + last].divide(g.terms[last]).ok()?;
            let k = q[i].negate().ok()?;
            for (j, &v) in g.terms.iter().enumerate() {
                r[i + j] = r[i + j].add_product(k, v).ok()?;
            }
        }
        if r.iter().any(|v| v.num != 0) {
            return None;
        }
        let monic = |i: usize| q[i].divide(q[degree]).ok();
        let half = Number::new(1, 2);
        let mut b = monic(degree - 1)?;
        let mut c = monic(degree - 2)?;
        if degree == 4 {
            // Recover b and c from x³ and x². Check the two remaining
            // coefficients before treating a quartic as a repeated square.
            b = b.times(half).ok()?;
            c = c.add_product(b.negate().ok()?, b).ok()?.times(half).ok()?;
            if b.plus(b).ok()?.times(c).ok()? != monic(1)? || c.times(c).ok()? != monic(0)? {
                return None;
            }
        }
        let center = b.negate().ok()?.times(half).ok()?;
        let d = c.negate().ok()?.add_product(center, center).ok()?;
        Some((self.variable as u32, center, d))
    }

    fn forbidden(&self, facts: &super::witness::Facts) -> Vec<Number> {
        facts
            .exclusions
            .iter()
            .filter_map(|a| {
                (a.row.as_ref() == [(self.variable as u32, Number::ONE)]).then_some(a.bound)
            })
            .collect()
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

fn columns(
    n: usize,
    fixed: impl Fn(usize) -> Option<Number>,
    rows: &[(usize, &Factors)],
    equations: &[Option<Relation>],
    room: &mut usize,
    work: &mut Work<'_>,
) -> Result<Vec<Option<Polynomial>>, Unknown> {
    let mut columns = Vec::with_capacity(n);
    let mut products = rows.iter().copied().peekable();
    for i in 0..n {
        let before = *room;
        let product = products.next_if(|&(v, _)| v == i);
        let p = if let Some(value) = fixed(i) {
            Some(Polynomial::constant(value))
        } else if let Some((_, pair)) = product {
            Polynomial::multiply(pair, &columns, equations, room)
        } else {
            Some(Polynomial {
                variable: i,
                terms: vec![Number::ZERO, Number::ONE],
            })
        };
        columns.push(p);
        work.charge(before - *room)?;
    }
    Ok(columns)
}

pub(super) fn proposals(
    facts: &super::witness::Facts,
    n: usize,
    rows: &[(usize, &Factors)],
    work: &mut Work<'_>,
) -> Result<Option<(usize, Vec<Number>)>, Unknown> {
    let mut room = 4096;
    let mut extra = 8192;
    work.charge(n + rows.len())?;
    let columns = columns(n, |_| None, rows, &vec![None; n], &mut room, work)?;
    for a in facts.equations.iter().take(8) {
        if work.expired() {
            return Err(Unknown::Deadline);
        }
        let Ok(offset) = a.bound.negate() else {
            continue;
        };
        let before = room + extra;
        let found = Polynomial::affine(&a.row, offset, &columns, &mut room)
            .filter(|p| p.terms.len() > 3)
            .and_then(|p| {
                let excluded = p.forbidden(facts);
                let mut roots = Root::small_rationals(&p.terms, &mut room).unwrap_or_default();
                if !excluded.is_empty() {
                    roots.retain(|v| !excluded.contains(v));
                    if roots.is_empty() {
                        roots.push(Root::crossing(&p.terms, &excluded, &mut extra, || {
                            work.expired()
                        })?);
                    }
                }
                (!roots.is_empty()).then_some((p.variable, roots))
            });
        work.charge(before - (room + extra) + facts.exclusions.len() * (DEGREE + 1))?;
        if found.is_some() {
            return Ok(found);
        }
    }
    Ok(None)
}

impl Relaxation<true> {
    // At most one extra pass, only after the first real point failed.
    // The polynomial is an expanded mandatory equation, without fixing
    // products to their relaxed values or assuming nonzero denominators.
    pub(super) fn root_bounds(
        &mut self,
        facts: &super::witness::Facts,
        bounds: &[Range],
        rows: &[(usize, &Factors)],
        work: &mut Work<'_>,
        cap: usize,
    ) -> Result<bool, Unknown> {
        let n = bounds.len();
        if n > 128
            || facts.equations.is_empty()
            || !(2..=64).contains(&rows.len())
            || work.limit.saturating_sub(work.propagations) < 131_072
        {
            return Ok(false);
        }
        let mut room = 24_576;
        work.charge(n + rows.len())?;
        let columns = columns(n, |_| None, rows, &vec![None; n], &mut room, work)?;
        let mut fixed = Vec::new();
        for a in facts.equations.iter().take(8) {
            if work.expired() {
                return Err(Unknown::Deadline);
            }
            let Ok(offset) = a.bound.negate() else {
                continue;
            };
            let before = room;
            let p = Polynomial::affine(&a.row, offset, &columns, &mut room);
            if let Some(p) = p.filter(|p| p.terms.len() > 3) {
                let excluded = p.forbidden(facts);
                work.charge(facts.exclusions.len() * (DEGREE + 1))?;
                match Root::remaining_roots(&p.terms, &excluded, &mut room) {
                    Some(0) => {
                        work.charge(before - room)?;
                        return Ok(true);
                    }
                    Some(1) => {
                        // An exact zero outside the excluded set is
                        // the only remaining possibility. Missing one
                        // never proves that the equation is infeasible.
                        let sample = Root::small_rationals(&p.terms, &mut room)
                            .and_then(|v| v.into_iter().find(|x| !excluded.contains(x)))
                            .or_else(|| {
                                Root::crossing(&p.terms, &excluded, &mut room, || work.expired())
                            });
                        if let Some(v) = sample {
                            fixed.push((p.variable, v));
                        }
                    }
                    _ => {}
                }
            }
            work.charge(before - room)?;
        }
        if fixed.is_empty() {
            return Ok(false);
        }

        // Add equalities to the private relaxation, retaining all original
        // terms. A singleton may also fix a whole chain of products.
        work.charge(n + fixed.len() * 4)?;
        let mut known = bounds.to_vec();
        let mut add = |i, v| {
            if self.cx.len().saturating_add(5) <= cap
                && let Ok(eq) = self.equal(&column(i), &Form::constant(v))
            {
                self.roots.push(eq);
            }
            Range {
                lo: Some(v),
                hi: Some(v),
            }
        };
        for (i, v) in fixed {
            known[i] = add(i, v);
        }
        for &(i, (x, y)) in rows {
            work.charge(6 + 2 * (x.row.len() + y.row.len()))?;
            let value = |a| {
                let r = Range::affine(a, &known);
                r.lo.filter(|&v| r.hi == Some(v))
            };
            if let (Some(a), Some(b)) = (value(x), value(y))
                && let Ok(v) = a.times(b)
            {
                known[i] = add(i, v);
            }
        }
        Ok(false)
    }
}

pub(super) fn refutes(
    known: &super::witness::Facts,
    bounds: &[Range],
    rows: &[(usize, &Factors)],
    derived: &mut Vec<(u32, Number, Number)>,
    work: &mut Work<'_>,
) -> Result<bool, Unknown> {
    const CAP: usize = 8192;
    let facts = &known.bounds;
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
    let columns = columns(bounds.len(), fixed, rows, &equations, &mut room, work)?;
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
    if !known.exclusions.is_empty() && !known.equations.is_empty() {
        let expand = |a: &Atom, room: &mut usize| {
            Polynomial::affine(&a.row, a.bound.negate().ok()?, &columns, room)
        };
        let before = room;
        let nonzero: Vec<_> = known
            .exclusions
            .iter()
            .filter_map(|a| expand(a, &mut room))
            .collect();
        work.charge(before - room)?;
        for a in known.equations.iter().take(8) {
            let before = room;
            if let Some(p) = expand(a, &mut room)
                && let Some(s) = nonzero.iter().find_map(|g| p.forced_square(g, &mut room))
            {
                derived.push(s);
            }
            work.charge(before - room)?;
        }
        // Check the endpoints only after discovering all the forced
        // squares, preserving the original budget for those derivations.
        for &s in derived.iter() {
            let before = room;
            let excluded = super::signed_square::no_root(s, facts, &mut room);
            work.charge(before - room)?;
            if excluded == Some(true) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}
