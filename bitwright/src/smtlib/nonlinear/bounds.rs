//! Propagate only unconditional inequalities. Missing endpoints stand
//! for infinity, including at the limits of the model representation.
use super::{Atom, Expr, Form, IdSet, Literal, Number, Problem, Products, Unknown, Work};

#[derive(Clone, Copy, Default)]
pub(super) struct Bounds {
    lo: Option<i128>,
    hi: Option<i128>,
}

#[derive(Clone, Copy)]
pub(super) struct Span {
    pub(super) lo: i128,
    pub(super) hi: i128,
}

impl Span {
    pub(super) fn point(c: i128) -> Self {
        Self { lo: c, hi: c }
    }
    pub(super) fn plus(self, b: Self) -> Option<Self> {
        Some(Self {
            lo: self.lo.checked_add(b.lo)?,
            hi: self.hi.checked_add(b.hi)?,
        })
    }
    pub(super) fn times(self, b: Self) -> Option<Self> {
        let a = [
            self.lo.checked_mul(b.lo)?,
            self.hi.checked_mul(b.lo)?,
            self.lo.checked_mul(b.hi)?,
            self.hi.checked_mul(b.hi)?,
        ];
        Some(Self {
            lo: *a.iter().min()?,
            hi: *a.iter().max()?,
        })
    }
}

impl Bounds {
    pub(super) fn nonnegative(self) -> bool {
        self.lo.is_some_and(|x| x >= 0)
    }
    pub(super) fn span(self) -> Option<Span> {
        Some(Span {
            lo: self.lo?,
            hi: self.hi?,
        })
    }

    /// Without both proved endpoints an interval can find a witness
    /// but exhaustion of this interval proves nothing about all integers.
    pub(super) fn trial(self, bits: u32) -> Span {
        if let Some(span) = self.span() {
            return span;
        }
        let size = (1i128 << bits) - 1;
        if let Some(lo) = self.lo {
            Span {
                lo,
                hi: lo.saturating_add(size),
            }
        } else if let Some(hi) = self.hi {
            Span {
                lo: hi.saturating_sub(size),
                hi,
            }
        } else {
            Span {
                lo: -(size / 2),
                hi: size - size / 2,
            }
        }
    }
    fn tighten(&mut self, lower: bool, value: i128) -> bool {
        if lower && self.lo.is_none_or(|v| v < value) {
            self.lo = Some(value);
            true
        } else if !lower && self.hi.is_none_or(|v| v > value) {
            self.hi = Some(value);
            true
        } else {
            false
        }
    }
    fn empty(&self) -> bool {
        matches!((self.lo,self.hi),(Some(x),Some(y)) if x>y)
    }
}

fn divide(n: i128, d: i128, ceil: bool) -> Option<i128> {
    let q = n.checked_div(d)?;
    if n % d == 0 {
        return Some(q);
    }
    if (n < 0) == (d < 0) {
        q.checked_add(i128::from(ceil))
    } else {
        q.checked_sub(i128::from(!ceil))
    }
}

/// For a lower bound, even the maximum contribution from other
/// variables must leave enough for this variable to reach the bound.
/// An upper bound uses the minimum contribution instead.
fn implied(
    row: &[(u32, Number)],
    i: u32,
    c: i128,
    bound: i128,
    lower: bool,
    vars: &[Bounds],
) -> Option<(bool, i128)> {
    let mut rem = bound;
    for &(j, d) in row {
        if i == j {
            continue;
        }
        let b = vars[j as usize];
        let end = if lower == (d.num > 0) { b.hi } else { b.lo }?;
        rem = rem.checked_sub(end.checked_mul(d.num)?)?;
    }
    let ceil = lower == (c > 0);
    Some((ceil, divide(rem, c, ceil)?))
}

fn tighten(row: &[(u32, Number)], bound: i128, lower: bool, vars: &mut [Bounds]) -> bool {
    let mut changed = false;
    for &(i, c) in row {
        if let Some((lo, v)) = implied(row, i, c.num, bound, lower, vars) {
            changed |= vars[i as usize].tighten(lo, v);
        }
    }
    changed
}

/// If a disjunction is forced, any universal bound has to hold on
/// every branch. For a conditional we can ignore the condition and
/// take the union of the two branches. An unconstrained arm therefore
/// contributes no information.
struct Alternatives(Vec<Vec<Atom>>);

impl Alternatives {
    fn gather(
        p: &Problem<'_>,
        root: Literal,
        work: &mut Work<'_>,
    ) -> Result<Option<Self>, Unknown> {
        let mut branches = Vec::new();
        let mut pending = vec![root];
        let mut budget = 128;
        while let Some(l) = pending.pop() {
            if budget == 0 {
                return Ok(None);
            }
            work.step()?;
            budget -= 1;
            let l = p.signed(l);
            let n = p.cx.node(l.0);
            if n.op == crate::expr::OpCode::Select {
                pending.extend([Literal(n.b, l.1), Literal(n.c, l.1)]);
            } else if let Some(kids) = p.split(l, false) {
                pending.extend(kids);
            } else {
                let mut terms = vec![l];
                let mut bounds = Vec::new();
                while let Some(x) = terms.pop() {
                    if budget == 0 {
                        return Ok(None);
                    }
                    work.step()?;
                    budget -= 1;
                    if let Some(kids) = p.split(x, true) {
                        terms.extend(kids);
                    } else if let Some(a) = p.bound(x)
                        && a.row.len() <= 16
                    {
                        bounds.push(a);
                    }
                }
                if bounds.is_empty() {
                    return Ok(None);
                }
                branches.push(bounds);
            }
        }
        Ok((branches.len() > 1).then_some(Self(branches)))
    }

    fn propagate(&self, vars: &mut [Bounds], work: &mut Work<'_>) -> Result<bool, Unknown> {
        let mut common = super::HashMap::<u32, Bounds>::new();
        let mut here = super::HashMap::<u32, Bounds>::new();
        for (index, arm) in self.0.iter().enumerate() {
            here.clear();
            for a in arm {
                work.charge(a.row.len() * a.row.len() + 1)?;
                for &(i, c) in a.row.iter() {
                    if let Some((lo, v)) = implied(&a.row, i, c.num, a.bound.num, a.lower, vars) {
                        here.entry(i).or_default().tighten(lo, v);
                    }
                }
            }
            if index == 0 {
                std::mem::swap(&mut common, &mut here);
            } else {
                common.retain(|i, b| {
                    let Some(x) = here.get(i) else {
                        return false;
                    };
                    b.lo = b.lo.zip(x.lo).map(|(a, b)| a.min(b));
                    b.hi = b.hi.zip(x.hi).map(|(a, b)| a.max(b));
                    b.lo.is_some() || b.hi.is_some()
                });
            }
            if common.is_empty() {
                return Ok(false);
            }
        }
        let mut changed = false;
        for (i, b) in common {
            let target = &mut vars[i as usize];
            if let Some(lo) = b.lo {
                changed |= target.tighten(true, lo);
            }
            if let Some(hi) = b.hi {
                changed |= target.tighten(false, hi);
            }
        }
        Ok(changed)
    }
}

impl Bounds {
    pub(super) fn form(f: &Form, vars: &[Self]) -> Self {
        let end = |lower: bool| {
            f.row.iter().try_fold(f.offset.num, |s, &(v, c)| {
                let b = vars[v as usize];
                let x = if (c.num > 0) == lower { b.lo } else { b.hi }?;
                s.checked_add(x.checked_mul(c.num)?)
            })
        };
        Self {
            lo: end(true),
            hi: end(false),
        }
    }

    fn excludes_zero(self) -> bool {
        self.lo.is_some_and(|x| x > 0) || self.hi.is_some_and(|x| x < 0)
    }

    fn negated(self) -> Self {
        Self {
            lo: self.hi.and_then(i128::checked_neg),
            hi: self.lo.and_then(i128::checked_neg),
        }
    }

    fn apply(self, f: &Form, vars: &mut [Self], work: &mut Work<'_>) -> Result<bool, Unknown> {
        let mut changed = false;
        if f.row.len() <= 32 {
            for (lower, end) in [(true, self.lo), (false, self.hi)] {
                if let Some(t) = end.and_then(|n| n.checked_sub(f.offset.num)) {
                    work.charge(f.row.len() * f.row.len())?;
                    changed |= tighten(&f.row, t, lower, vars);
                }
            }
        }
        Ok(changed)
    }

    /// Enforce p = a*b in one direction. For a >= 1, an upper
    /// bound on p bounds b above. Use the smallest possible a for
    /// a nonnegative upper bound, the largest for a negative one.
    /// If there is no largest a, b must still be at most -1.
    fn contract(self, product: Self, other: Self) -> Self {
        let (factor, p) = if self.hi.is_some_and(|v| v <= 0) {
            (self.negated(), product.negated())
        } else {
            (self, product)
        };
        let mut result = Self::default();
        if p.excludes_zero() {
            if other.nonnegative() {
                result.lo = Some(1);
            }
            if other.hi.is_some_and(|v| v <= 0) {
                result.hi = Some(-1);
            }
        }
        let Some(min) = factor.lo else { return result };
        if min < 0 || (min == 0 && !p.excludes_zero()) {
            return result;
        }
        let min = min.max(1);
        if let Some(lo) = p.lo {
            let bound = if lo <= 0 {
                divide(lo, min, true)
            } else {
                factor
                    .hi
                    .filter(|&x| x > 0)
                    .map_or(Some(1), |x| divide(lo, x, true))
            };
            if let Some(v) = bound {
                result.tighten(true, v);
            }
        }
        if let Some(hi) = p.hi {
            let bound = if hi >= 0 {
                divide(hi, min, false)
            } else {
                factor
                    .hi
                    .filter(|&x| x > 0)
                    .map_or(Some(-1), |x| divide(hi, x, false))
            };
            if let Some(v) = bound {
                result.tighten(false, v);
            }
        }
        result
    }

    fn product(&mut self, a: Self, b: Self) -> bool {
        let mut changed = false;
        if let Some(s) = a.span().and_then(|x| x.times(b.span()?)) {
            changed |= self.tighten(true, s.lo);
            changed |= self.tighten(false, s.hi);
        } else {
            for (x, y, positive) in [
                (a.lo.filter(|&x| x >= 0), b.lo.filter(|&x| x >= 0), true),
                (a.hi.filter(|&x| x <= 0), b.hi.filter(|&x| x <= 0), true),
                (a.lo.filter(|&x| x >= 0), b.hi.filter(|&x| x <= 0), false),
                (b.lo.filter(|&x| x >= 0), a.hi.filter(|&x| x <= 0), false),
            ] {
                if let Some(n) = x.zip(y).and_then(|(x, y)| x.checked_mul(y)) {
                    changed |= self.tighten(positive, n);
                }
            }
        }
        changed
    }
}

impl Products {
    pub(super) fn infer(
        &self,
        p: &Problem<'_>,
        roots: &[Expr],
        live: &[bool],
        work: &mut Work<'_>,
    ) -> Result<Option<Vec<Bounds>>, Unknown> {
        let mut vars = vec![Bounds::default(); live.len()];
        let mut facts = Vec::new();
        let mut choices = Vec::new();
        let mut seen = IdSet::default();
        let mut todo: Vec<_> = roots.iter().map(|e| Literal(e.index(), true)).collect();
        while let Some(l) = todo.pop() {
            work.step()?;
            if !seen.insert(u64::from(l.0) * 2 + u64::from(l.1)) {
                continue;
            }
            if let Some(kids) = p.split(l, true) {
                todo.extend(kids);
            } else if let Some(a) = p.bound(l)
                && a.row.len() <= 32
            {
                facts.push(a);
            } else if let Some(arms) = Alternatives::gather(p, l, work)? {
                choices.push(arms);
            }
        }
        for _ in 0..16 {
            let mut changed = false;
            for Atom {
                row, bound, lower, ..
            } in &facts
            {
                work.charge(1 + row.len() * row.len())?;
                changed |= tighten(row, bound.num, *lower, &mut vars);
            }
            for &(v, ref pair) in &self.rows {
                let i = v as usize;
                if !live[i] {
                    continue;
                }
                let (a, b) = pair.as_ref();
                work.charge(1 + a.row.len() + b.row.len())?;
                let x = Bounds::form(a, &vars);
                let y = Bounds::form(b, &vars);
                changed |= vars[i].product(x, y);
                let p = vars[i];
                if a == b {
                    changed |= vars[i].tighten(true, 0);
                    if let Some(hi) = p.hi {
                        if hi < 0 {
                            return Ok(None);
                        }
                        let r = hi.isqrt();
                        changed |= Bounds {
                            lo: Some(-r),
                            hi: Some(r),
                        }
                        .apply(a, &mut vars, work)?;
                    }
                } else {
                    changed |= x.contract(p, y).apply(b, &mut vars, work)?;
                    changed |= y.contract(p, x).apply(a, &mut vars, work)?;
                }
            }
            for choice in &choices {
                changed |= choice.propagate(&mut vars, work)?;
            }
            if vars.iter().any(Bounds::empty) {
                return Ok(None);
            }
            if !changed {
                break;
            }
        }
        Ok(Some(vars))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn intervals(v: i128) -> [Bounds; 6] {
        let lo = Some(v);
        let hi = Some(v);
        [
            Bounds::default(),
            Bounds { lo, hi },
            Bounds { lo, hi: None },
            Bounds { lo: None, hi },
            Bounds {
                lo: Some(v.min(0)),
                hi: Some(v.max(0)),
            },
            Bounds {
                lo: v.checked_sub(1),
                hi: v.checked_add(1),
            },
        ]
    }

    fn includes(b: Bounds, v: i128) -> bool {
        b.lo.is_none_or(|x| x <= v) && b.hi.is_none_or(|x| x >= v)
    }

    #[test]
    fn product_and_factor_bounds_preserve_every_witness() {
        let samples = [
            i128::MIN,
            i128::MIN + 1,
            -9,
            -5,
            -3,
            -2,
            -1,
            0,
            1,
            2,
            3,
            5,
            9,
            i128::MAX - 1,
            i128::MAX,
        ];
        for x in samples {
            for y in samples {
                let Some(z) = x.checked_mul(y) else { continue };
                for a in intervals(x) {
                    for b in intervals(y) {
                        let mut product = Bounds::default();
                        product.product(a, b);
                        assert!(includes(product, z), "lost {x} * {y} = {z}");
                        for p in intervals(z) {
                            assert!(
                                includes(a.contract(p, b), y),
                                "lost {y} with {x} * {y} = {z}"
                            );
                        }
                    }
                }
            }
        }
    }
}
