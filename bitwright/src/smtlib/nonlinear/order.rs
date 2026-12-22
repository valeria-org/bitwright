//! Order consequences for products of nonnegative integers. If two
//! monomials share a factor, ordering their residuals in either direction
//! orders the original products in that direction, even for a zero factor.
use super::super::bounds::Bounds;
use super::{Definition, Form, HashMap, Number, Plan, Rc, Relaxation, Work};

fn column(i: u32) -> Form {
    Form {
        row: Rc::from([(i, Number::ONE)]),
        offset: Number::ZERO,
    }
}

fn factor(f: &Form, cols: &[Vec<u32>]) -> Option<Vec<u32>> {
    let terms = &cols[f.variable()?];
    (!terms.is_empty()).then(|| terms.clone())
}

/// The two inputs are sorted lists with repeats. Remove a common
/// occurrence only once, e.g. x*x*y and x*z leave x*y and z.
fn residual(mut a: &[u32], mut b: &[u32]) -> Option<(Vec<u32>, Vec<u32>)> {
    let mut shared = false;
    let (mut left, mut right) = (Vec::new(), Vec::new());
    while let ([x, xs @ ..], [y, ys @ ..]) = (a, b) {
        if x == y {
            shared = true;
            a = xs;
            b = ys;
        } else if x < y {
            left.push(*x);
            a = xs;
        } else {
            right.push(*y);
            b = ys;
        }
    }
    if !shared {
        return None;
    }
    left.extend_from_slice(a);
    right.extend_from_slice(b);
    Some((left, right))
}

impl Relaxation {
    /// Suppose two products y = b*t and x = b*a are present.
    /// If t = a mod m and 0 <= x < m then y mod m is exactly x.
    /// Keep all the conditions in the lemma. In particular nothing
    /// about division by zero is needed or assumed.
    pub(super) fn reduce_products(
        &mut self,
        plan: &Plan,
        divisions: &[super::super::Division],
        work: &mut Work<'_>,
    ) -> Option<()> {
        let mut products = HashMap::<&Form, Vec<(&Form, usize)>>::new();
        let mut pairs = HashMap::new();
        for (i, d) in plan {
            if let Definition::Product(pair) = d {
                work.charge(1 + pair.0.row.len() + pair.1.row.len()).ok()?;
                pairs.insert(*i, pair);
                products.entry(&pair.0).or_default().push((&pair.1, *i));
                if pair.0 != pair.1 {
                    products.entry(&pair.1).or_default().push((&pair.0, *i));
                }
            }
        }
        let mut room = 512;
        for outer in divisions {
            let Some(y) = outer.n.variable().and_then(|i| pairs.get(&i)) else {
                continue;
            };
            for inner in divisions {
                if room == 0 {
                    return Some(());
                }
                room -= 1;
                work.charge(
                    1 + inner.d.row.len() + inner.n.row.len() + y.0.row.len() + y.1.row.len(),
                )
                .ok()?;
                if outer.d != inner.d {
                    continue;
                }
                for (b, t) in [(&y.0, &y.1), (&y.1, &y.0)] {
                    let Some(others) = products.get(b) else {
                        continue;
                    };
                    for &(a, v) in others {
                        if room == 0 {
                            return Some(());
                        }
                        room -= 1;
                        if outer.n.variable() == Some(v) {
                            continue;
                        }
                        work.charge(
                            1 + a.row.len() + inner.n.row.len() + outer.d.row.len() + t.row.len(),
                        )
                        .ok()?;
                        let x = column(v as u32);
                        let eq = self.equal(t, &column(inner.r as u32)).ok()?;
                        let lo = self.le(&Form::default(), &x).ok()?;
                        let ge = self.le(&outer.d, &x).ok()?;
                        let hi = self.cx.not(ge).ok()?;
                        let range = self.cx.bin(super::BinOp::And, lo, hi).ok()?;
                        let factor = self.equal(a, &inner.n).ok()?;
                        let same = self.cx.bin(super::BinOp::And, eq, factor).ok()?;
                        let guard = self.cx.bin(super::BinOp::And, same, range).ok()?;
                        let result = self.equal(&column(outer.r as u32), &x).ok()?;
                        self.imply(guard, result).ok()?;
                    }
                }
            }
        }
        Some(())
    }

    /// Positive integers a,b satisfy b <= div(n,a) exactly when
    /// a*b <= n, which is symmetric. For n >= 0 the quotient is
    /// nonincreasing in its positive divisor as well.
    pub(super) fn reciprocal(
        &mut self,
        divisions: &[super::super::Division],
        work: &mut Work<'_>,
    ) -> Option<()> {
        let mut groups = HashMap::<&Form, Vec<&super::super::Division>>::new();
        let mut room = 128;
        for x in divisions {
            work.charge(1 + x.n.row.len()).ok()?;
            let group = groups.entry(&x.n).or_default();
            for y in group.iter().copied() {
                work.charge(1 + x.d.row.len() + y.d.row.len()).ok()?;
                let one = Form::constant(Number::ONE);
                let a = self.le(&one, &x.d).ok()?;
                let b = self.le(&one, &y.d).ok()?;
                let both = self.cx.bin(super::BinOp::And, a, b).ok()?;
                let left = self.le(&x.d, &column(y.q as u32)).ok()?;
                let right = self.le(&y.d, &column(x.q as u32)).ok()?;
                let iff = self.cx.cmp(crate::CmpOpExt::Eq, left, right).ok()?;
                self.imply(both, iff).ok()?;
                let pos = self.le(&Form::default(), &x.n).ok()?;
                let valid = self.cx.bin(super::BinOp::And, both, pos).ok()?;
                for (u, v) in [(x, y), (y, x)] {
                    let order = self.le(&u.d, &v.d).ok()?;
                    let guard = self.cx.bin(super::BinOp::And, valid, order).ok()?;
                    let reverse = self.le(&column(v.q as u32), &column(u.q as u32)).ok()?;
                    self.imply(guard, reverse).ok()?;
                }
                room -= 1;
                if room == 0 {
                    return Some(());
                }
            }
            group.push(x);
        }
        Some(())
    }

    /// Two products sharing a factor obey the same order as their
    /// other factors when the common factor is positive. Consecutive
    /// distinct multiples are separated by at least the common factor.
    pub(super) fn multiples(&mut self, plan: &Plan, work: &mut Work<'_>) -> Option<()> {
        let mut prior = HashMap::<Form, Vec<(Form, Form)>>::new();
        let mut room = 256;
        for (i, d) in plan {
            let Definition::Product(pair) = d else {
                continue;
            };
            let p = column(*i as u32);
            for (x, y) in [(&pair.0, &pair.1), (&pair.1, &pair.0)] {
                work.charge(x.row.len() + y.row.len() + 1).ok()?;
                let list = prior.entry(x.clone()).or_default();
                for (z, q) in list.iter() {
                    work.charge(1 + x.row.len() + y.row.len() + z.row.len())
                        .ok()?;
                    let same = self.equal(y, z).ok()?;
                    let equal = self.equal(&p, q).ok()?;
                    self.imply(same, equal).ok()?;
                    for sign in [Number::ONE, Number::MINUS_ONE] {
                        let h = x.scaled(sign).ok()?;
                        let pos = self.le(&Form::constant(Number::ONE), &h).ok()?;
                        for (a, b, u, v) in [(y, z, &p, q), (z, y, q, &p)] {
                            let ge = self.le(b, a).ok()?;
                            let lt = self.cx.not(ge).ok()?;
                            let guard = self.cx.bin(super::BinOp::And, pos, lt).ok()?;
                            let min = Form::sum(&[u.scaled(sign).ok()?, h.clone()], false).ok()?;
                            let cut = self.le(&min, &v.scaled(sign).ok()?).ok()?;
                            self.imply(guard, cut).ok()?;
                        }
                    }
                    room -= 1;
                    if room == 0 {
                        return Some(());
                    }
                }
                list.push((y.clone(), p.clone()));
                if x == y {
                    break;
                }
            }
        }
        Some(())
    }

    pub(super) fn order(
        &mut self,
        plan: &Plan,
        bounds: &[Bounds],
        work: &mut Work<'_>,
    ) -> Option<()> {
        let mut cols = vec![Vec::<u32>::new(); bounds.len()];
        let mut products = Vec::new();
        let mut names = HashMap::<Vec<u32>, u32>::new();
        for &(i, ref d) in plan {
            work.step().ok()?;
            if let Definition::Sum(f) = d
                && let Some(key) = factor(f, &cols)
            {
                cols[i] = key;
            } else if let Definition::Product(pair) = d
                && let Some(mut a) = factor(&pair.0, &cols)
                && let Some(b) = factor(&pair.1, &cols)
                && a.len() + b.len() <= 16
            {
                a.extend(b);
                a.sort_unstable();
                let key = i as u32;
                let nonnegative = self.le(&Form::default(), &column(key)).ok()?;
                self.roots.push(nonnegative);
                if let Some(&v) = names.get(&a) {
                    let eq = self.equal(&column(key), &column(v)).ok()?;
                    self.roots.push(eq);
                } else {
                    names.insert(a.clone(), key);
                    products.push(key);
                }
                cols[i] = a;
            } else if bounds[i].nonnegative() {
                cols[i] = vec![i as u32];
            }
        }
        let lookup = |k: &[u32]| match k {
            [] => Some(Form::constant(Number::ONE)),
            [v] => Some(column(*v)),
            _ => names.get(k).copied().map(column),
        };
        let mut room = 2048;
        for (index, &u) in products.iter().enumerate() {
            let a = &cols[u as usize];
            for &v in &products[..index] {
                let b = &cols[v as usize];
                work.charge(a.len() + b.len()).ok()?;
                let Some((x, y)) = residual(a, b) else {
                    continue;
                };
                if let (Some(left), Some(right)) = (lookup(&x), lookup(&y)) {
                    for (l, r, i, j) in [(&left, &right, u, v), (&right, &left, v, u)] {
                        let cond = self.le(l, r).ok()?;
                        let then = self.le(&column(i), &column(j)).ok()?;
                        self.imply(cond, then).ok()?;
                    }
                } else if x.is_empty() || y.is_empty() {
                    // A positive product dominates every subproduct.
                    let (small, large) = if x.is_empty() { (u, v) } else { (v, u) };
                    let pos = self.le(&Form::constant(Number::ONE), &column(large)).ok()?;
                    let order = self.le(&column(small), &column(large)).ok()?;
                    self.imply(pos, order).ok()?;
                } else {
                    continue;
                }
                room -= 1;
                if room == 0 {
                    return Some(());
                }
            }
        }
        Some(())
    }
}
