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
