//! Try to complete a bounded integer point before switching to simplex.
//! Speculative assignments live here only. Conflicts can reject a trial
//! value but are never used as reasons in the Boolean search.

use super::{Domains, Number, Unknown, Work};
use std::collections::VecDeque;

struct Trial<'a> {
    root: &'a Domains,
    // Both x and -x have a lower bound, as in the implication solver.
    bounds: Vec<i128>,
    changes: Vec<(usize, i128)>,
    pending: VecDeque<usize>,
    queued: Vec<bool>,
}

impl Trial<'_> {
    fn tighten(&mut self, s: usize, x: i128, work: &mut Work<'_>) -> Option<()> {
        if self.bounds[s] < x {
            work.charge(1 + self.root.watches[s].len()).ok()?;
            self.changes.push((s, self.bounds[s]));
            self.bounds[s] = x;
            for &i in &self.root.watches[s] {
                if self.root.assigned[i] && !std::mem::replace(&mut self.queued[i], true) {
                    self.pending.push_back(i);
                }
            }
        }
        Some(())
    }

    /// Fix one column to its current endpoint and propagate the change
    /// through the inequalities chosen by SAT. All endpoints are finite.
    fn set(&mut self, s: usize, work: &mut Work<'_>) -> Option<bool> {
        self.tighten(s ^ 1, self.bounds[s].checked_neg()?, work)?;
        while let Some(i) = self.pending.pop_front() {
            self.queued[i] = false;
            let row = self.root.rows[i].as_ref()?;
            work.charge(row.terms.len() + 1).ok()?;
            let mut residual = row.rhs;
            for &(v, c) in &row.terms {
                residual = residual.checked_sub(self.bounds[v].checked_mul(c)?)?;
            }
            if residual < 0 {
                return Some(false);
            }
            for &(v, c) in &row.terms {
                let hi = self.bounds[v].checked_add(residual / c)?;
                self.tighten(v ^ 1, hi.checked_neg()?, work)?;
            }
        }
        Some(true)
    }

    fn restore(&mut self, mark: usize) {
        while self.changes.len() > mark {
            let (s, x) = self.changes.pop().unwrap();
            self.bounds[s] = x;
        }
        for i in self.pending.drain(..) {
            self.queued[i] = false;
        }
    }

    fn fill(&mut self, order: &[usize], work: &mut Work<'_>) -> Option<bool> {
        for &s in order {
            work.step().ok()?;
            if self.bounds[s] == self.bounds[s ^ 1].checked_neg()? {
                continue;
            }
            let mark = self.changes.len();
            if !self.set(s, work)? {
                self.restore(mark);
                if !self.set(s ^ 1, work)? {
                    return Some(false);
                }
            }
        }
        Some(true)
    }
}

impl Domains {
    fn endpoints(&self, work: &mut Work<'_>) -> Option<Vec<Number>> {
        work.charge(self.lower.len() + self.rows.len()).ok()?;
        let mut bounds = vec![0; self.lower.len()];
        let mut order = Vec::new();
        for v in (2..bounds.len()).step_by(2) {
            if self.watches[v].is_empty() && self.watches[v + 1].is_empty() {
                continue;
            }
            bounds[v] = self.bound(v)?;
            bounds[v + 1] = self.bound(v + 1)?;
            if bounds[v] != bounds[v + 1].checked_neg()? {
                order.push(v);
            }
        }
        let mut p = Trial {
            root: self,
            bounds,
            changes: vec![],
            pending: VecDeque::new(),
            queued: vec![false; self.rows.len()],
        };
        // Changing the order changes which endpoints propagation fixes.
        // Try declaration order, then narrow domains first, and the
        // reverse of each. Never carry trial choices into another pass.
        for pass in 0..4 {
            match pass {
                1 | 3 => order.reverse(),
                2 => {
                    work.charge(order.len() * order.len().max(1).ilog2() as usize)
                        .ok()?;
                    order.sort_unstable_by_key(|&s| (p.bounds[s].abs_diff(-p.bounds[s ^ 1]), s));
                }
                _ => {}
            }
            if p.fill(&order, work)? {
                return Some(
                    p.bounds
                        .iter()
                        .step_by(2)
                        .copied()
                        .map(Number::integer)
                        .collect(),
                );
            }
            p.restore(0);
        }
        None
    }

    pub(super) fn complete(&self, work: &mut Work<'_>) -> Result<Option<Vec<Number>>, Unknown> {
        let left = work.limit.saturating_sub(work.propagations);
        let mut probe = Work::new((left / 8).min(1_000_000), work.deadline);
        let point = self.endpoints(&mut probe);
        work.charge(probe.propagations as usize)?;
        Ok(point)
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Atom, Lit, Progress};
    use super::*;
    use crate::{Context, Width};

    fn row(terms: &[(u32, i128)], lower: bool, k: i128) -> Atom {
        Atom {
            row: terms
                .iter()
                .map(|&(i, c)| (i, Number::integer(c)))
                .collect::<Vec<_>>()
                .into(),
            bound: Number::integer(k),
            lower,
            strict: false,
        }
    }

    fn problem(ranges: &[(i128, i128)], other: &[Atom]) -> (Domains, Vec<Lit>) {
        let e = Context::new().one(Width::W1).unwrap();
        let mut rows = Vec::new();
        for (i, &(l, h)) in ranges.iter().enumerate() {
            let v = i as u32 + 1;
            rows.push(row(&[(v, 1)], true, l));
            rows.push(row(&[(v, 1)], false, h));
        }
        rows.extend_from_slice(other);
        let active: Vec<_> = rows.iter().map(|a| (a, e)).collect();
        let mut atoms = Vec::new();
        let mut trail = Vec::new();
        for i in 0..rows.len() {
            atoms.extend([Some((i, false)), Some((i, true))]);
            trail.push(Lit((2 * i) as u32));
        }
        atoms.resize(64, None);
        let d = Domains::compile(&atoms, &active, 8, &mut Work::new(u64::MAX, None))
            .unwrap()
            .unwrap();
        (d, trail)
    }

    #[test]
    fn rejected_endpoints_roll_back_and_wide_terms_propagate() {
        let a = 1i128 << 96;
        let (mut d, trail) = problem(
            &[(0, 1), (0, 1), (0, 1), (0, 1), (0, a)],
            &[
                row(&[(1, 1), (2, 1)], true, 1),
                row(&[(1, 1), (3, 1)], true, 1),
                row(&[(2, 1), (3, 1)], false, 1),
                row(&[(4, a), (5, 1)], true, a),
                row(&[(4, a), (5, 1)], false, a),
            ],
        );
        let mut work = Work::new(u64::MAX, None);
        assert!(matches!(
            d.check(&trail, 0, &mut work),
            Ok(Progress::Stable)
        ));
        let old = d.lower.clone();
        let point = d.point(&mut work).unwrap().unwrap();
        assert_eq!(point[1], Number::ONE);
        assert_eq!(point[4].num * a + point[5].num, a);
        assert_eq!(d.lower, old);
        assert_eq!(d.bound(2), Some(0));
        assert_eq!(d.bound(3), Some(-1));
        assert!(d.complete(&mut Work::new(0, None)).unwrap().is_none());
    }

    #[test]
    fn interior_solution_survives_all_failed_endpoint_trials() {
        let mut equations = Vec::new();
        for (i, j) in [(1, 2), (2, 3), (1, 3)] {
            for lower in [false, true] {
                equations.push(row(&[(i, 1), (j, 1)], lower, 2));
            }
        }
        let (mut d, trail) = problem(&[(0, 2); 3], &equations);
        let mut work = Work::new(u64::MAX, None);
        assert!(matches!(
            d.check(&trail, 0, &mut work),
            Ok(Progress::Stable)
        ));
        assert!(d.point(&mut work).unwrap().is_none());
        assert!(d.satisfies(&[Number::ONE; 8], &mut work).unwrap());
    }

    #[test]
    fn a_wide_product_out_of_range_requires_fallback() {
        let a = 1i128 << 77;
        let (mut d, trail) = problem(&[(a, a), (0, 1)], &[row(&[(1, a), (2, 1)], true, 1)]);
        assert!(matches!(
            d.check(&trail, 0, &mut Work::new(u64::MAX, None)),
            Ok(Progress::Fallback)
        ));
    }
}
