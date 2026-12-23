//! Necessary cardinality bounds on Boolean controls of affine tables.
//! A disjoint family of lower bounds gives a lower bound on the number
//! of true controls. The same argument for false controls can certify
//! inconsistency before constructing a simplex tableau.

use super::{Atom, Number, Work};

#[derive(Clone, Copy, Default)]
pub(super) struct Range {
    lo: Option<Number>,
    hi: Option<Number>,
}

impl Range {
    fn include(&mut self, lower: bool, x: Number) {
        if lower {
            self.lo = Some(self.lo.map_or(x, |lo| lo.max(x)));
        } else {
            self.hi = Some(self.hi.map_or(x, |hi| hi.min(x)));
        }
    }

    pub(super) fn max_at(self, c: Number) -> Option<Number> {
        if c.num > 0 { self.hi } else { self.lo }
    }
}

// Use closed endpoints for a relaxation, even on strict rows.
pub(super) fn ranges(n: usize, rows: &[Atom], work: &mut Work<'_>) -> Option<Vec<Range>> {
    work.charge(n + rows.len()).ok()?;
    let mut bounds = vec![Range::default(); n];
    for a in rows {
        if let &[(v, c)] = &*a.row
            && (v as usize) < n
        {
            bounds[v as usize].include(a.lower == (c.num > 0), a.bound.divide(c).ok()?);
        }
    }
    // On a two-variable row, substitute the best endpoint of one
    // column to obtain a necessary bound on the other. Any finite
    // number of sweeps is safe. Open endpoints remain relaxed.
    for _ in 0..2 {
        work.charge(rows.len()).ok()?;
        for a in rows {
            if let &[(x, c), (y, d)] = &*a.row
                && (x as usize) < n
                && (y as usize) < n
            {
                for (u, p, v, q) in [(x, c, y, d), (y, d, x, c)] {
                    let r = bounds[v as usize];
                    let Some(b) = (if a.lower == (q.num > 0) { r.hi } else { r.lo }) else {
                        continue;
                    };
                    let rhs = a.bound.add_product(b, q.negate().ok()?).ok()?;
                    bounds[u as usize].include(a.lower == (p.num > 0), rhs.divide(p).ok()?);
                }
            }
        }
    }
    Some(bounds)
}

struct Demand {
    count: usize,
    cols: Vec<usize>,
}

// Normalize to sum(c*b) >= rhs. Assign every Boolean its preferred
// value and every real its best possible endpoint. To move k controls
// away from their preferred value costs at least the sum of the k
// smallest magnitudes. Use that necessary condition for each polarity.
fn collect(a: &Atom, bounds: &[Range], needs: &mut [Vec<Demand>; 2]) -> Option<bool> {
    let mut groups = [Vec::new(), Vec::new()];
    let mut margin = if a.lower {
        a.bound.negate().ok()?
    } else {
        a.bound
    };
    let mut prev = None;
    for &(id, k) in &*a.row {
        if prev.is_some_and(|p| p >= id) {
            return None;
        }
        prev = Some(id);
        let c = if a.lower { k } else { k.negate().ok()? };
        let j = id as usize;
        if j < bounds.len() {
            margin = margin.add_product(c, bounds[j].max_at(c)?).ok()?;
        } else if c.num > 0 {
            margin = margin.plus(c).ok()?;
            groups[1].push((c, j - bounds.len()));
        } else if c.num < 0 {
            groups[0].push((c.negate().ok()?, j - bounds.len()));
        }
    }
    let impossible = |loss: Number| loss > margin || (a.strict && loss == margin);
    if impossible(Number::ZERO) {
        return Some(true);
    }
    for (mut cols, group) in groups.into_iter().zip(needs) {
        cols.sort_unstable();
        let mut sum = Number::ZERO;
        for (i, &(weight, _)) in cols.iter().enumerate() {
            sum = sum.plus(weight).ok()?;
            if impossible(sum) {
                group.push(Demand {
                    count: cols.len() - i,
                    cols: cols.iter().map(|&(_, j)| j).collect(),
                });
                break;
            }
        }
    }
    Some(false)
}

pub(super) fn refute(n: usize, width: usize, rows: &[Atom], work: &mut Work<'_>) -> Option<bool> {
    let bounds = ranges(n, rows, work)?;
    let mut needs = [Vec::new(), Vec::new()];
    let mut cost = 0usize;
    for a in rows {
        let k = a.row.len();
        if !(1..=2048).contains(&k) {
            continue;
        }
        work.charge(k * (k.ilog2() as usize + 2)).ok()?;
        cost += k;
        if collect(a, &bounds, &mut needs) == Some(true) {
            return Some(true);
        }
    }
    work.charge(width + cost).ok()?;
    let mut total = 0usize;
    let mut seen = vec![false; width];
    for group in &mut needs {
        if group.is_empty() {
            continue;
        }
        work.charge(group.len() * (1 + group.len().ilog2() as usize))
            .ok()?;
        // Prefer stronger demands. A collection of singletons could
        // otherwise hide a greater bound on a different partition.
        group.sort_unstable_by_key(|d| (std::cmp::Reverse(d.count), d.cols.len()));
        seen.fill(false);
        for d in group {
            if d.cols.iter().any(|&v| seen[v]) {
                continue;
            }
            for &v in &d.cols {
                seen[v] = true;
            }
            total += d.count;
            if total > width {
                return Some(true);
            }
        }
    }
    Some(false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::rc::Rc;
    fn row(coeff: &[(u32, i128)], lower: bool, bound: i128) -> Atom {
        Atom {
            row: coeff
                .iter()
                .map(|&(i, c)| (i, Number::integer(c)))
                .collect(),
            lower,
            bound: Number::integer(bound),
            strict: false,
        }
    }

    #[test]
    fn disjoint_demands_compete_for_the_same_controls() {
        // Exactly two bits can be true. One pair needs both bits and
        // another needs at least one, given the shared lower bound.
        let mut rows = vec![
            row(&[(1, 1)], true, 2),
            row(&[(1, 1), (2, -1)], false, 0),
            row(&[(2, 1), (3, -1), (4, -1)], false, 0),
            row(&[(2, 1), (5, -1), (6, -2)], false, 0),
            row(&[(3, 1), (5, 1)], false, 1),
            row(&[(4, 1), (6, 1)], false, 1),
        ];
        let run = |a: &[Atom]| refute(3, 4, a, &mut Work::new(100_000, None));
        assert_eq!(run(&rows), Some(true));
        rows[0].bound = Number::ONE;
        assert_eq!(run(&rows), Some(false));
        rows[2].strict = true;
        assert_eq!(run(&rows), Some(true));
        rows[0].bound = Number::ZERO;
        assert_eq!(run(&rows), Some(false));
        assert_eq!(refute(3, 4, &rows, &mut Work::new(1, None)), None);
    }

    #[test]
    fn fractional_signed_rows_agree_with_every_feasible_assignment() {
        let mut rng = 43_u64;
        let mut next = |m: u64| {
            rng = rng.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            i128::from((rng >> 32) % m)
        };
        let mut counts = [0; 2];
        for _ in 0..512 {
            let mut rows = Vec::new();
            for _ in 0..5 {
                let mut terms = Vec::new();
                for i in 1..=6 {
                    let c = Number::integer(next(9) - 4)
                        .divide(Number::integer(1 + next(3)))
                        .unwrap();
                    if c != Number::ZERO {
                        terms.push((i, c));
                    }
                }
                rows.push(Atom {
                    row: Rc::from(terms),
                    strict: next(2) != 0,
                    lower: next(2) != 0,
                    bound: Number::integer(next(7) - 3),
                });
            }
            let conflict = refute(1, 6, &rows, &mut Work::new(100_000, None)).unwrap();
            let feasible = (0..64).any(|mask| {
                let values: Vec<_> = (0..7)
                    .map(|i| Number::integer(((mask * 2) >> i) & 1))
                    .collect();
                rows.iter().all(|r| r.holds(&values).unwrap())
            });
            assert!(!conflict || !feasible);
            counts[0] += usize::from(conflict);
            counts[1] += usize::from(feasible);
        }
        assert!(counts.into_iter().all(|v| v > 20));
    }
}
