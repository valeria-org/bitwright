//! Solve unconditional integer equations by integer column operations.
//! The rows of the basis express the original variables as affine forms
//! of the remaining parameters. Column zero is the constant term.
//! Eliminated parameters have zero columns throughout.
use super::{Number, Outcome, Plane, Unknown, Work};
use std::collections::HashMap;

/// Replace parameter p by p - k*q in every expression. This is a
/// bijection of integer assignments when q is another parameter.
fn subtract(basis: &mut [Vec<i128>], p: usize, q: usize, k: i128) -> Option<()> {
    for row in basis {
        row[q] = row[q].checked_sub(k.checked_mul(row[p])?)?;
    }
    Some(())
}

fn solve(planes: &[Plane<'_>], n: usize, work: &mut Work<'_>) -> Result<Option<Outcome>, Unknown> {
    let mut groups = Vec::new();
    let mut ids = HashMap::new();
    for p in planes {
        work.charge(p.atom.row.len() + 1)?;
        let at = *ids.entry(&p.atom.row).or_insert_with(|| {
            let i = groups.len();
            groups.push((&p.atom.row, [i128::MAX, i128::MIN]));
            i
        });
        let b = &mut groups[at].1;
        if p.lower {
            b[1] = b[1].max(p.rhs);
        } else {
            b[0] = b[0].min(p.rhs);
        }
        if b[0] < b[1] {
            return Ok(Some(Outcome::Infeasible));
        }
    }
    groups.retain(|(_, b)| b[0] == b[1] && b[0] != i128::MAX && b[0] != i128::MIN);
    if groups.is_empty() {
        return Ok(None);
    }
    groups.sort_by_key(|(row, _)| row.len());
    work.charge(n * n)?;
    let mut basis = vec![vec![0i128; n]; n];
    for (i, row) in basis.iter_mut().enumerate().skip(1) {
        row[i] = 1;
    }
    // An unusually large intermediate should leave room for the normal
    // search. Arithmetic overflow also just discards this attempt.
    let stop = work.propagations + 2_000_000.min((work.limit - work.propagations) / 4);
    let mut eq = vec![0i128; n];
    for (terms, [b, _]) in groups {
        if work.propagations >= stop {
            return Ok(None);
        }
        work.charge(n * (1 + terms.len()))?;
        eq.fill(0);
        let Some(rhs) = b.checked_neg() else {
            return Ok(None);
        };
        eq[0] = rhs;
        for &(v, c) in terms.iter() {
            debug_assert_eq!(c.den, 1);
            for (dst, &x) in eq.iter_mut().zip(&basis[v as usize]) {
                let Some(t) = x.checked_mul(c.num).and_then(|v| dst.checked_add(v)) else {
                    return Ok(None);
                };
                *dst = t;
            }
        }
        // Euclidean elimination: reduce each non-pivot coefficient
        // modulo the smallest nonzero one. If a remainder survives,
        // the next pivot has strictly smaller magnitude.
        loop {
            work.charge(n)?;
            let Some(p) = (1..n)
                .filter(|&j| eq[j] != 0)
                .min_by_key(|&j| eq[j].unsigned_abs())
            else {
                if eq[0] != 0 {
                    return Ok(Some(Outcome::Infeasible));
                }
                break;
            };
            let mut last = true;
            // Reduce the constant column as well. This translates p
            // by an integer before combining it with the other columns,
            // keeping later substitutions small on long equation chains.
            let pivot = eq[p];
            for (j, coefficient) in eq.iter_mut().enumerate() {
                if p == j || *coefficient == 0 {
                    continue;
                }
                let Some(k) = coefficient.checked_div(pivot) else {
                    return Ok(None);
                };
                if k != 0 {
                    work.charge(n)?;
                    if subtract(&mut basis, p, j, k).is_none() {
                        return Ok(None);
                    }
                    *coefficient %= pivot;
                }
                last &= j == 0 || *coefficient == 0;
            }
            if !last {
                continue;
            }
            if eq[0] != 0 {
                return Ok(Some(Outcome::Infeasible));
            }
            for row in &mut basis {
                row[p] = 0;
            }
            break;
        }
    }

    // Set any remaining parameters to zero and check every original
    // bound. Failure of this particular witness proves nothing.
    let point: Vec<_> = basis.iter().map(|row| Number::integer(row[0])).collect();
    for p in planes {
        work.charge(p.atom.row.len())?;
        if !matches!(p.atom.holds(&point),Ok(holds) if holds!=p.neg) {
            return Ok(None);
        }
    }
    Ok(Some(Outcome::Point(point)))
}

pub(super) fn attempt(
    planes: &[Plane<'_>],
    n: usize,
    work: &mut Work<'_>,
) -> Result<Outcome, Unknown> {
    Ok(solve(planes, n, work)?.unwrap_or(Outcome::Open))
}

#[cfg(test)]
mod tests {
    use super::super::Atom;
    use super::*;
    use crate::testutil::Rng;

    fn determinant([a, b, c]: [[i128; 3]; 3]) -> i128 {
        a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0])
    }

    #[test]
    fn integer_equation_elimination_matches_cramers_rule_and_preserves_known_points() {
        let mut r = Rng(139581);
        let mut work = Work {
            conflicts: 0,
            propagations: 0,
            limit: u64::MAX,
            deadline: None,
        };
        for iteration in 0..5000 {
            let mut draw = || r.below(25) as i128 - 12;
            let mut matrix: [[i128; 3]; 3] =
                std::array::from_fn(|_| std::array::from_fn(|_| draw()));
            let mut rhs = [draw(), draw(), draw()];
            let known = iteration % 3 != 0;
            if known {
                if iteration % 2 == 0 {
                    matrix[1] = matrix[0];
                }
                let x = [draw(), draw(), draw()];
                rhs = matrix.map(|row| row.iter().zip(x).map(|(a, b)| a * b).sum());
            }
            let det = determinant(matrix);
            if det == 0 && !known {
                continue;
            }
            let feasible = known
                || (0..3).all(|j| {
                    let mut m = matrix;
                    for (row, b) in m.iter_mut().zip(rhs) {
                        row[j] = b;
                    }
                    determinant(m) % det == 0
                });
            let mut atoms = Vec::new();
            for (row, b) in matrix.iter().zip(rhs) {
                let terms: Vec<_> = row
                    .iter()
                    .enumerate()
                    .filter(|(_, c)| **c != 0)
                    .map(|(i, &c)| (i as u32 + 1, Number::integer(c)))
                    .collect();
                for lower in [true, false] {
                    atoms.push(Atom {
                        row: terms.clone().into(),
                        lower,
                        bound: Number::integer(b),
                        strict: false,
                    });
                }
            }
            let planes: Vec<_> = atoms
                .iter()
                .map(|atom| Plane {
                    atom,
                    lower: atom.lower,
                    neg: false,
                    rhs: atom.bound.num,
                })
                .collect();
            match attempt(&planes, 4, &mut work).unwrap() {
                Outcome::Infeasible => assert!(!feasible),
                Outcome::Point(values) => {
                    assert!(feasible);
                    for (row, b) in matrix.iter().zip(rhs) {
                        let lhs: i128 = row.iter().zip(&values[1..]).map(|(c, v)| *c * v.num).sum();
                        assert_eq!(lhs, b);
                    }
                }
                Outcome::Open => panic!("small equations must finish"),
            }
        }
    }
}
