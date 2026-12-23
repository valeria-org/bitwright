//! Refuting a bounded integer system via its slacks. Given A*x <= b,
//! write A*x + s = b, s nonnegative and integral. A strictly positive
//! row combination with zero coefficients on x gives a finite budget
//! for every s. Other row combinations give necessary divisibility
//! conditions. Exhausting the budget without meeting those conditions
//! proves infeasibility. No conclusion is drawn on any resource limit.

use super::super::super::number::gcd;
use super::{Plane, Unknown, Work};

pub(super) fn refutes(
    mut planes: Vec<Plane<'_>>,
    n: usize,
    work: &mut Work<'_>,
) -> Result<bool, Unknown> {
    if n > 64 {
        return Ok(false);
    }
    if planes.len() > n {
        // Bounds on individual columns can hide a smaller contradictory
        // subsystem. For example, x can be represented as u - v with
        // u and v nonnegative. Dropping bounds only weakens the system.
        // Never use a model of this relaxation as a candidate.
        work.charge(planes.len())?;
        planes.retain(|p| p.atom.row.len() > 1);
        if planes.len() < 3 {
            return Ok(false);
        }
    }
    let m = planes.len();
    if m > n {
        return Ok(false);
    }
    let cost = m * m * (n + m);
    if cost as u64 > work.limit.saturating_sub(work.propagations) / 8 {
        return Ok(false);
    }
    work.charge(cost)?;
    let mut rows = vec![vec![0; n + m]; m];
    let mut b = Vec::with_capacity(m);
    for (row, p) in rows.iter_mut().zip(planes) {
        let signed = |x: i128| if p.lower { x.checked_neg() } else { Some(x) };
        let Some(rhs) = signed(p.rhs) else {
            return Ok(false);
        };
        b.push(rhs);
        for &(v, c) in &*p.atom.row {
            let Some(k) = signed(c.num) else {
                return Ok(false);
            };
            row[v as usize] = k;
        }
    }
    let Some(budget) = plan(rows, &b, n) else {
        return Ok(false);
    };
    budget.refutes(work)
}

/// Integer row reduction, recording the combination next to each row.
/// Checked arithmetic lets this optional test decline a large matrix.
fn reduce(mut rows: Vec<Vec<i128>>, n: usize) -> Option<Vec<Vec<i128>>> {
    for (i, row) in rows.iter_mut().enumerate() {
        row[n + i] = 1;
    }
    let mut pivot = 0;
    for col in 0..n {
        let Some(i) = (pivot..rows.len())
            .filter(|&i| rows[i][col] != 0)
            .min_by_key(|&i| rows[i][col].unsigned_abs())
        else {
            continue;
        };
        rows.swap(pivot, i);
        let source = rows[pivot].clone();
        for (i, row) in rows.iter_mut().enumerate() {
            if i == pivot || row[col] == 0 {
                continue;
            }
            let g = gcd(source[col].checked_abs()?, row[col].checked_abs()?);
            let a = source[col] / g;
            let b = row[col] / g;
            let mut factor = 0;
            for (v, &c) in row.iter_mut().zip(&source) {
                *v = v.checked_mul(a)?.checked_sub(b.checked_mul(c)?)?;
                factor = gcd(factor, v.checked_abs()?);
            }
            if factor > 1 {
                for v in row {
                    *v /= factor;
                }
            }
        }
        pivot += 1;
        if pivot == rows.len() {
            return None;
        }
    }
    Some(rows)
}

struct Condition {
    weights: Vec<u64>,
    modulus: u64,
    rhs: u64,
}

struct Budget {
    cost: Vec<u64>,
    target: u64,
    tests: Vec<Condition>,
}

fn dot(x: &[i128], y: &[i128]) -> Option<i128> {
    x.iter()
        .zip(y)
        .try_fold(0i128, |v, (&a, &b)| v.checked_add(a.checked_mul(b)?))
}

/// For nonnegative slacks s with w.s = t, a required integer
/// (C - a.s)/d lies in the convex hull of (C - a_i*t/w_i)/d.
/// When t is zero all the slacks vanish and each vertex gives C/d.
/// Overflow skips this test and leaves the existing search available.
fn misses_integers(a: &[i128], w: &[i128], t: i128, c: i128, d: i128) -> Option<bool> {
    debug_assert!(!w.is_empty() && w.len() == a.len() && d > 0 && t >= 0);
    let mut lo = i128::MAX;
    let mut hi = i128::MIN;
    for (&x, &weight) in a.iter().zip(w) {
        let num = c.checked_mul(weight)?.checked_sub(x.checked_mul(t)?)?;
        let den = d.checked_mul(weight)?;
        let floor = num.div_euclid(den);
        let ceil = floor.checked_add(i128::from(num.rem_euclid(den) != 0))?;
        lo = lo.min(ceil);
        hi = hi.max(floor);
        if lo <= hi {
            return Some(false);
        }
    }
    Some(lo > hi)
}

fn plan(rows: Vec<Vec<i128>>, b: &[i128], n: usize) -> Option<Budget> {
    let rows = reduce(rows, n)?;
    // A row [0 | w] states w*s = w*b. Orient w to be positive.

    let source = rows.iter().find(|r| {
        r[..n].iter().all(|&x| x == 0)
            && (r[n..].iter().all(|&x| x > 0) || r[n..].iter().all(|&x| x < 0))
    })?;
    let weights: Vec<_> = source[n..]
        .iter()
        .map(|x| x.checked_abs())
        .collect::<Option<_>>()?;
    let total = dot(&weights, b)?;
    if total < 0 {
        return Some(Budget::impossible());
    }
    let mut order: Vec<_> = (0..weights.len()).collect();
    order.sort_unstable_by_key(|&j| std::cmp::Reverse(weights[j]));
    let cost = order
        .iter()
        .map(|&j| u64::try_from(weights[j]).ok())
        .collect::<Option<Vec<_>>>()?;
    let mut tests = Vec::new();
    // Every other row [a | w] requires w*s = w*b modulo
    // gcd(a), since the entries of x are integral.
    for row in &rows {
        let modulus = row[..n]
            .iter()
            .try_fold(0, |g, x| Some(gcd(g, x.checked_abs()?)))?;
        if modulus <= 1 || modulus > i64::MAX as i128 {
            continue;
        }
        let c = dot(&row[n..], b)?;
        if misses_integers(&row[n..], &weights, total, c, modulus) == Some(true) {
            return Some(Budget::impossible());
        }
        let rhs = c.rem_euclid(modulus) as u64;
        let weights = order
            .iter()
            .map(|&i| row[n + i].rem_euclid(modulus) as u64)
            .collect();
        tests.push(Condition {
            weights,
            modulus: modulus as u64,
            rhs,
        });
    }
    tests.sort_unstable_by_key(|t| std::cmp::Reverse(t.modulus));
    Some(Budget {
        cost,
        target: u64::try_from(total).ok()?,
        tests,
    })
}

impl Budget {
    fn impossible() -> Self {
        Self {
            cost: Vec::new(),
            target: 0,
            tests: vec![],
        }
    }

    fn refutes(&self, work: &mut Work<'_>) -> Result<bool, Unknown> {
        if self.cost.is_empty() {
            return Ok(true);
        }
        // A remainder must be divisible by the common factor of all
        // still available weights. Check this before descending so an
        // impossible prefix can skip the entire suffix.
        work.charge(2 * self.cost.len())?;
        let mut factor = self.cost.clone();
        for j in (0..factor.len() - 1).rev() {
            factor[j] = gcd(i128::from(factor[j]), i128::from(factor[j + 1])) as u64;
        }
        // A step only needs this extra check when the factor grows.
        // The last slack already has a direct divisibility check.
        let last = factor.len() - 1;
        factor[last] = 1;
        for j in (1..last).rev() {
            if factor[j] == factor[j - 1] {
                factor[j] = 1;
            }
        }
        // Enumerate each feasible prefix once, using smaller weights
        // last. The final slack is determined by the remaining budget.
        // On backtracking, return exactly the cost of the old choice.
        let mut slack = vec![0; self.cost.len()];
        let mut at = 0;
        let mut left = self.target;
        let limit =
            work.propagations + 40_000_000u64.min(work.limit.saturating_sub(work.propagations) / 4);
        loop {
            if work.propagations >= limit {
                return Ok(false);
            }
            work.step()?;
            if at + 1 < slack.len() {
                at += 1;
                slack[at] = 0;
                if factor[at] == 1 || left.is_multiple_of(factor[at]) {
                    continue;
                }
            } else if left.is_multiple_of(self.cost[at]) {
                slack[at] = left / self.cost[at];
                let mut possible = true;
                for check in &self.tests {
                    work.step()?;
                    // Sum of the slacks is at most the u64 budget, so
                    // products with reduced residues sum exactly in u128.
                    let sum = slack
                        .iter()
                        .zip(&check.weights)
                        .map(|(&s, &w)| u128::from(s) * u128::from(w))
                        .sum::<u128>();
                    if sum % u128::from(check.modulus) != u128::from(check.rhs) {
                        possible = false;
                        break;
                    }
                }
                if possible {
                    return Ok(false);
                }
            }
            loop {
                if at == 0 {
                    return Ok(true);
                }
                at -= 1;
                let unit = self.cost[at];
                if left >= unit {
                    slack[at] += 1;
                    left -= unit;
                    break;
                }
                left += slack[at] * unit;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Atom, Number};
    use super::*;
    use crate::testutil::Rng;

    #[test]
    fn bounded_inequalities_match_exhaustive_integer_solutions() {
        let mut rng = Rng(781803);
        let mut work = Work::new(u64::MAX, None);
        let mut cases = [0; 2];
        for _ in 0..5000 {
            let [a, b, c, d, h, k] = std::array::from_fn(|_| rng.below(11) as i128 - 5);
            let det = a * d - b * c;
            if det == 0 {
                continue;
            }
            let [p, q] = std::array::from_fn(|_| 1 + rng.below(5) as i128);
            let total = rng.below(23) as i128 - 2;
            let rows = vec![
                vec![a, b, 0, 0, 0],
                vec![c, d, 0, 0, 0],
                vec![-p * a - q * c, -p * b - q * d, 0, 0, 0],
            ];
            let budget = plan(rows, &[h, k, total - p * h - q * k], 2).unwrap();
            // The first two linear forms must equal h-u and k-v for
            // u,v >= 0 with p*u+q*v <= total. Solve those equations
            // directly and test that both coordinates are integral.
            let mut possible = false;
            for u in 0..=total {
                for v in 0..=total {
                    possible |= p * u + q * v <= total
                        && ((h - u) * d - (k - v) * b) % det == 0
                        && ((k - v) * a - (h - u) * c) % det == 0;
                }
            }
            cases[possible as usize] += 1;
            assert_eq!(budget.refutes(&mut work).unwrap(), !possible);
        }
        assert!(cases.iter().all(|&count| count > 1000));
    }

    #[test]
    fn dropping_bounds_can_only_refute_a_weaker_system() {
        // Unit bounds obscure x + y = 2 and x - y = k. For odd k
        // even the weaker system has no integer point.
        for k in -16i128..=16 {
            for mask in 0..8 {
                let input = [
                    ([1i128, 1, 0], 2),
                    ([1, -3, 0], 2 * k - 2),
                    ([-1, 1, 0], -k),
                    ([-1, 0, 0], 20),
                    ([0, -1, 0], 20),
                    ([0, 0, -1], 20),
                ];
                let rows: Vec<_> = input
                    .iter()
                    .enumerate()
                    .map(|(i, (c, b))| {
                        let lower = mask & (1 << i) != 0;
                        let coefficient = |v: i128| Number::integer(if lower { -v } else { v });
                        Atom {
                            row: c
                                .iter()
                                .enumerate()
                                .filter(|&(_, &a)| a != 0)
                                .map(|(j, &a)| (j as u32 + 1, coefficient(a)))
                                .collect(),
                            bound: coefficient(*b),
                            lower,
                            strict: false,
                        }
                    })
                    .collect();
                let planes = || {
                    rows.iter()
                        .map(|a| Plane {
                            atom: a,
                            lower: a.lower,
                            rhs: a.bound.num,
                            neg: false,
                        })
                        .collect()
                };
                let mut work = Work::new(1_000_000, None);
                assert_eq!(refutes(planes(), 4, &mut work).unwrap(), k % 2 != 0);
                let mut work = Work::new(64, None);
                assert!(!refutes(planes(), 4, &mut work).unwrap());
                assert!(work.propagations <= 64);
            }
        }
    }

    #[test]
    fn integer_intervals_round_negative_values_and_decline_overflow() {
        for a in -3i128..=3 {
            for b in -3i128..=3 {
                for t in 0i128..=5 {
                    for c in -8i128..=8 {
                        for d in 2i128..=5 {
                            // The two vertices give (c - a*t/2)/d and
                            // (c - b*t/3)/d. Multiplying by 6*d gives
                            // their exact integer numerators.
                            let x = 6 * c - 3 * a * t;
                            let y = 6 * c - 2 * b * t;
                            let possible =
                                (-20..=20).any(|k| (x.min(y)..=x.max(y)).contains(&(k * 6 * d)));
                            assert_eq!(misses_integers(&[a, b], &[2, 3], t, c, d), Some(!possible));
                        }
                    }
                }
            }
        }
        assert_eq!(misses_integers(&[1], &[2], 1, i128::MAX, 3), None);
        assert_eq!(misses_integers(&[i128::MIN], &[1], 2, 1, 3), None);
    }
}
