//! Try to complete a small rational assignment. Coordinates appearing
//! only in equations may be determined once a few other coordinates are
//! fixed. Unit differences give the exact system when that specialization
//! is affine. Otherwise they are just guesses. Check every original root.

use super::super::evaluate;
use super::{Assignment, Atom, Check, Facts, Number, Range, Unknown, Work, product};

fn eliminate(mut rows: Vec<Vec<Number>>, width: usize) -> Option<Vec<Number>> {
    let mut pivots = Vec::new();
    for col in 0..width {
        let rank = pivots.len();
        let Some(k) = (rank..rows.len()).find(|&i| rows[i][col] != Number::ZERO) else {
            continue;
        };
        pivots.push(col);
        rows.swap(k, rank);
        let (head, rest) = rows.split_at_mut(rank + 1);
        let row = &mut head[rank];
        let divisor = row[col];
        for v in &mut row[col..] {
            *v = v.divide(divisor).ok()?;
        }
        for r in rest {
            if r[col] == Number::ZERO {
                continue;
            }
            let scale = r[col].negate().ok()?;
            for (v, c) in r[col..].iter_mut().zip(&row[col..]) {
                *v = v.add_product(scale, *c).ok()?;
            }
        }
    }
    if rows[pivots.len()..]
        .iter()
        .any(|r| r[width] != Number::ZERO)
    {
        return None;
    }
    let mut out = vec![Number::ZERO; width];
    for (&col, row) in pivots.iter().zip(&rows).rev() {
        let sum = row[col + 1..width]
            .iter()
            .zip(&out[col + 1..])
            .try_fold(row[width], |s, (&a, &b)| s.add_product(a, b))
            .ok()?;
        out[col] = sum.negate().ok()?;
    }
    Some(out)
}

fn products(q: &Check<'_>, point: &mut [Number]) -> Option<()> {
    for &(i, f) in &q.rows {
        point[i] = product(f, point).ok()?
    }
    Some(())
}

/// The last column initially holds the value at zero. Subtract it
/// from the values at each unit vector, then subtract the equality
/// bounds from the last column to form the augmented matrix.
fn fill(q: &Check<'_>, equations: &[Atom], missing: &[usize], point: &mut [Number]) -> Option<()> {
    let n = missing.len();
    for &v in missing {
        point[v] = Number::ZERO;
    }
    let mut matrix = vec![vec![Number::ZERO; n + 1]; equations.len()];
    for col in (0..=n).rev() {
        if col < n {
            point[missing[col]] = Number::ONE;
        }
        products(q, point)?;
        for (row, eq) in matrix.iter_mut().zip(equations) {
            let at = evaluate(&eq.row, point).ok()?;
            row[col] = if col == n {
                at
            } else {
                at.plus(row[n].negate().ok()?).ok()?
            };
        }
        if col < n {
            point[missing[col]] = Number::ZERO;
        }
    }
    for (row, eq) in matrix.iter_mut().zip(equations) {
        row[n] = row[n].plus(eq.bound.negate().ok()?).ok()?;
    }
    for (&i, x) in missing.iter().zip(eliminate(matrix, n)?) {
        point[i] = x;
    }
    Some(())
}

impl Facts {
    pub(super) fn complete(
        &self,
        q: &mut Check<'_>,
        vars: &[usize],
        limits: &[Range],
        bools: &Assignment,
        cost: usize,
        work: &mut Work<'_>,
    ) -> Result<Option<Vec<Number>>, Unknown> {
        if !(2..=16).contains(&self.equations.len())
            || vars.len() > 64
            || !q.quotients.is_empty()
            || cost > 2048
        {
            return Ok(None);
        }
        let n = limits.len();
        // Each coordinate can occur in many products. Charge the row
        // scans and scalar seed filtering before building the masks.
        let setup =
            cost * (2 + self.equations.len() + vars.len()) + vars.len() * 9 * self.bounds.len();
        let budget = work.limit.saturating_sub(work.propagations) / 16;
        if setup as u64 >= budget || work.expired() {
            return Ok(None);
        }
        work.charge(setup)?;
        let mut masks = vec![0u64; n];
        for (k, &i) in vars.iter().enumerate() {
            masks[i] = 1 << k;
        }
        let support = |row: &[(u32, Number)], m: &[u64]| {
            row.iter().fold(0u64, |acc, &(i, _)| acc | m[i as usize])
        };
        for &(i, (a, b)) in &q.rows {
            masks[i] = support(&a.row, &masks) | support(&b.row, &masks);
        }
        // The variables used solely by equations can be filled in after
        // choosing values for the rest. Ignore both halves of an equality.
        let mut dependent = 0u64;
        for eq in &self.equations {
            dependent |= support(&eq.row, &masks);
        }
        let equations = dependent;
        let mut singles = equations;
        let mut tests = Vec::new();
        for a in &self.bounds {
            if self
                .equations
                .iter()
                .any(|e| e.row == a.row && e.bound == a.bound)
            {
                continue;
            }
            let m = support(&a.row, &masks);
            dependent &= !m;
            if m.count_ones() > 1 {
                singles &= !m;
            }
            tests.push((a, m));
        }
        // If equations outnumber private inputs, also allow coordinates
        // with scalar restrictions. Keep a product from having unknowns
        // on both sides when admitting these additional columns.
        let primary = dependent;
        if primary != 0 && (primary.count_ones() as usize) < self.equations.len() {
            for &i in vars {
                let b = masks[i];
                let next = dependent | b;
                if b & singles == 0 || b & dependent != 0 {
                    continue;
                }
                if q.rows.iter().all(|&(_, (x, y))| {
                    let a = support(&x.row, &masks);
                    let c = support(&y.row, &masks);
                    (a & b == 0 || c & next == 0) && (c & b == 0 || a & next == 0)
                }) {
                    dependent = next;
                }
            }
        }
        let expanded = primary != dependent;
        let missing: Vec<_> = vars
            .iter()
            .copied()
            .filter(|&v| dependent & masks[v] != 0)
            .collect();
        if !(2..=16).contains(&missing.len()) {
            return Ok(None);
        }
        let completion =
            (missing.len() + 3) * cost + self.equations.len() * missing.len() * missing.len();
        let evaluation = if expanded { completion } else { cost };
        let mut fuel = ((budget.min(3_000_000) as usize).saturating_sub(setup + completion)
            / evaluation)
            .min(256);
        if fuel == 0 {
            return Ok(None);
        }
        let seeds = [
            Number::ZERO,
            Number::ONE,
            Number::MINUS_ONE,
            Number::integer(2),
            Number::integer(-2),
            Number::new(1, 2),
            Number::new(-1, 2),
            Number::integer(3),
            Number::integer(-3),
        ];
        let mut point = vec![Number::ZERO; n];
        let mut choices = Vec::new();
        for &i in vars {
            if dependent & masks[i] != 0 {
                continue;
            }
            let values: Vec<_> = seeds.into_iter().filter(|&x| self.allows(i, x)).collect();
            let middle = limits[i]
                .lo
                .zip(limits[i].hi)
                .and_then(|(lo, hi)| lo.plus(hi).and_then(|x| x.times(Number::new(1, 2))).ok())
                .filter(|&x| self.allows(i, x));
            let Some(v) = middle.or_else(|| values.first().copied()) else {
                return Ok(None);
            };
            point[i] = v;
            choices.push((i, values));
        }
        // Repair one guessed coordinate at a time. If an inequality
        // failed on a solved value, all inputs of the equations may
        // matter, because the solution changes with the coefficients.
        let score = |point: &mut [Number]| -> Option<(usize, u64)> {
            if expanded {
                fill(q, &self.equations, &missing, point)?;
            }
            products(q, point)?;
            let mut failed = 0;
            let mut affected = 0;
            for &(a, m) in &tests {
                if !a.holds(point).ok()? {
                    failed += 1;
                    affected |= m;
                }
            }
            if affected & dependent != 0 {
                affected |= equations;
            }
            Some((failed, affected & !dependent))
        };
        for _ in 0..8 {
            if fuel == 0 {
                break;
            }
            fuel -= 1;
            work.charge(evaluation)?;
            let Some((mut best, affected)) = score(&mut point) else {
                break;
            };
            if best == 0 {
                work.charge(completion)?;
                if !work.expired()
                    && (expanded || fill(q, &self.equations, &missing, &mut point).is_some())
                    && matches!(q.accept(&mut point, bools), Ok(true))
                {
                    return Ok(Some(point));
                }
                break;
            }
            let mut next = None;
            for &(i, ref values) in &choices {
                if affected & masks[i] == 0 {
                    continue;
                }
                let saved = point[i];
                for &v in values {
                    if v == saved {
                        continue;
                    }
                    if fuel == 0 {
                        return Ok(None);
                    }
                    work.charge(evaluation)?;
                    fuel -= 1;
                    point[i] = v;
                    if let Some((k, _)) = score(&mut point)
                        && k < best
                    {
                        best = k;
                        next = Some((i, v));
                    }
                }
                point[i] = saved;
            }
            let Some((i, v)) = next else { break };
            point[i] = v;
        }
        Ok(None)
    }
}
