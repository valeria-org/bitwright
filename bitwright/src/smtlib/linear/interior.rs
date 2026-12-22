//! Try to construct an integer point in a wide polyhedron before splitting.
//! Aim far enough inside each half-space to absorb rounding. Floating
//! point is used only for a candidate. Failure says nothing about
//! feasibility and success requires checking every original bound exactly.

use super::{Number, Plane, Unknown, Work};

pub(super) fn attempt(
    planes: &[Plane<'_>],
    n: usize,
    work: &mut Work<'_>,
) -> Result<Option<Vec<Number>>, Unknown> {
    let mut matrix = Vec::with_capacity(planes.len());
    for p in planes {
        let mut row = vec![0.0; n + 1];
        // Write the slack as b - A*x, flipped for a lower bound.
        let sign = if p.lower { -1.0 } else { 1.0 };
        let mut margin = 0.25;
        for &(v, c) in &*p.atom.row {
            row[v as usize] = -sign * c.num as f64;
            margin += 0.5 * (c.num as f64).abs();
        }
        // Unit bounds survive nearest-integer rounding as they are.
        if p.atom.row.len() == 1 {
            margin = 0.0;
        }
        row[n] = sign * p.rhs as f64 - margin;
        matrix.push(row);
    }
    let Some(point) = interior(matrix, n, work)? else {
        return Ok(None);
    };
    if point.iter().any(|x| !x.is_finite() || x.abs() > 1e30) {
        return Ok(None);
    }
    let values: Vec<_> = point
        .iter()
        .map(|x| Number::integer(x.round() as i128))
        .collect();
    work.charge(planes.iter().map(|p| p.atom.row.len()).sum())?;
    if planes
        .iter()
        .all(|p| p.atom.holds(&values).is_ok_and(|ok| ok != p.neg))
    {
        return Ok(Some(values));
    }
    Ok(None)
}

/// A short floating-point feasibility search with all nonbasic values
/// at zero. Original variables are free. Only slack variables must be
/// nonnegative. The pivot bound is purely a limit on this heuristic.
fn interior(
    mut a: Vec<Vec<f64>>,
    n: usize,
    work: &mut Work<'_>,
) -> Result<Option<Vec<f64>>, Unknown> {
    let mut basic: Vec<_> = (n..n + a.len()).collect();
    let mut nonbasic: Vec<_> = (0..n).collect();
    let mut remaining = 10_000_000u64.min(work.limit.saturating_sub(work.propagations) / 4);
    let cost = (a.len() * (n + 1)) as u64;
    let mut pivot = Vec::with_capacity(n + 1);
    for _ in 0..(16 * n + 64) {
        if remaining < cost {
            return Ok(None);
        }
        remaining -= cost;
        work.charge(cost as usize)?;
        let leaving = (0..a.len())
            .filter(|&i| basic[i] >= n && a[i][n] < -1e-8)
            .min_by(|&i, &j| a[i][n].total_cmp(&a[j][n]));
        let Some(i) = leaving else {
            let mut point = vec![0.0; n];
            for (&v, row) in basic.iter().zip(&a) {
                if v < n {
                    point[v] = row[n];
                }
            }
            return Ok(Some(point));
        };
        let entering = (1..n)
            .filter(|&j| a[i][j] > 1e-10 || nonbasic[j] < n && a[i][j] < -1e-10)
            .max_by(|&x, &y| {
                (nonbasic[x] < n)
                    .cmp(&(nonbasic[y] < n))
                    .then_with(|| a[i][x].abs().total_cmp(&a[i][y].abs()))
            });
        let Some(j) = entering else {
            return Ok(None);
        };
        std::mem::swap(&mut basic[i], &mut nonbasic[j]);
        pivot.clone_from(&a[i]);
        let inv = pivot[j].recip();
        for c in &mut pivot {
            *c *= -inv;
        }
        pivot[j] = inv;
        for (k, row) in a.iter_mut().enumerate() {
            let factor = row[j];
            if k != i && factor != 0.0 {
                row[j] = 0.0;
                for (x, &c) in row.iter_mut().zip(&pivot) {
                    *x += factor * c;
                }
            }
        }
        std::mem::swap(&mut pivot, &mut a[i]);
    }
    Ok(None)
}
