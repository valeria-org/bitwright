//! Try to construct an integer point in a wide polyhedron before splitting.
//! Aim far enough inside each half-space to absorb rounding. Floating
//! point is used only for a candidate. Failure says nothing about
//! feasibility and success requires checking every original bound exactly.

use super::{Number, Plane, Unknown, Work};
use crate::solve::slacks::{self, Guess};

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
    let mut remaining = 10_000_000u64.min(work.limit.saturating_sub(work.propagations) / 4);
    let Some(Guess::Point(point)) = slacks::guess(matrix, n, |cost| -> Result<bool, Unknown> {
        if remaining < cost as u64 {
            return Ok(false);
        }
        remaining -= cost as u64;
        work.charge(cost)?;
        Ok(true)
    })?
    else {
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
