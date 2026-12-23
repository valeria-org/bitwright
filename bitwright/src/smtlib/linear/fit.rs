//! Try an integer witness near the bounding planes of a dense system.
//! Floating point is only a way to propose values. Every original bound
//! must hold exactly, including its polarity, before we return a point.

use super::{Number, Plane, Unknown, Work};

#[derive(Clone)]
struct Fit {
    center: Vec<f64>,
    inverse: Vec<Vec<f64>>,
}

impl Fit {
    // Update the least-squares point and inverse normal matrix together.
    // For an observation a.x = b, direction = inverse * a and
    // divisor = a.direction + 1/weight. A hard choice has infinite weight.
    fn adjust(&mut self, direction: &[f64], divisor: f64, residual: f64) -> bool {
        if divisor <= 0.0 || !divisor.is_finite() || !residual.is_finite() {
            return false;
        }
        for ((x, row), &d) in self.center.iter_mut().zip(&mut self.inverse).zip(direction) {
            // Pinned coordinates have zero rows and never change again.
            if d == 0.0 {
                continue;
            }
            let ratio = d / divisor;
            *x += ratio * residual;
            for (v, &y) in row.iter_mut().zip(direction) {
                *v -= ratio * y;
            }
        }
        true
    }

    fn observe(&mut self, plane: &Plane<'_>, norm: f64, direction: &mut [f64]) -> bool {
        // Aim half an integer step inside each bound. Weight by the
        // inverse row length so one large coefficient need not dominate.
        let mut residual = plane.rhs as f64 + if plane.lower { 0.5 } else { -0.5 };
        direction.fill(0.0);
        for &(i, c) in &*plane.atom.row {
            residual -= self.center[i as usize] * c.num as f64;
            for (d, &v) in direction.iter_mut().zip(&self.inverse[i as usize]) {
                *d += v * c.num as f64;
            }
        }
        let mut divisor = norm;
        for &(i, c) in &*plane.atom.row {
            divisor += direction[i as usize] * c.num as f64;
        }
        self.adjust(direction, divisor, residual)
    }

    fn pin(&mut self, i: usize, offset: f64, direction: &mut [f64]) -> bool {
        let target = self.center[i].round() + offset;
        direction.copy_from_slice(&self.inverse[i]);
        if !self.adjust(direction, direction[i], target - self.center[i]) {
            return false;
        }
        self.center[i] = target;
        self.inverse[i].fill(0.0);
        for row in &mut self.inverse {
            row[i] = 0.0;
        }
        true
    }

    fn nearest(
        &self,
        first: Option<(usize, f64)>,
        work: &mut Work<'_>,
    ) -> Result<Option<Vec<f64>>, Unknown> {
        let n = self.center.len();
        work.charge(n * (n + 4))?;
        let mut fit = self.clone();
        let mut direction = vec![0.0; n];
        for step in 1..n {
            work.charge(n * (n + 4))?;
            if step == 1
                && let Some((i, offset)) = first
            {
                if !fit.pin(i, offset, &mut direction) {
                    return Ok(None);
                }
                continue;
            }
            // Prefer a coordinate far from a rounding tie relative to
            // its uncertainty. Refit all remaining coordinates after it.
            let mut index = None;
            let mut best = -1.0;
            for (i, &x) in fit.center.iter().enumerate().skip(1) {
                let variance = fit.inverse[i][i];
                if variance > 0.0 {
                    let distance = 0.5 - (x.round() - x).abs();
                    let score = distance * distance / variance;
                    if score > best {
                        index = Some(i);
                        best = score;
                    }
                }
            }
            let Some(i) = index else { return Ok(None) };
            if !fit.pin(i, 0.0, &mut direction) {
                return Ok(None);
            }
        }
        Ok(Some(fit.center))
    }
}

fn checked(planes: &[Plane<'_>], candidate: &[f64]) -> Option<Vec<Number>> {
    if candidate
        .iter()
        .any(|v| !v.is_finite() || v.abs() >= (1u64 << 52) as f64)
    {
        return None;
    }
    let values: Vec<_> = candidate
        .iter()
        .map(|x| Number::integer(x.round() as i128))
        .collect();
    planes
        .iter()
        .all(|p| p.atom.holds(&values).is_ok_and(|v| v != p.neg))
        .then_some(values)
}

pub(super) fn attempt(
    planes: &[Plane<'_>],
    n: usize,
    work: &mut Work<'_>,
) -> Result<Option<Vec<Number>>, Unknown> {
    if !(6..=129).contains(&n) || planes.len() <= n || planes.len() > 3 * n {
        return Ok(None);
    }
    // Reserve most of the remaining budget for the regular search.
    // The setup and each trial have a fixed upper bound on their charges.
    // Require more non-unary constraints than columns so the slack
    // refutation below keeps its existing budget on smaller systems.
    let available = (work.limit.saturating_sub(work.propagations) / 16).min(16_000_000) as usize;
    let build = planes.len() * n * (2 * n + 4);
    let trial = n * (n * (n + 4) + planes.len());
    if available < build + trial || planes.iter().filter(|p| p.atom.row.len() > 1).count() <= n {
        return Ok(None);
    }
    work.charge(planes.len() * n)?;
    let mut distance = 0.0_f64;
    let mut norm = Vec::with_capacity(planes.len());
    for p in planes {
        let length = p
            .atom
            .row
            .iter()
            .map(|(_, c)| (c.num as f64).powi(2))
            .sum::<f64>()
            .sqrt();
        if length == 0.0 {
            return Ok(None);
        }
        distance = distance.max((p.rhs as f64).abs() / length);
        norm.push(length);
    }
    // Scale the diagonal penalty relative to the average diagonal
    // of the normal matrix. Far from the origin even a small relative
    // penalty can move the center across an integer, so reduce it as
    // the distance to the planes grows. Keep a positive floor to limit
    // cancellation when an entire direction is unconstrained.
    let inverse_penalty = (64.0 * distance).clamp(8192.0, (1u64 << 30) as f64);
    let scale = inverse_penalty * (n - 1) as f64 / norm.iter().sum::<f64>();
    let mut fit = Fit {
        center: vec![0.0; n],
        inverse: vec![vec![0.0; n]; n],
    };
    for (i, row) in fit.inverse.iter_mut().enumerate().skip(1) {
        row[i] = scale;
    }
    let mut direction = vec![0.0; n];
    for (plane, w) in planes.iter().zip(norm) {
        work.charge(n * (2 * n + 3))?;
        if !fit.observe(plane, w, &mut direction) {
            return Ok(None);
        }
    }
    // A weakly constrained coordinate can move an entire group.
    // Retry nearby choices for either of the two least constrained axes.
    let mut axes: Vec<_> = (1..n).collect();
    axes.sort_unstable_by(|&i, &j| fit.inverse[j][j].total_cmp(&fit.inverse[i][i]));
    let retries = axes.into_iter().take(2).flat_map(|i| {
        [0.0, 1.0, -1.0, 2.0, -2.0]
            .into_iter()
            .map(move |d| Some((i, d)))
    });
    for first in std::iter::once(None)
        .chain(retries)
        .take((available - build) / trial)
    {
        let Some(point) = fit.nearest(first, work)? else {
            return Ok(None);
        };
        work.charge(n * planes.len())?;
        if let Some(values) = checked(planes, &point) {
            return Ok(Some(values));
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::super::Atom;
    use super::*;

    #[test]
    fn integer_differences_allow_free_translation_and_respect_polarity() {
        for shift in -9..=9 {
            for inconsistent in [false, true] {
                let mut atoms = Vec::new();
                let mut bounds = Vec::new();
                for (i, d) in [shift, 2, -1, 0, 1 - shift].into_iter().enumerate() {
                    for lower in [false, true] {
                        let rhs = d + i128::from(inconsistent && i == 0 && lower);
                        let neg = (i % 2 == 0) != lower;
                        let adjust = if !neg {
                            0
                        } else if lower {
                            1
                        } else {
                            -1
                        };
                        atoms.push(Atom {
                            row: [
                                (i as u32 + 1, Number::integer(1)),
                                (i as u32 + 2, Number::integer(-1)),
                            ]
                            .into_iter()
                            .collect(),
                            bound: Number::integer(rhs - adjust),
                            lower: lower != neg,
                            strict: false,
                        });
                        bounds.push((lower, neg, rhs));
                    }
                }
                let planes: Vec<_> = atoms
                    .iter()
                    .zip(bounds)
                    .map(|(atom, (lower, neg, rhs))| Plane {
                        atom,
                        lower,
                        neg,
                        rhs,
                    })
                    .collect();
                let mut small = Work::new(64, None);
                assert!(attempt(&planes, 7, &mut small).unwrap().is_none());
                assert_eq!(small.propagations, 0);
                let mut work = Work::new(1_000_000, None);
                let point = attempt(&planes, 7, &mut work).unwrap();
                assert!(work.propagations <= work.limit / 16);
                assert_eq!(point.is_none(), inconsistent);
                if let Some(values) = point {
                    for (i, d) in [shift, 2, -1, 0, 1 - shift].into_iter().enumerate() {
                        assert_eq!(values[i + 1].num - values[i + 2].num, d);
                    }
                }
            }
        }
    }

    #[test]
    fn translating_a_narrow_band_keeps_integer_witnesses() {
        for offset in [-1_000_000, 0, 1_000_000] {
            let mut rows = Vec::new();
            for i in 1..=9u32 {
                let j = i % 9 + 1;
                // The translated point x_i = offset+i meets all lower
                // bounds exactly. Each upper bound is one unit higher.
                let lhs = 2 * (offset + i128::from(i)) + offset + i128::from(j);
                for lower in [false, true] {
                    let mut row = [(i, Number::integer(2)), (j, Number::integer(1))];
                    row.sort_unstable_by_key(|&(k, _)| k);
                    rows.push(Atom {
                        row: row.into_iter().collect(),
                        bound: Number::integer(lhs + i128::from(!lower)),
                        lower,
                        strict: false,
                    });
                }
            }
            let planes: Vec<_> = rows
                .iter()
                .map(|atom| Plane {
                    atom,
                    lower: atom.lower,
                    neg: false,
                    rhs: atom.bound.num,
                })
                .collect();
            let point = attempt(&planes, 10, &mut Work::new(1_000_000, None))
                .unwrap()
                .unwrap();
            assert!(rows.iter().all(|atom| atom.holds(&point).unwrap()));
        }
    }

    #[test]
    fn discard_unreliable_coordinates() {
        for x in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY, 1e30, -1e30] {
            assert!(checked(&[], &[0.0, x]).is_none());
        }
    }
}
