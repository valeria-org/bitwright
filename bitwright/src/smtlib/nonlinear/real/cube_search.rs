//! Try simultaneous pure cube equations, optionally after sampling
//! a shared affine parameter. Every proposal needs full exact replay.
use super::super::Scalar;
use super::{
    Number, Open, Outcome, Root, Sat, Search, Source, Trials, Unknown, Value, Work, linear, project,
};

// Require two different cube coordinates. A common linear coordinate
// of these equations is a useful candidate for a rational trial value.
fn parameters(rows: &[Source], base: &[Option<Value>]) -> (usize, Option<usize>) {
    let mut cubes = Vec::new();
    let mut usage = vec![0usize; base.len()];
    for p in rows {
        let mut cubic = false;
        for key in p.0.keys() {
            if let [a, b, c] = **key
                && a == b
                && b == c
            {
                cubic = true;
                if !cubes.contains(&a) {
                    cubes.push(a);
                }
            }
        }
        if cubic {
            for key in p.0.keys() {
                if let [x] = **key
                    && base[x as usize].is_none()
                {
                    usage[x as usize] += 1;
                }
            }
        }
    }
    (
        cubes.len(),
        (0..usage.len())
            .filter(|&i| usage[i] >= 2)
            .max_by_key(|&i| usage[i]),
    )
}

fn targets(
    rows: &[Source],
    point: &[Option<Value>],
    room: &mut usize,
    work: &Work<'_>,
) -> Option<(Vec<usize>, Vec<Number>)> {
    let mut axes = Vec::new();
    let mut cubes = Vec::new();
    for p in rows {
        if *room < 128 || work.expired() {
            return None;
        }
        let Some((x, q)) = project(p, point, None, room) else {
            continue;
        };
        let &[c, Value::ZERO, Value::ZERO, k] = q.as_slice() else {
            continue;
        };
        let d = c
            .as_rational()?
            .negate()
            .ok()?
            .divide(k.as_rational()?)
            .ok()?;
        if !axes.contains(&x) {
            axes.push(x);
            cubes.push(d);
        }
    }
    (axes.len() >= 2).then_some((axes, cubes))
}

impl Search<'_> {
    pub(super) fn cube_points(
        &mut self,
        rows: &[Source],
        base: &[Option<Value>],
        budget: &mut Trials,
        work: &mut Work<'_>,
    ) -> Result<Outcome, Unknown> {
        if self.axes.len() > 8 || rows.len() < 2 || rows.len() > 24 {
            return Ok(Open);
        }
        let (count, parameter) = parameters(rows, base);
        if count < 2 {
            return Ok(Open);
        }
        let samples = [0, 1, -1, 2, -2, 3, -3, 4, 8]
            .into_iter()
            .filter_map(|k| parameter.map(|i| Some((i, Number::integer(k)))));
        for seed in core::iter::once(None).chain(samples) {
            if work.expired() {
                return Err(Unknown::Deadline);
            }
            if budget.remaining == 0 || budget.room < 8192 {
                break;
            }
            let mut point = base.to_vec();
            if let Some((x, c)) = seed {
                if self.facts.bounds.iter().any(|a| {
                    let &[(i, k)] = a.row.as_ref() else {
                        return false;
                    };
                    x == i as usize && k.times(c).is_ok_and(|v| !a.accepts(v.cmp(&a.bound)))
                }) {
                    continue;
                }
                point[x] = Some(Value::rational(c));
                if linear(rows, &mut point, None, &mut budget.room, work).is_none() {
                    continue;
                }
            }
            let Some((axes, qs)) = targets(rows, &point, &mut budget.room, work) else {
                continue;
            };
            let Some((field, values)) = Root::cube_roots(&qs, &mut budget.room, || work.expired())
            else {
                continue;
            };
            for (i, v) in axes.into_iter().zip(values) {
                point[i] = Some(v);
            }
            if let Some(f) = field {
                if let Sat(m) = self.complete(&f, point, rows, budget, work)? {
                    return Ok(Sat(m));
                }
            } else if linear(rows, &mut point, None, &mut budget.room, work).is_some() {
                budget.remaining -= 1;
                budget.charge(work)?;
                let xs: Vec<_> = point
                    .iter()
                    .map(|v| v.and_then(Value::as_rational).map(Scalar::rational))
                    .collect();
                if let Sat(m) = self.validate(&xs, None, work)? {
                    return Ok(Sat(m));
                }
            }
        }
        Ok(Open)
    }
}
