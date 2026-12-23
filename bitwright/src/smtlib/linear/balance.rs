//! Model search on the control columns of a real affine table.
//! Projection and local search only propose Boolean assignments.
//! Every accepted point passes the original linear rows exactly.

use super::{
    Atom, Number, Work,
    allocation::{Range, ranges},
};
use std::rc::Rc;

// A row sum(c_i*b_i) >= rhs, maintained as deficit rhs - sum.
// Bounds on the weights and on width keep the squared score in i64.
struct Target {
    deficit: i32,
    weights: Vec<i32>,
}

fn project(a: &Atom, bounds: &[Range], width: usize) -> Option<Target> {
    let sign = |x: Number| if a.lower { Some(x) } else { x.negate().ok() };
    let mut rhs = sign(a.bound)?;
    let mut weights = vec![0; width];
    let mut used = 0;
    for &(id, k) in &*a.row {
        let j = id as usize;
        let c = sign(k)?;
        if let Some(b) = bounds.get(j) {
            rhs = rhs.add_product(c.negate().ok()?, b.max_at(c)?).ok()?;
        } else {
            if c.den != 1 || c.num.unsigned_abs() > 8192 {
                return None;
            }
            weights[j - bounds.len()] = c.num as i32;
            used += 1;
        }
    }
    if used == 0 || rhs.den != 1 || rhs.num.unsigned_abs() > 1_000_000 {
        return None;
    }
    Some(Target {
        deficit: rhs.num as i32 + i32::from(a.strict),
        weights,
    })
}

// Keep a short tabu period to avoid immediately undoing the last move.
// A failed search is inconclusive, including a zero score when a missing
// or projected-away row is incompatible with the proposed assignment.
fn search(width: usize, rows: &mut [Target], work: &mut Work<'_>) -> Option<Vec<bool>> {
    if rows.is_empty() {
        return None;
    }
    let mut values = vec![false; width];
    let mut block = vec![0; width];
    let mut random = 123_u64;
    let mut weights = vec![1i64; rows.len()];
    let mut last = 0;
    let mut floor = i64::MAX;
    let mut next = |n: usize| {
        random ^= random << 13;
        random ^= random >> 7;
        random ^= random << 17;
        (random as usize) % n
    };
    for step in 0..4096 {
        work.charge((width + 2) * rows.len()).ok()?;
        if rows.iter().all(|r| r.deficit <= 0) {
            return Some(values);
        }
        if step > last + 120 {
            weights[next(rows.len())] += 1;
            last = step;
            floor = i64::MAX;
        }
        let mut best = (i64::MAX, width);
        for j in 0..width {
            if block[j] > step {
                continue;
            }
            let sign = if values[j] { -1 } else { 1 };
            let mut score = 0_i64;
            // At most 128 columns, 128 rows, weights <= 8192,
            // rhs <= 1,000,001 and at most 34 weight increases.
            for (r, w) in rows.iter().zip(&weights) {
                let loss = i64::from((r.deficit - sign * r.weights[j]).max(0));
                score += loss * loss * w;
                if score >= best.0 {
                    break;
                }
            }
            if score < best.0 {
                best = (score, j);
            }
        }
        let (score, j) = best;
        if j == width {
            block.fill(0);
            continue;
        }
        if score < floor {
            floor = score;
            last = step;
        }
        let sign = if values[j] { -1 } else { 1 };
        values[j] = !values[j];
        for r in &mut *rows {
            r.deficit -= sign * r.weights[j];
        }
        block[j] = step + 3 + next(8);
        if step % 1000 == 999 {
            weights.fill(1);
        }
    }
    None
}

fn specialize(a: &Atom, n: usize, values: &[bool]) -> Option<Atom> {
    let mut row = Vec::new();
    let mut bound = a.bound;
    for &(id, c) in &*a.row {
        let j = id as usize;
        if j < n {
            row.push((id, c));
        } else if values[j - n] {
            bound = bound.plus(c.negate().ok()?).ok()?;
        }
    }
    Some(Atom {
        row: Rc::from(row),
        bound,
        ..a.clone()
    })
}

pub(super) fn point(
    n: usize,
    width: usize,
    rows: &[Atom],
    work: &mut Work<'_>,
) -> Option<Vec<Number>> {
    if !(4..=128).contains(&width) || rows.len() > 512 || n > 2048 {
        return None;
    }
    let bounds = ranges(n, rows, work)?;
    let mut targets = Vec::new();
    for a in rows {
        work.charge(width + a.row.len()).ok()?;
        if let Some(t) = project(a, &bounds, width) {
            if targets.len() >= 128 {
                return None;
            }
            targets.push(t);
        }
    }
    let bits = search(width, &mut targets, work)?;
    let mut residual = Vec::new();
    for a in rows {
        work.charge(1 + a.row.len()).ok()?;
        let t = specialize(a, n, &bits)?;
        if t.row.is_empty() {
            if !t.holds(&[]).ok()? {
                return None;
            }
        } else {
            residual.push(t);
        }
    }
    let mut values = super::super::real_point(n, &residual, work)?;
    values.extend(bits.into_iter().map(|b| Number::integer(i128::from(b))));
    for a in rows {
        work.charge(1 + a.row.len()).ok()?;
        if !a.holds(&values).ok()? {
            return None;
        }
    }
    Some(values)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_zero_score_alone_is_not_a_witness() {
        let mut rows = vec![Atom {
            row: (1..=4).map(|id| (id, Number::ONE)).collect(),
            bound: Number::integer(2),
            lower: true,
            strict: false,
        }];
        rows.push(Atom {
            lower: false,
            ..rows[0].clone()
        });
        let run = |rows: &[Atom]| point(1, 4, rows, &mut Work::new(100_000, None));
        let p = run(&rows).unwrap();
        assert_eq!(p[1..].iter().filter(|&&b| b == Number::ONE).count(), 2);
        // This extra row cannot enter the small integral scoring table.
        // Its exact strict bound must still invalidate the proposal.
        rows.push(Atom {
            bound: Number::integer(3).divide(Number::integer(2)).unwrap(),
            lower: false,
            strict: true,
            ..rows[0].clone()
        });
        assert!(run(&rows).is_none());
    }
}
