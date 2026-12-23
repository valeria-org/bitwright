//! Quick checks for conjunctions of unconditional integer bounds.
use super::{Atom, Expr, Number, Work, sat};

#[path = "equations.rs"]
mod equations;
#[path = "fit.rs"]
mod fit;
#[path = "interior.rs"]
mod interior;
#[path = "residual.rs"]
mod residual;
use crate::prove::Unknown;

struct Plane<'a> {
    atom: &'a Atom,
    neg: bool,
    lower: bool,
    rhs: i128,
}

pub(super) enum Outcome {
    Point(Vec<Number>),
    Infeasible,
    Open,
}

/// All rows here are equations implied by a particular SAT assignment.
/// A witness for these rows alone cannot decide the entire problem.
pub(super) fn inconsistent(rows: &[Atom], n: usize, work: &mut Work<'_>) -> Result<bool, Unknown> {
    let planes: Vec<_> = rows
        .iter()
        .flat_map(|atom| {
            [false, true].map(|lower| Plane {
                atom,
                neg: false,
                lower,
                rhs: atom.bound.num,
            })
        })
        .collect();
    Ok(matches!(
        equations::attempt(&planes, n, work)?,
        Outcome::Infeasible
    ))
}

pub(super) fn attempt(
    solver: &mut sat::Solver,
    atoms: &[Option<(usize, bool)>],
    active: &[(&Atom, Expr)],
    n: usize,
    work: &mut Work<'_>,
) -> Result<Outcome, Unknown> {
    if !(2..=192).contains(&n) || active.len() > 8 * n || active.len() < 2 {
        return Ok(Outcome::Open);
    }
    let cost = (active.len() * n * n) as u64;
    let left = work.limit.saturating_sub(work.propagations);
    if cost > left / 8 {
        return Ok(Outcome::Open);
    }
    let Some(units) = solver.root_units(left) else {
        return Ok(Outcome::Open);
    };
    let mut planes = Vec::new();
    for &l in units {
        let Some((i, neg)) = atoms[l.0 as usize] else {
            continue;
        };
        let atom = active[i].0;
        let lower = atom.lower != neg;
        let k = if !neg {
            0
        } else if lower {
            1
        } else {
            -1
        };
        let Some(rhs) = atom.bound.num.checked_add(k) else {
            return Ok(Outcome::Open);
        };
        planes.push(Plane {
            atom,
            neg,
            lower,
            rhs,
        });
    }
    work.charge(solver.propagations as usize)?;
    match equations::attempt(&planes, n, work)? {
        Outcome::Infeasible => return Ok(Outcome::Infeasible),
        Outcome::Point(point) if planes.len() == active.len() => return Ok(Outcome::Point(point)),
        _ => {}
    }
    if planes.len() != active.len() || n < 4 || active.len() > 3 * n || active.len() < 3 {
        return Ok(Outcome::Open);
    }
    if let Some(point) = interior::attempt(&planes, n, work)? {
        return Ok(Outcome::Point(point));
    }
    if let Some(point) = fit::attempt(&planes, n, work)? {
        return Ok(Outcome::Point(point));
    }
    if residual::refutes(planes, n, work)? {
        return Ok(Outcome::Infeasible);
    }
    Ok(Outcome::Open)
}
