//! Try a small integer value for each shared offset in a system of
//! guarded shifts. The remaining comparisons are differences. Unit
//! sums can use private Boolean columns. Neither restriction is complete:
//! only a checked witness can leave this private trial.
use super::{Atom, Bound, Edge, Expr, Number, Unknown, Work, boolean, choices};
use crate::prove::{
    Model,
    sat::{self, Lit},
};

type Point = (Vec<Number>, Model);

struct Plan {
    fixed: Vec<i128>,
    binary: Vec<bool>,
}

impl Plan {
    fn new(active: &[(&Atom, Expr)], n: usize, work: &mut Work<'_>) -> Option<Self> {
        work.charge(n * 3 + active.len()).ok()?;
        let mut count = vec![0usize; n];
        let mut binary = vec![false; n];
        let mut shifts = Vec::new();
        let mut compound = 0;
        for &(a, _) in active {
            if a.row.len() < 3 {
                continue;
            }
            if a.row.len() > 16 {
                return None;
            }
            work.charge(a.row.len()).ok()?;
            if a.row.iter().all(|&(_, c)| c == Number::ONE) {
                for &(x, _) in &*a.row {
                    binary[x as usize] = true;
                }
                continue;
            }
            // Besides a + x <= y this covers a + x <= b + y.
            // From each pair of same-sign columns keep the less
            // common column free, guessing the other one.
            if a.row.len() > 4
                || !a
                    .row
                    .iter()
                    .all(|&(_, c)| c == Number::ONE || c == Number::MINUS_ONE)
            {
                return None;
            }
            for sign in [Number::ONE, Number::MINUS_ONE] {
                let mut cols = a
                    .row
                    .iter()
                    .filter(|&&(_, c)| c == sign)
                    .map(|&(x, _)| x as usize);
                let x = cols.next()?;
                if let Some(y) = cols.next() {
                    if cols.next().is_some() {
                        return None;
                    }
                    count[x] += 1;
                    count[y] += 1;
                    shifts.push((x, y));
                }
            }
            compound += 1;
        }
        if compound < 16 {
            return None;
        }
        work.charge(shifts.len()).ok()?;
        let mut fixed = vec![0; n];
        for (x, y) in shifts {
            let z = if count[x] > count[y] { x } else { y };
            if count[z] < 4 || binary[z] {
                return None;
            }
            fixed[z] = 1;
        }
        if fixed.iter().filter(|&&v| v > 0).count() > 8 {
            return None;
        }
        Some(Self { fixed, binary })
    }

    /// Use the root comparisons between offsets to seed ordered
    /// integer ranks. This is just an initial guess.
    fn ranks(
        &mut self,
        units: &[Lit],
        enc: &boolean::Encoding,
        active: &[(&Atom, Expr)],
        work: &mut Work<'_>,
    ) -> Option<()> {
        let mut edges = Vec::new();
        work.charge(units.len()).ok()?;
        for l in units {
            let Some((i, neg)) = enc.bounds[l.0 as usize] else {
                continue;
            };
            let a = active[i].0;
            if a.bound != Number::ZERO {
                continue;
            }
            let [(x, Number::ONE), (y, Number::MINUS_ONE)] = *a.row else {
                continue;
            };
            let (mut x, mut y) = (x as usize, y as usize);
            if self.fixed[x] == 0 || self.fixed[y] == 0 {
                continue;
            }
            if a.lower ^ neg {
                std::mem::swap(&mut x, &mut y);
            }
            edges.push((x, y, i128::from(a.strict ^ neg)));
        }
        for _ in 0..8 {
            work.charge(edges.len()).ok()?;
            let mut changed = false;
            for &(x, y, delta) in &edges {
                let v = self.fixed[x] + delta;
                if v > self.fixed[y] {
                    self.fixed[y] = v;
                    changed = true;
                }
            }
            if !changed {
                return Some(());
            }
        }
        None
    }

    fn edge(&self, a: &Atom, scale: i128) -> Option<Edge> {
        let mut from = 0;
        let mut to = 0;
        let mut bound = a.bound;
        for &(x, c) in &*a.row {
            let k = self.fixed[x as usize];
            if k != 0 {
                bound = bound.add_product(c, Number::integer(-k)).ok()?;
            } else if c == Number::ONE && to == 0 {
                to = x;
            } else if c == Number::MINUS_ONE && from == 0 {
                from = x;
            } else {
                return None;
            }
        }
        if a.lower {
            std::mem::swap(&mut from, &mut to);
            bound = bound.negate().ok()?;
        }
        if scale % bound.den != 0 {
            return None;
        }
        Bound {
            from,
            to,
            bound,
            strict: a.strict,
        }
        .scaled(scale)
        .ok()
    }
}

// Encode only small unit sums. An unrecognized threshold abandons
// the attempt, without changing the original encoding.
fn count(sat: &mut sat::Solver, l: Lit, a: &Atom, neg: bool, vars: &[Option<Lit>]) -> Option<()> {
    if a.row.len() > 16 {
        return None;
    }
    let mut group = Vec::with_capacity(a.row.len());
    for &(x, k) in &*a.row {
        if k != Number::ONE {
            return None;
        }
        group.push(vars[x as usize]?);
    }
    let accepts = |k| a.accepts(Number::integer(k).cmp(&a.bound)) ^ neg;
    let low = accepts(0);
    if accepts(group.len() as i128) == low {
        if !low {
            sat.add_clause(&[!l]);
        }
    } else if accepts(1) != low {
        if low {
            for x in group {
                sat.add_clause(&[!l, !x]);
            }
        } else {
            group.push(!l);
            sat.add_clause(&group);
        }
    } else if accepts(2) != low {
        for (i, &x) in group.iter().enumerate() {
            if low {
                for &y in &group[..i] {
                    sat.add_clause(&[!l, !x, !y]);
                }
            } else {
                let mut clause = group.clone();
                clause[i] = !l;
                sat.add_clause(&clause);
            }
        }
    } else {
        return None;
    }
    Some(())
}

fn trial(
    enc: &boolean::Encoding,
    active: &[(&Atom, Expr)],
    n: usize,
    work: &mut Work<'_>,
    cap: usize,
    conflicts: u64,
) -> Option<Point> {
    let mut plan = Plan::new(active, n, work)?;
    let size = enc.sat.num_vars() as usize;
    if enc.bounds.len() != 2 * size || size + plan.binary.iter().filter(|&&b| b).count() > cap {
        return None;
    }
    let clauses = enc.sat.num_clauses();
    if clauses > 131_072 {
        return None;
    }
    work.charge(size * 4 + clauses * 2).ok()?;
    let mut sat = enc.sat.clone();
    let start = sat.propagations;
    let root_cap = work.limit.saturating_sub(work.propagations).min(100_000);
    let units = sat
        .root_units(start.saturating_add(root_cap))
        .map(<[Lit]>::to_vec);
    work.charge((sat.propagations - start) as usize).ok()?;
    plan.ranks(&units?, enc, active, work)?;
    work.charge(active.len()).ok()?;
    // Integer offset guesses leave the original common denominator
    // sufficient. One extra grid step can implement each strict edge.
    let mut denominator = 1i128;
    for &(a, _) in active {
        let d = a.bound.den;
        denominator = denominator.checked_mul(d / super::gcd(denominator, d))?;
    }
    let scale = denominator.checked_mul(n as i128 + 1)?;
    let flags: Vec<_> = plan
        .binary
        .iter()
        .map(|&b| b.then(|| Lit::pos(sat.new_var())))
        .collect();
    let mut edges = vec![None; 2 * sat.num_vars() as usize];
    // Quadratic clauses per small sum still require a combined cap.
    let mut count_room = 131_072usize;
    for (j, pair) in enc.bounds.iter().enumerate() {
        let Some((i, neg)) = *pair else {
            continue;
        };
        let a = active[i].0;
        let l = Lit(j as u32);
        work.charge(a.row.len() + 1).ok()?;
        if a.row.iter().any(|&(x, _)| plan.binary[x as usize]) {
            let cost = a.row.len() * a.row.len() + 1;
            count_room = count_room.checked_sub(cost)?;
            work.charge(cost).ok()?;
            count(&mut sat, l, a, neg, &flags)?;
        } else {
            let e = plan.edge(a, scale)?;
            let e = if neg { e.opposite() } else { e };
            if e.from == e.to {
                if e.bound < 0 {
                    sat.add_clause(&[!l]);
                }
            } else {
                edges[j] = Some(e);
            }
        }
    }
    let (point, bits) = choices::incremental::candidate(&mut sat, &edges, n, work, conflicts)?;
    work.charge(n + enc.bounds.len()).ok()?;
    let mut values = Vec::with_capacity(n);
    for (i, v) in point.into_iter().enumerate() {
        values.push(if let Some(p) = flags[i] {
            Number::integer(i128::from(bits[p.var() as usize]))
        } else if plan.fixed[i] != 0 {
            Number::integer(plan.fixed[i])
        } else {
            Number::new(v, scale)
        });
    }
    // Replay every active polarity against its original rational row.
    // The full assertion DAG is checked again by arithmetic_decision.
    for (j, pair) in enc.bounds.iter().enumerate() {
        if let Some((i, neg)) = *pair
            && bits[j / 2] == (j % 2 == 0)
        {
            let a = active[i].0;
            work.charge(a.row.len()).ok()?;
            if a.holds(&values).ok()? == neg {
                return None;
            }
        }
    }
    Some((values, boolean::model(&enc.symbols, &bits)))
}

/// Spend at most one sixteenth of the remaining conflict and propagation
/// budgets. A failed trial discards all local clauses and suggestions.
pub(in super::super) fn attempt(
    enc: &boolean::Encoding,
    active: &[(&Atom, Expr)],
    n: usize,
    work: &mut Work<'_>,
    cap: usize,
    max_conflicts: u64,
) -> Result<Option<Point>, Unknown> {
    let remaining = work.limit.saturating_sub(work.propagations);
    let room = max_conflicts.saturating_sub(work.conflicts);
    if !(32..=2048).contains(&n)
        || !(96..=8192).contains(&active.len())
        || enc.sat.num_vars() > 32768
        || remaining < 8_000_000
        || room < 4096
    {
        return Ok(None);
    }
    let mut local = Work::new((remaining / 16).min(4_000_000), work.deadline);
    let result = trial(enc, active, n, &mut local, cap, (room / 16).min(2048));
    work.charge(local.propagations as usize)?;
    work.conflicts = work.conflicts.saturating_add(local.conflicts);
    if work.expired() {
        return Err(Unknown::Deadline);
    }
    Ok(result)
}

#[cfg(test)]
#[path = "offset_tests.rs"]
mod tests;
