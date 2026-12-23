//! Factor finite integer choices connected by shared linear bounds.
//!
//! Removing the shared rows splits the formula into components. Compile
//! each component to a layered graph, one layer per shared row. A path
//! satisfies *all* its local clauses. Its arc costs are its contributions
//! to the corresponding rows. Pick one path per graph subject to the
//! original bounds. All extraction, storage and search limits mean
//! "try the general solver", never an infeasibility result.

use super::{Atom, Context, Expr, HashMap, Number, Unknown, Work, integers::Outcome};
use crate::hash::IdMap;

#[path = "aggregate.rs"]
mod aggregate;
#[path = "layout.rs"]
mod layout;
#[path = "paths.rs"]
mod paths;

#[derive(Clone)]
struct Test {
    atom: Atom,
    equality: bool,
}

// Disjunction of conjunctions. The outermost conjunction of the
// input is implicit in the list of clauses.
type Clause = Vec<Vec<Test>>;

fn terms(a: &Atom) -> impl Iterator<Item = (usize, i128)> + '_ {
    a.row.iter().map(|&(v, c)| (v as usize, c.num))
}

fn variables(c: &Clause) -> impl Iterator<Item = usize> + '_ {
    c.iter().flatten().flat_map(|t| terms(&t.atom).map(|p| p.0))
}

/// Fold matching lower and upper bounds only *within* a conjunction.
fn merge(atoms: Vec<Atom>) -> Vec<Test> {
    let mut index = HashMap::new();
    let mut out: Vec<Test> = Vec::new();
    for a in atoms {
        let i = *index.entry((a.row.clone(), a.bound)).or_insert(out.len());
        if let Some(t) = out.get_mut(i) {
            t.equality |= t.atom.lower != a.lower;
        } else {
            out.push(Test {
                atom: a,
                equality: false,
            });
        }
    }
    out
}

fn clauses(
    cx: &Context,
    ps: &[Expr],
    active: &[(&Atom, Expr)],
    cap: usize,
    work: &mut Work<'_>,
) -> Option<Vec<Clause>> {
    let ids: IdMap<_, _> = active.iter().map(|&(a, v)| (v.index(), a)).collect();
    let mut left = cap.min(150_000);
    let mut units = Vec::new();
    let mut clauses = Vec::new();
    let roots = ps.iter().map(|x| (x.index(), true)).collect();
    for root in super::flatten(cx, roots, true, &mut left, work)? {
        let branches = super::flatten(cx, vec![root], false, &mut left, work)?;
        if branches.len() > 32 {
            return None;
        }
        let unit = branches.len() == 1;
        let mut clause = Vec::new();
        for b in branches {
            let mut tests = Vec::new();
            for (id, pos) in super::flatten(cx, vec![b], true, &mut left, work)? {
                let &a = ids.get(&id)?;
                left = left.checked_sub(a.row.len())?;
                work.charge(a.row.len()).ok()?;
                if a.strict
                    || a.row.is_empty()
                    || a.bound.den != 1
                    || a.row.iter().any(|&(_, c)| c.den != 1)
                {
                    return None;
                }
                tests.push(if pos {
                    a.clone()
                } else {
                    a.opposite(false).ok()?
                });
            }
            if tests.len() == 1 && unit {
                units.extend(tests);
            } else {
                clause.push(merge(tests));
            }
        }
        if !clause.is_empty() {
            clauses.push(clause);
        }
    }
    clauses.extend(merge(units).into_iter().map(|t| vec![vec![t]]));
    Some(clauses)
}

struct Problem {
    rows: Vec<Atom>,
    groups: Vec<Vec<Clause>>,
}

/// A disjunction is indivisible, even when its branches involve
/// disjoint sets of variables. Group singleton columns together to
/// avoid a separate graph for each constant.
fn partition(clauses: Vec<Clause>, n: usize, work: &mut Work<'_>) -> Option<Problem> {
    let mut rows = Vec::new();
    let mut local = Vec::new();
    let mut adjacent = vec![Vec::new(); n];
    for c in clauses {
        if c.len() == 1 && c[0].len() == 1 {
            let t = &c[0][0];
            if !t.equality && t.atom.row.len() >= 4 {
                rows.push(t.atom.clone());
                continue;
            }
        }
        let start = variables(&c).next()?;
        for v in variables(&c) {
            if v != start {
                adjacent[start].push(v);
                adjacent[v].push(start);
            }
        }
        local.push(c);
    }
    if !(2..=64).contains(&rows.len()) {
        return None;
    }
    rows.sort_by_key(|a| a.row[0].0);
    let mut component = vec![0; n];
    let mut groups = vec![vec![]];
    let mut stack = Vec::new();
    for v in 1..n {
        if component[v] != 0 || adjacent[v].is_empty() {
            continue;
        }
        if groups.len() >= 24 {
            return None;
        }
        let k = groups.len();
        groups.push(vec![]);
        stack.push(v);
        component[v] = k;
        while let Some(u) = stack.pop() {
            work.charge(adjacent[u].len()).ok()?;
            for &w in &adjacent[u] {
                if component[w] == 0 {
                    component[w] = k;
                    stack.push(w);
                }
            }
        }
    }
    for c in local {
        let k = component[variables(&c).next()?];
        groups[k].push(c);
    }
    groups.retain(|g| !g.is_empty());
    (groups.len() >= 2).then_some(Problem { rows, groups })
}

fn run(
    clauses: Vec<Clause>,
    n: usize,
    cap: usize,
    max_conflicts: u64,
    work: &mut Work<'_>,
) -> Option<Outcome> {
    let Problem { rows, groups } = partition(clauses, n, work)?;
    if aggregate::infeasible(&rows, &groups, n, work) == Some(true) {
        return Some(Outcome::Infeasible);
    }
    let mut used = vec![false; n];
    let mut plans = Vec::new();
    for group in groups {
        plans.push(layout::compile(group, &rows, &mut used, work)?);
    }
    // A column occurring only in a shared row has no definition.
    if rows.iter().any(|a| terms(a).any(|(v, _)| !used[v])) {
        return None;
    }
    let limits = rows
        .iter()
        .map(|a| {
            if a.lower {
                a.bound.num.checked_neg()
            } else {
                Some(a.bound.num)
            }
        })
        .collect::<Option<Vec<_>>>()?;
    for ordered in [true, false] {
        if let Some(values) = paths::trial(&plans, &limits, n, ordered, work) {
            return Some(Outcome::Point(
                values.into_iter().map(Number::integer).collect(),
            ));
        }
    }
    let mut graphs = Vec::new();
    let mut storage = cap.min(500_000);
    for plan in &plans {
        let graph = paths::build(plan, n, &mut storage, work)?;
        if graph[0][0].floor.is_none() {
            return Some(Outcome::Infeasible);
        }
        graphs.push(graph);
    }
    let Some(witness) = paths::join(&graphs, &limits, storage, max_conflicts, work)? else {
        return Some(Outcome::Infeasible);
    };
    let mut values = vec![0; n];
    for (j, plan) in plans.iter().enumerate() {
        for (t, layer) in plan.iter().enumerate() {
            layer.apply(witness[t][j], &mut values, work)??;
        }
    }
    Some(Outcome::Point(
        values.into_iter().map(Number::integer).collect(),
    ))
}

pub(super) fn attempt(
    cx: &Context,
    ps: &[Expr],
    active: &[(&Atom, Expr)],
    n: usize,
    work: &mut Work<'_>,
    cap: usize,
    max_conflicts: u64,
) -> Result<Outcome, Unknown> {
    if n > 2048
        || n > cap
        || active.len() > cap.min(8192)
        || ps.len() > cap.min(8192)
        || active
            .iter()
            .filter(|(a, _)| a.row.len() >= 4)
            .take(2)
            .count()
            < 2
        || work.conflicts >= max_conflicts
    {
        return Ok(Outcome::Open);
    }
    let mut trial = Work::new(
        work.limit.saturating_sub(work.propagations).min(8_000_000),
        work.deadline,
    );
    trial.conflicts = work.conflicts;
    let answer = clauses(cx, ps, active, cap, &mut trial)
        .and_then(|cs| run(cs, n, cap, max_conflicts, &mut trial));
    work.charge(trial.propagations as usize)?;
    work.conflicts = trial.conflicts;
    if work.expired() {
        return Err(Unknown::Deadline);
    }
    Ok(answer.unwrap_or(Outcome::Open))
}

#[cfg(test)]
#[path = "layer_tests.rs"]
mod tests;
