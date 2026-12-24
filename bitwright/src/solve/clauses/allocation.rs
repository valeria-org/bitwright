//! Recognize a bipartite allocation problem in Boolean clauses.
//!
//! Each positive clause needs a choice. Each variable belongs to at most
//! one such clause, so any solution can keep just one choice per clause.
//! A negative binary clause forbids a pair. Ignore pairs in one row and
//! variables outside all rows, which can be set false. If the remaining
//! conflict graph is a disjoint union of cliques, each clique is one
//! resource, and a solution exists exactly when a matching covers the rows.
//! For overlapping exclusions we can still try to construct a checked
//! witness. Failure there has no bearing on satisfiability.

mod packing;

use crate::engine::budget::{Counter, Meter};
use crate::prove::sat::{Answer, Limits, Solver};

const NONE: usize = usize::MAX;

pub(super) fn trial(sat: &Solver, meter: &mut Meter<'_>, limits: Limits) -> Option<Answer> {
    let n = sat.num_vars() as usize;
    if !(4..=1 << 17).contains(&n) {
        return None;
    }
    let clauses = sat.unassigned_clauses()?;
    meter.charge(Counter::PassWork, n as u64).ok()?;
    let mut row = vec![NONE; n];
    let mut rows = Vec::new();
    for clause in clauses.clone() {
        meter.charge(Counter::PassWork, clause.len() as u64).ok()?;
        if clause.len() == 2 && clause.iter().all(|l| l.is_neg()) {
            continue;
        }
        let mut choices = Vec::with_capacity(clause.len());
        for l in clause.iter() {
            let v = l.var() as usize;
            if l.is_neg() || row[v] != NONE {
                return None;
            }
            row[v] = rows.len();
            choices.push(v);
        }
        rows.push(choices);
    }
    if rows.len() < 2 {
        return None;
    }
    let mut graph = vec![Vec::new(); n];
    for clause in clauses {
        meter.charge(Counter::PassWork, 1).ok()?;
        if let [a, b] = &*clause
            && a.is_neg()
        {
            let (a, b) = (a.var() as usize, b.var() as usize);
            if row[a] != NONE && row[b] != NONE && row[a] != row[b] {
                graph[a].push(b);
                graph[b].push(a);
            }
        }
    }

    let mut group = vec![NONE; n];
    let mut count = 0;
    let mut pending = Vec::new();
    for &start in rows.iter().flatten() {
        if group[start] != NONE {
            continue;
        }
        pending.push(start);
        group[start] = count;
        let mut size = 0;
        let mut degree = NONE;
        while let Some(v) = pending.pop() {
            let neighbours = &mut graph[v];
            meter
                .charge(Counter::PassWork, 1 + neighbours.len() as u64)
                .ok()?;
            neighbours.sort_unstable();
            neighbours.dedup();
            size += 1;
            degree = degree.min(neighbours.len());
            for &u in neighbours.iter() {
                if group[u] == NONE {
                    pending.push(u);
                    group[u] = count;
                }
            }
        }
        // Connectivity does not imply mutual exclusion. Even one missing
        // edge invalidates this reduction, regardless of repeated clauses.
        if degree != size - 1 {
            return packing::witness(sat, &row, &rows, &graph, start, limits, meter)
                .map(Answer::Sat);
        }
        count += 1;
    }
    cover(&rows, &group, count, meter)
}

/// Extend a matching by one row at a time. Search alternating paths
/// iteratively, so a long chain of forced moves never grows the stack.
/// On failure all resources reachable from this row are already assigned
/// to the other reachable rows, leaving one row too many.
fn cover(
    rows: &[Vec<usize>],
    group: &[usize],
    count: usize,
    meter: &mut Meter<'_>,
) -> Option<Answer> {
    if rows.len() > count {
        return Some(Answer::Unsat);
    }
    let mut owner = vec![NONE; count];
    let mut choice = vec![NONE; rows.len()];
    let mut parent = vec![NONE; rows.len()];
    let mut via = vec![NONE; rows.len()];
    let mut seen = vec![NONE; count];
    let mut queue = Vec::new();
    for start in 0..rows.len() {
        queue.clear();
        queue.push(start);
        let mut i = 0;
        'search: loop {
            let Some(&r) = queue.get(i) else {
                return Some(Answer::Unsat);
            };
            i += 1;
            meter
                .charge(Counter::PassWork, 1 + rows[r].len() as u64)
                .ok()?;
            for &v in &rows[r] {
                let resource = group[v];
                if seen[resource] == start {
                    continue;
                }
                seen[resource] = start;
                let other = owner[resource];
                if other == NONE {
                    let (mut r, mut v) = (r, v);
                    loop {
                        choice[r] = v;
                        owner[group[v]] = r;
                        if r == start {
                            break 'search;
                        }
                        (r, v) = (parent[r], via[r]);
                    }
                }
                parent[other] = r;
                via[other] = v;
                queue.push(other);
            }
        }
    }
    let mut values = vec![false; group.len()];
    for v in choice {
        values[v] = true;
    }
    Some(Answer::Sat(values))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{engine::Budget, prove::sat::Lit, testutil::Rng};

    fn instance() -> Solver {
        let mut s = Solver::new();
        for _ in 0..8 {
            s.new_var();
        }
        for r in 0..4 {
            s.add_clause(&[Lit::pos(2 * r), Lit::pos(2 * r + 1)]);
        }
        s
    }

    #[test]
    fn exact_against_truth_tables_including_sparse_choices() {
        let mut rng = Rng(0xa110ca7e);
        let mut decisions = [0; 2];
        for _ in 0..1024 {
            let mut s = instance();
            let resources = 2 + rng.below(5);
            let mut option = [0; 8];
            for pair in option.as_chunks_mut::<2>().0 {
                pair[0] = rng.below(resources);
                pair[1] = (pair[0] + 1 + rng.below(resources - 1)) % resources;
            }
            for i in 0..8 {
                for j in 0..i {
                    if option[i] == option[j] || (i / 2 == j / 2 && rng.chance(1, 2)) {
                        let edge = [Lit::neg(i as u32), Lit::neg(j as u32)];
                        s.add_clause(&edge);
                        if rng.chance(1, 4) {
                            s.add_clause(&edge);
                        }
                    }
                }
            }
            let valid = |m: &[bool]| {
                s.unassigned_clauses()
                    .unwrap()
                    .all(|c| c.iter().any(|l| m[l.var() as usize] != l.is_neg()))
            };
            let possible = (0..256).any(|x| {
                let v: [bool; 8] = core::array::from_fn(|i| x & (1 << i) != 0);
                valid(&v)
            });
            let mut meter = Meter::new(Budget::UNLIMITED, None);
            match trial(&s, &mut meter, Limits::conflicts(1000)).unwrap() {
                Answer::Sat(m) => {
                    assert!(possible && valid(&m));
                    decisions[1] += 1;
                }
                Answer::Unsat => {
                    assert!(!possible);
                    decisions[0] += 1;
                }
                Answer::Unknown => panic!(),
            }
        }
        assert!(decisions.into_iter().all(|n| n >= 100));
    }

    #[test]
    fn do_not_confuse_connected_components_with_cliques_or_drop_units() {
        let mut s = instance();
        let try_it = |s: &Solver| {
            trial(
                s,
                &mut Meter::new(Budget::UNLIMITED, None),
                Limits::conflicts(1000),
            )
        };
        assert!(
            trial(
                &s,
                &mut Meter::new(Budget::ZERO, None),
                Limits::conflicts(1000)
            )
            .is_none()
        );
        for v in [2, 4, 2, 4] {
            s.add_clause(&[Lit::neg(0), Lit::neg(v)]);
        }
        assert!(try_it(&s).is_none());
        s.add_clause(&[Lit::neg(2), Lit::neg(4)]);
        assert!(matches!(try_it(&s), Some(Answer::Sat(_))));
        s.add_clause(&[Lit::neg(1)]);
        assert!(try_it(&s).is_none());
        let mut s = instance();
        s.add_clause(&[Lit::pos(0), Lit::pos(3)]);
        assert!(try_it(&s).is_none());
        let mut s = instance();
        s.add_clause(&[Lit::pos(0), Lit::neg(3)]);
        assert!(try_it(&s).is_none());
    }

    fn joint_resources() -> Solver {
        // Each row chooses a side. On each side, every choice in the first
        // half excludes every choice in the second half.
        let mut sat = Solver::new();
        for _ in 0..12 {
            sat.new_var();
        }
        for r in 0..6 {
            sat.add_clause(&[Lit::pos(2 * r), Lit::pos(2 * r + 1)]);
        }
        for side in 0..2 {
            for i in 0..3 {
                for j in 3..6 {
                    let edge = [Lit::neg(2 * i + side), Lit::neg(2 * j + side)];
                    sat.add_clause(&edge);
                    sat.add_clause(&edge);
                }
            }
        }
        sat
    }

    #[test]
    fn compatible_resource_choices_are_witnesses_only() {
        let mut sat = joint_resources();
        let try_it = |s: &Solver| {
            trial(
                s,
                &mut Meter::new(Budget::default(), None),
                Limits::conflicts(1000),
            )
        };
        let Some(Answer::Sat(values)) = try_it(&sat) else {
            panic!()
        };
        assert!(
            sat.unassigned_clauses()
                .unwrap()
                .all(|c| { c.iter().any(|l| values[l.var() as usize] != l.is_neg()) })
        );
        // Neither the tentative cover nor a failed cover fixes a value.
        let v = values.iter().position(|&b| b).unwrap() as u32;
        let mut forced = sat.clone();
        forced.add_clause(&[Lit::neg(v)]);
        assert!(try_it(&forced).is_none());
        assert!(matches!(forced.solve(100), Answer::Sat(_)));
        sat.add_clause(&[Lit::neg(0), Lit::neg(2)]);
        sat.add_clause(&[Lit::neg(1), Lit::neg(3)]);
        assert!(try_it(&sat).is_none());
        assert_eq!(sat.solve(100), Answer::Unsat);
    }

    #[test]
    fn partial_covers_must_fall_through_on_limits_and_deadlines() {
        use crate::engine::{Clock, Deadline};
        use core::cell::Cell;

        struct Ticks(Cell<u64>);
        impl Clock for Ticks {
            fn now_ticks(&self) -> u64 {
                self.0.set(self.0.get() + 1);
                self.0.get()
            }
        }
        let sat = joint_resources();
        let limits = Limits::conflicts(1000);
        let mut full = Meter::new(Budget::UNLIMITED, None);
        assert!(matches!(
            trial(&sat, &mut full, limits),
            Some(Answer::Sat(_))
        ));
        let cap = full.spent.pass_work;
        let mut low = Meter::new(Budget::UNLIMITED.with_pass_work(cap - 1), None);
        assert!(trial(&sat, &mut low, limits).is_none());
        assert!(low.spent.pass_work < cap);
        for small in [
            Limits::conflicts(1),
            Limits {
                conflicts: u64::MAX,
                propagations: 1,
            },
        ] {
            assert!(trial(&sat, &mut Meter::new(Budget::UNLIMITED, None), small).is_none());
        }
        let ticks = Ticks(Cell::new(0));
        let run = |at| {
            ticks.0.set(0);
            let d = Deadline::new(&ticks, at).with_check_every(1);
            let mut meter = Meter::new(Budget::UNLIMITED, Some(d));
            (trial(&sat, &mut meter, limits), meter.deadline_passed())
        };
        assert!(matches!(run(u64::MAX), (Some(Answer::Sat(_)), false)));
        let last = ticks.0.get();
        for at in [1, last / 2, last] {
            assert_eq!(run(at), (None, true));
        }
    }
}
