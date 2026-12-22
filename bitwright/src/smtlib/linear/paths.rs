//! Merge only states agreeing on all future inputs. A discarded prefix
//! is therefore interchangeable with the retained one. Keep the choice
//! index on each arc to reconstruct the selected model exactly.

use super::super::super::gcd;
use super::{HashMap, Work, layout::Layer};
use std::collections::HashSet;

struct Arc {
    cost: i128,
    dest: usize,
    choice: usize,
}

#[derive(Default)]
pub(super) struct Node {
    arcs: Vec<Arc>,
    /// Minimum total cost over any complete suffix. None means
    /// that no suffix satisfies the local constraints.
    pub(super) floor: Option<i128>,
}

type Graph = Vec<Vec<Node>>;

pub(super) fn build(
    plan: &[Layer],
    n: usize,
    storage: &mut usize,
    work: &mut Work<'_>,
) -> Option<Graph> {
    let mut keys = vec![vec![]];
    let mut values = vec![0; n];
    let mut keep: &[usize] = &[];
    let mut graph = Vec::new();
    for layer in plan {
        let mut next = Vec::new();
        let mut ids = HashMap::new();
        let mut nodes = Vec::new();
        for key in keys {
            for (&v, x) in keep.iter().zip(key) {
                values[v] = x;
            }
            let mut node = Node::default();
            for choice in 0..layer.choices {
                let Some(cost) = layer.apply(choice, &mut values, work)? else {
                    continue;
                };
                work.charge(layer.live.len() + 1).ok()?;
                let key: Vec<i128> = layer.live.iter().map(|&v| values[v]).collect();
                let dest = if let Some(&j) = ids.get(&key) {
                    j
                } else {
                    *storage = storage.checked_sub(key.len() + 1)?;
                    let j = next.len();
                    if j >= 256 {
                        return None;
                    }
                    ids.insert(key.clone(), j);
                    next.push(key);
                    j
                };
                *storage = storage.checked_sub(1)?;
                node.arcs.push(Arc { cost, dest, choice });
            }
            // Only upper bounds remain. To the same future state a
            // cheaper arc dominates, including for negative costs.
            node.arcs
                .sort_unstable_by_key(|a| (a.dest, a.cost, a.choice));
            node.arcs.dedup_by_key(|a| a.dest);
            nodes.push(node);
        }
        graph.push(nodes);
        keys = next;
        keep = &layer.live;
    }
    graph.push(
        keys.iter()
            .map(|_| Node {
                floor: Some(0),
                ..Default::default()
            })
            .collect(),
    );
    for i in (0..plan.len()).rev() {
        let (before, after) = graph.split_at_mut(i + 1);
        for node in &mut before[i] {
            work.charge(node.arcs.len() + 1).ok()?;
            node.arcs.retain(|a| after[0][a.dest].floor.is_some());
            for a in &node.arcs {
                let cost = a.cost.checked_add(after[0][a.dest].floor?)?;
                node.floor = Some(node.floor.map_or(cost, |k| k.min(cost)));
            }
        }
    }
    Some(graph)
}

/// Every reachable sum in a layer is congruent to the sum of the
/// individual maxima modulo the gcd of their cost differences. Round
/// the row limit down to this residue before adding suffix bounds.
fn upper(graphs: &[Graph], limits: &[i128], work: &mut Work<'_>) -> Option<Vec<i128>> {
    let mut bounds = vec![0i128; limits.len() + 1];
    for i in (0..limits.len()).rev() {
        let mut sum = 0i128;
        let mut step = 0;
        for g in graphs {
            let arcs = || g[i].iter().flat_map(|node| &node.arcs);
            let max = arcs().map(|a| a.cost).max()?;
            sum = sum.checked_add(max)?;
            for a in arcs() {
                work.step().ok()?;
                step = gcd(step, max.checked_sub(a.cost)?);
            }
        }
        let mut bound = sum.min(limits[i]);
        if step != 0 {
            let excess = bound.checked_sub(sum)?.rem_euclid(step);
            bound = bound.checked_sub(excess)?;
        }
        bounds[i] = bounds[i + 1].checked_add(bound)?;
    }
    Some(bounds)
}

struct Search<'a> {
    graphs: &'a [Graph],
    limits: &'a [i128],
    upper: Vec<i128>,
    failed: Vec<HashSet<Vec<usize>>>,
    witness: Vec<Vec<usize>>,
    max_conflicts: u64,
    left: usize,
}

impl Search<'_> {
    fn visit(&mut self, i: usize, state: Vec<usize>, work: &mut Work<'_>) -> Option<bool> {
        if i == self.limits.len() {
            return Some(true);
        }
        if self.failed[i].contains(&state) {
            return Some(false);
        }
        let mut count = 1usize;
        let mut floor = 0i128;
        for (g, &s) in self.graphs.iter().zip(&state) {
            let node = &g[i][s];
            floor = floor.checked_add(node.floor?)?;
            count = count.checked_mul(node.arcs.len())?;
        }
        if floor <= self.upper[i] {
            self.left = self.left.checked_sub(count)?;
            let mut candidates = Vec::new();
            for code in 0..count {
                work.charge(self.graphs.len()).ok()?;
                let mut k = code;
                let mut total = 0i128;
                let mut suffix = 0i128;
                for (g, &s) in self.graphs.iter().zip(&state) {
                    let arcs = &g[i][s].arcs;
                    let a = &arcs[k % arcs.len()];
                    k /= arcs.len();
                    total = total.checked_add(a.cost)?;
                    suffix = suffix.checked_add(g[i + 1][a.dest].floor?)?;
                }
                if total <= self.limits[i] && suffix <= self.upper[i + 1] {
                    candidates.push((total, code));
                }
            }
            candidates.sort_unstable();
            for (_, mut k) in candidates.into_iter().rev() {
                work.charge(self.graphs.len()).ok()?;
                let mut dest = Vec::new();
                for (j, (g, &s)) in self.graphs.iter().zip(&state).enumerate() {
                    let arcs = &g[i][s].arcs;
                    let a = &arcs[k % arcs.len()];
                    k /= arcs.len();
                    dest.push(a.dest);
                    self.witness[i][j] = a.choice;
                }
                if self.visit(i + 1, dest, work)? {
                    return Some(true);
                }
            }
        }
        if work.conflicts >= self.max_conflicts {
            return None;
        }
        work.conflicts += 1;
        self.left = self.left.checked_sub(state.len() + 1)?;
        self.failed[i].insert(state);
        Some(false)
    }
}

pub(super) fn join(
    graphs: &[Graph],
    limits: &[i128],
    storage: usize,
    max_conflicts: u64,
    work: &mut Work<'_>,
) -> Option<Option<Vec<Vec<usize>>>> {
    let mut search = Search {
        graphs,
        limits,
        upper: upper(graphs, limits, work)?,
        failed: vec![HashSet::new(); limits.len()],
        witness: vec![vec![0; graphs.len()]; limits.len()],
        max_conflicts,
        left: storage,
    };
    let found = search.visit(0, vec![0; graphs.len()], work)?;
    Some(found.then_some(search.witness))
}

/// First try to exhibit a path using only the current layer. Reserve
/// the minimum contribution of every component before spending slack.
/// This pass can propose a complete model but cannot prove infeasibility.
pub(super) fn trial(
    plans: &[Vec<Layer>],
    limits: &[i128],
    n: usize,
    ordered: bool,
    work: &mut Work<'_>,
) -> Option<Vec<i128>> {
    let mut values = vec![0; n];
    let mut options = vec![Vec::new(); plans.len()];
    let mut order: Vec<_> = (0..plans.len()).rev().collect();
    for (i, &limit) in limits.iter().enumerate() {
        let mut slack = limit;
        for (plan, list) in plans.iter().zip(&mut options) {
            let layer = &plan[i];
            list.clear();
            for choice in 0..layer.choices {
                if let Some(cost) = layer.apply(choice, &mut values, work)? {
                    list.push((cost, choice));
                }
            }
            list.sort_unstable();
            slack = slack.checked_sub(list.first()?.0)?;
        }
        if slack < 0 {
            return None;
        }
        if ordered {
            // Prefer a component with unusually large choices relative
            // to its bounded columns. Use exact costs to spend slack.
            let priority = |k: usize| {
                let v = &options[k];
                (v[v.len() - 1].0 as f64 - v[0].0 as f64) / plans[k][i].scale
            };
            order.sort_unstable_by(|&a, &b| priority(b).total_cmp(&priority(a)).then(a.cmp(&b)));
        }
        for &j in &order {
            let list = &options[j];
            let room = slack.checked_add(list[0].0)?;
            let &(cost, c) = list.iter().rev().find(|p| p.0 <= room)?;
            plans[j][i].apply(c, &mut values, work)??;
            slack = room.checked_sub(cost)?;
        }
    }
    Some(values)
}
