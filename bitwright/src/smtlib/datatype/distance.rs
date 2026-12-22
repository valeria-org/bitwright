//! Every constructor with a field of its own sort selects its first
//! such field. Direct each ground value to that child when present.
//! This is a forest: every edge goes to a strict subterm, and every
//! vertex has at most one outgoing edge. No other selector contributes
//! an edge. Terms in different components have infinite distance.

use super::*;
use std::collections::{BTreeMap, VecDeque};

type Edges = BTreeMap<(Id, Id), usize>;

fn add(edges: &mut Edges, x: Id, y: Id, cost: usize) {
    let pair = (x.min(y), x.max(y));
    let entry = edges.entry(pair).or_insert(cost);
    *entry = (*entry).min(cost);
}

// An upper bound survives a choice only if both alternatives imply it.
fn either(left: &mut Edges, right: &Edges) {
    left.retain(|pair, weight| {
        if let Some(&v) = right.get(pair) {
            *weight = (*weight).max(v);
            true
        } else {
            false
        }
    });
}

#[derive(Default)]
pub(super) struct Outcome {
    pub fixed: Vec<(Id, Id)>,
    pub model: Option<model::Model>,
    pub conflict: bool,
}

struct Walk<'a> {
    timer: &'a Timer<'a>,
    t: &'a Theory,
    field: Vec<Option<usize>>,
    active: Vec<(Id, usize)>,
    remaining: usize,
}

impl Walk<'_> {
    fn visit(&mut self, depth: usize, cost: usize) -> Option<()> {
        if depth > 64 {
            return None;
        }
        self.timer.tick().ok()?;
        self.remaining = self.remaining.checked_sub(cost + 1)?;
        Some(())
    }

    fn assume(&mut self, i: Id, yes: bool, depth: usize) -> Option<()> {
        let n = &self.t.nodes[i];
        self.visit(depth, n.args.len())?;
        match n.op {
            Op::Test(c) if yes => {
                if self.active.len() >= 256 {
                    return None;
                }
                self.active.push((n.args[0], c));
            }
            Op::Not => self.assume(n.args[0], !yes, depth + 1)?,
            Op::And | Op::Or if (n.op == Op::And) == yes => {
                for &j in &n.args {
                    self.assume(j, yes, depth + 1)?;
                }
            }
            _ => {}
        }
        Some(())
    }

    fn neighbor(&self, i: Id) -> Option<Id> {
        let n = &self.t.nodes[i];
        match n.op {
            Op::Construct(c) => Some(n.args[self.field[c]?]),
            Op::Select(c, k) if self.field[c] == Some(k) => {
                let a = n.args[0];
                let arg = &self.t.nodes[a];
                // Off-constructor selectors are total but need not be
                // children. A test from this branch suffices.
                (arg.op == Op::Construct(c)
                    || self.t.sorts[arg.sort].constructors.len() == 1
                    || self.active.contains(&(a, c)))
                .then_some(a)
            }
            _ => None,
        }
    }

    fn bounds(&mut self, i: Id, depth: usize) -> Option<Edges> {
        let n = &self.t.nodes[i];
        let a = &n.args;
        self.visit(depth, a.len())?;
        let depth = depth + 1;
        let here = self.active.len();
        let mut edges = Edges::new();
        match n.op {
            Op::Equal if self.t.nodes[a[0]].sort != BOOL => {
                for pair in a.windows(2) {
                    self.timer.tick().ok()?;
                    let (x, y) = (pair[0], pair[1]);
                    add(&mut edges, x, y, 0);
                    if let Some(z) = self.neighbor(x) {
                        add(&mut edges, y, z, 1);
                    }
                    if let Some(z) = self.neighbor(y) {
                        add(&mut edges, x, z, 1);
                    }
                }
            }
            Op::And => {
                self.assume(i, true, depth)?;
                for &j in a {
                    for ((x, y), w) in self.bounds(j, depth)? {
                        add(&mut edges, x, y, w);
                    }
                }
            }
            Op::Or => {
                edges = self.bounds(a[0], depth)?;
                for &j in &a[1..] {
                    if edges.is_empty() {
                        break;
                    }
                    either(&mut edges, &self.bounds(j, depth)?);
                }
            }
            Op::Ite => {
                self.assume(a[0], true, depth)?;
                edges = self.bounds(a[1], depth)?;
                self.active.truncate(here);
                self.assume(a[0], false, depth)?;
                either(&mut edges, &self.bounds(a[2], depth)?);
            }
            Op::Not if self.t.nodes[a[0]].op == Op::Not => {
                edges = self.bounds(self.t.nodes[a[0]].args[0], depth)?;
            }
            _ => {}
        }
        self.active.truncate(here);
        Some(edges)
    }
}

pub(super) fn root(parent: &mut [Id], mut i: Id) -> Id {
    while i != parent[i] {
        parent[i] = parent[parent[i]];
        i = parent[i];
    }
    i
}

pub(super) fn union(parent: &mut [Id], a: Id, b: Id) {
    let a = root(parent, a);
    let b = root(parent, b);
    parent[a.max(b)] = a.min(b);
}

// A tight upper bound between two ground terms forces every
// intermediate value along their unique shortest path. Build this
// path by ascending from its two endpoints to the common ancestor.
fn path(
    next: &[Option<Id>],
    height: &[usize],
    mut x: Id,
    mut y: Id,
    limit: usize,
) -> Option<Vec<Id>> {
    let (mut front, mut back) = (Vec::new(), Vec::new());
    while x != y {
        if front.len() + back.len() == limit {
            return None;
        }
        if height[x] >= height[y] {
            front.push(x);
            x = next[x]?;
        } else {
            back.push(y);
            y = next[y]?;
        }
    }
    front.push(x);
    front.extend(back.into_iter().rev());
    Some(front)
}

fn check(w: &mut Walk<'_>, live: &[bool], roots: &[Id], result: &mut Outcome) -> Option<bool> {
    let t = w.t;
    let size = t.nodes.len();
    let mut parent: Vec<_> = (0..size).collect();
    let mut edges = vec![];
    for &r in roots {
        for ((x, y), cost) in w.bounds(r, 0)? {
            w.timer.tick().ok()?;
            if cost == 0 {
                union(&mut parent, x, y);
            } else {
                edges.push((x, y));
            }
        }
    }
    let mut ground = vec![false; size];
    let mut next = vec![None; size];
    let mut height = vec![0; size];
    let mut projected = HashMap::new();
    let mut starts = vec![];
    for (i, n) in t.nodes.iter().enumerate() {
        if !live[i] {
            continue;
        }
        match n.op {
            Op::Constant(_) => ground[i] = true,
            Op::Construct(c) => {
                if let Some(k) = w.field[c] {
                    let child = n.args[k];
                    next[i] = Some(child);
                    height[i] = 1 + height[child];
                    edges.push((i, child));
                }
                // Hash-consing is structural equality on this fragment.
                ground[i] = n.args.iter().all(|&j| ground[j]);
                if ground[i] && t.sorts[n.sort].count.is_none() {
                    starts.push(i);
                }
            }
            Op::Select(_, _) => {
                let key = (n.op, root(&mut parent, n.args[0]));
                if let Some(j) = projected.insert(key, i) {
                    // Equal inputs give equal outputs even off constructor.
                    union(&mut parent, i, j);
                }
            }
            _ => {}
        }
    }
    if starts.len() < 2 {
        return Some(false);
    }
    let mut adjacent = vec![vec![]; size];
    for (x, y) in edges {
        let x = root(&mut parent, x);
        let y = root(&mut parent, y);
        adjacent[x].push(y);
        adjacent[y].push(x);
    }
    // A simultaneous breadth-first search gives certified upper bounds.
    // When two fronts meet, compare their path with the actual term trees.
    let mut queue = VecDeque::new();
    let mut owner = vec![None; size];
    let mut previous = vec![None; size];
    let mut known = vec![None; size];
    let mut budget = 65536usize;
    for x in starts {
        let at = root(&mut parent, x);
        if owner[at].is_some() {
            return Some(true);
        }
        owner[at] = Some((x, 0));
        queue.push_back(at);
    }
    while let Some(i) = queue.pop_front() {
        let (x, d) = owner[i]?;
        for &j in &adjacent[i] {
            w.timer.tick().ok()?;
            if let Some((y, e)) = owner[j] {
                if x >= y {
                    continue;
                }
                let length = d + 1 + e;
                budget = budget.checked_sub(length)?;
                let Some(values) = path(&next, &height, x, y, length) else {
                    return Some(true);
                };
                if values.len() == length + 1 {
                    for (mut at, backwards) in [(i, false), (j, true)] {
                        while let Some(p) = previous[at] {
                            let (_, k) = owner[at]?;
                            let v = values[if backwards { length - k } else { k }];
                            if let Some(other) = known[at] {
                                if other != v {
                                    return Some(true);
                                }
                                break;
                            }
                            known[at] = Some(v);
                            result.fixed.push((at, v));
                            at = p;
                        }
                    }
                }
            } else {
                previous[j] = Some(i);
                owner[j] = Some((x, d + 1));
                queue.push_back(j);
            }
        }
    }
    if roots.iter().any(|&r| t.nodes[r].op == Op::Ite) {
        for i in 0..size {
            parent[i] = root(&mut parent, i);
        }
        if let Some(m) =
            model::image::search(t, roots, &parent, &adjacent, &ground, &w.field, w.timer)
        {
            let Some(m) = m else {
                return Some(true);
            };
            result.model = Some(m);
        }
    }
    Some(false)
}

pub(super) fn analyze(t: &Theory, live: &[bool], roots: &[Id], timer: &Timer<'_>) -> Outcome {
    let mut result = Outcome::default();
    if t.nodes.len() > 4096
        || t.constructors.len() > 512
        || !t
            .nodes
            .iter()
            .zip(live)
            .any(|(n, &used)| used && matches!(n.op, Op::Ite | Op::Or | Op::And))
    {
        return result;
    }
    let field = t
        .constructors
        .iter()
        .map(|c| c.fields.iter().position(|&s| s == c.sort))
        .collect();
    let mut w = Walk {
        timer,
        t,
        field,
        active: vec![],
        remaining: 32768,
    };
    result.conflict = check(&mut w, live, roots, &mut result).unwrap_or(false);
    result
}
