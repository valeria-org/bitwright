//! A finite enumeration turns mandatory disequalities into a coloring
//! problem. Any clique larger than the enumeration is a contradiction,
//! even if the vertices stand for arbitrary terms. In the other direction
//! we need a total interpretation, checked on every original premise.

use super::*;
use std::cmp::Reverse;

const MAX_VERTICES: usize = 4096;
const MAX_EDGES: usize = 262_144;
const WORDS: usize = 8;
const UNSET: usize = usize::MAX;

#[derive(Clone, Copy, Default)]
struct Palette([u64; WORDS]);

impl Palette {
    fn full(size: usize) -> Self {
        let mut p = Self::default();
        for i in 0..size {
            p.allow(i);
        }
        p
    }

    fn allow(&mut self, i: usize) {
        self.0[i / 64] |= 1 << (i % 64);
    }

    fn forbid(&mut self, i: usize) -> bool {
        let w = &mut self.0[i / 64];
        let b = 1 << (i % 64);
        let used = *w & b != 0;
        *w &= !b;
        used
    }

    fn restrict(&mut self, other: Self) {
        for (x, y) in self.0.iter_mut().zip(other.0) {
            *x &= y;
        }
    }

    fn len(self) -> u32 {
        self.0.into_iter().map(u64::count_ones).sum()
    }

    fn first(self) -> Option<usize> {
        self.0
            .into_iter()
            .enumerate()
            .find_map(|(i, w)| (w != 0).then_some(64 * i + w.trailing_zeros() as usize))
    }
}

// Descend only through connectives that require every child. In
// particular, the negation of a chained equality gives a single edge
// only when the equality has two arguments.
fn premises(t: &Theory, roots: &[Id], timer: &Timer<'_>) -> Option<Vec<(Id, bool)>> {
    let mut seen = vec![[false; 2]; t.nodes.len()];
    let mut pending = roots.iter().map(|&i| (i, true)).collect::<Vec<_>>();
    let mut out = Vec::new();
    while let Some((i, yes)) = pending.pop() {
        timer.tick().ok()?;
        if std::mem::replace(&mut seen[i][yes as usize], true) {
            continue;
        }
        let n = &t.nodes[i];
        match n.op {
            Op::Not => pending.push((n.args[0], !yes)),
            Op::And | Op::Or if (n.op == Op::And) == yes => {
                for &j in &n.args {
                    timer.tick().ok()?;
                    pending.push((j, yes));
                }
            }
            _ => out.push((i, yes)),
        }
    }
    Some(out)
}

fn different(n: &Node, yes: bool) -> bool {
    (yes && n.op == Op::Distinct) || (!yes && n.op == Op::Equal && n.args.len() == 2)
}

// Restrictions only guide model search. They never justify a refutation.
fn single(t: &Theory, ty: Sort, i: Id) -> Option<(Id, usize)> {
    let n = &t.nodes[i];
    match n.op {
        Op::Test(c) if t.constructors[c].sort == ty => Some((n.args[0], c)),
        Op::Equal if n.args.len() == 2 && t.nodes[n.args[0]].sort == ty => {
            let (x, y) = (n.args[0], n.args[1]);
            if let Op::Construct(c) = t.nodes[y].op {
                Some((x, c))
            } else if let Op::Construct(c) = t.nodes[x].op {
                Some((y, c))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn restriction(t: &Theory, ty: Sort, i: Id, timer: &Timer<'_>) -> Option<(Id, Palette)> {
    let first = t.sorts[ty].constructors.start;
    let n = &t.nodes[i];
    let mut colors = Palette::default();
    let (x, c) = if n.op == Op::Or {
        let (x, c) = single(t, ty, n.args[0])?;
        for &j in &n.args[1..] {
            timer.tick().ok()?;
            let (y, other) = single(t, ty, j)?;
            if x != y {
                return None;
            }
            colors.allow(other - first);
        }
        (x, c)
    } else {
        single(t, ty, i)?
    };
    colors.allow(c - first);
    Some((x, colors))
}

struct Graph {
    terms: Vec<Id>,
    neighbors: Vec<Vec<usize>>,
    allowed: Vec<Palette>,
    colors: std::ops::Range<usize>,
}

impl Graph {
    fn read(t: &Theory, roots: &[Id], timer: &Timer<'_>) -> Option<Self> {
        let constraints = premises(t, roots, timer)?;
        let ty = constraints.iter().find_map(|&(i, yes)| {
            let n = &t.nodes[i];
            if !different(n, yes) {
                return None;
            }
            let s = t.nodes[n.args[0]].sort;
            let d = &t.sorts[s];
            (s != BOOL && d.enumeration() && d.constructors.len() <= 64 * WORDS).then_some(s)
        })?;
        let colors = t.sorts[ty].constructors.clone();
        let mut ids = vec![UNSET; t.nodes.len()];
        let mut edges = Vec::new();
        let mut lists = Vec::new();
        for (i, yes) in constraints {
            timer.tick().ok()?;
            let n = &t.nodes[i];
            if different(n, yes) && t.nodes[n.args[0]].sort == ty {
                for (j, &x) in n.args.iter().enumerate() {
                    ids[x] = 0;
                    for &y in &n.args[..j] {
                        timer.tick().ok()?;
                        if edges.len() == MAX_EDGES {
                            return None;
                        }
                        edges.push((x, y));
                    }
                }
            } else if yes && let Some((x, palette)) = restriction(t, ty, i, timer) {
                ids[x] = 0;
                lists.push((x, palette));
            }
        }
        let mut terms = Vec::new();
        for (i, slot) in ids.iter_mut().enumerate() {
            timer.tick().ok()?;
            if *slot != UNSET {
                if terms.len() == MAX_VERTICES {
                    return None;
                }
                *slot = terms.len();
                terms.push(i);
            }
        }
        let mut neighbors = vec![Vec::new(); terms.len()];
        for (x, y) in edges {
            timer.tick().ok()?;
            neighbors[ids[x]].push(ids[y]);
            neighbors[ids[y]].push(ids[x]);
        }
        let mut allowed = vec![Palette::full(colors.len()); terms.len()];
        for (j, &x) in terms.iter().enumerate() {
            timer.tick().ok()?;
            neighbors[j].sort_unstable();
            neighbors[j].dedup();
            if let Op::Construct(c) = t.nodes[x].op {
                allowed[j] = Palette::default();
                allowed[j].allow(c - colors.start);
            }
        }
        for (x, palette) in lists {
            timer.tick().ok()?;
            allowed[ids[x]].restrict(palette);
        }
        Some(Self {
            terms,
            neighbors,
            allowed,
            colors,
        })
    }

    // Maintain the common neighbors of all vertices picked so far.
    // Remaining degree chooses the next vertex but has no proof role.
    fn conflict(&self, timer: &Timer<'_>) -> Option<bool> {
        let n = self.terms.len();
        if self
            .neighbors
            .iter()
            .enumerate()
            .any(|(i, v)| v.contains(&i))
        {
            return Some(true);
        }
        if n <= self.colors.len() {
            return Some(false);
        }
        let mut degree = self.neighbors.iter().map(Vec::len).collect::<Vec<_>>();
        let mut live = vec![true; n];
        let mut adjacent = vec![false; n];
        for _ in 0..=self.colors.len() {
            let mut best = None;
            for (i, &on) in live.iter().enumerate() {
                timer.tick().ok()?;
                if on && best.is_none_or(|j| degree[i] > degree[j]) {
                    best = Some(i);
                }
            }
            let Some(v) = best else {
                return Some(false);
            };
            for &j in &self.neighbors[v] {
                adjacent[j] = true;
            }
            for (i, on) in live.iter_mut().enumerate() {
                timer.tick().ok()?;
                if *on && !adjacent[i] {
                    *on = false;
                    for &j in &self.neighbors[i] {
                        timer.tick().ok()?;
                        degree[j] -= 1;
                    }
                }
                adjacent[i] = false;
            }
        }
        Some(true)
    }

    // Choose the most constrained vertex, breaking ties by the number of
    // uncolored neighbors. A dead end is never evidence of inconsistency.
    fn paint(&self, lists: bool, timer: &Timer<'_>) -> Option<Vec<usize>> {
        let n = self.terms.len();
        let full = Palette::full(self.colors.len());
        let mut options = if lists {
            self.allowed.clone()
        } else {
            vec![full; n]
        };
        let mut size = options.iter().map(|p| p.len()).collect::<Vec<_>>();
        let mut degree = self.neighbors.iter().map(Vec::len).collect::<Vec<_>>();
        let mut colors = vec![UNSET; n];
        for _ in 0..n {
            let mut best = None;
            for (i, &color) in colors.iter().enumerate() {
                timer.tick().ok()?;
                if color == UNSET {
                    let key = (size[i], Reverse(degree[i]), i);
                    if best.is_none_or(|old| key < old) {
                        best = Some(key);
                    }
                }
            }
            let (_, _, i) = best?;
            let c = options[i].first()?;
            colors[i] = c;
            for &j in &self.neighbors[i] {
                timer.tick().ok()?;
                if colors[j] == UNSET {
                    degree[j] -= 1;
                    if options[j].forbid(c) {
                        size[j] -= 1;
                    }
                }
            }
        }
        if !lists {
            // An unrestricted coloring may still work after relabeling
            // its color classes. Intersect the lists in each class and
            // try assigning distinct names in order of increasing choice.
            let mut common = vec![full; self.colors.len()];
            for (&c, &p) in colors.iter().zip(&self.allowed) {
                timer.tick().ok()?;
                common[c].restrict(p);
            }
            let mut order = (0..common.len()).collect::<Vec<_>>();
            order.sort_unstable_by_key(|&c| (common[c].len(), c));
            let mut free = full;
            let mut relabel = vec![UNSET; common.len()];
            for c in order {
                timer.tick().ok()?;
                common[c].restrict(free);
                relabel[c] = common[c].first()?;
                free.forbid(relabel[c]);
            }
            for c in &mut colors {
                *c = relabel[*c];
            }
        }
        Some(colors)
    }
}

impl Model {
    pub(in super::super) fn color(
        t: &Theory,
        live: &[bool],
        roots: &[Id],
        timer: &Timer<'_>,
    ) -> Option<Option<Model>> {
        if !t.uf {
            return None;
        }
        let graph = Graph::read(t, roots, timer)?;
        if graph.conflict(timer)? {
            return Some(None);
        }
        for lists in [true, false] {
            let Some(colors) = graph.paint(lists, timer) else {
                continue;
            };
            let mut m = Self::initial(t, timer).ok()?;
            let mut choices = vec![None; t.nodes.len()];
            for (&i, c) in graph.terms.iter().zip(colors) {
                timer.tick().ok()?;
                choices[i] = Some(m.make(graph.colors.start + c, vec![]).ok()?);
            }
            if let Some(model) = m.trial(t, roots, live, timer, &choices) {
                return Some(Some(model));
            }
        }
        None
    }
}
