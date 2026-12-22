//! At a candidate integer index a store either produces a fixed value
//! or preserves the underlying cell. Propagate observed values through
//! equal arrays. When two values disagree, record the path that forces
//! them equal. Only the equalities and index tests along that path are
//! needed to tell the arithmetic solver what must change.

use super::{
    BinOp, Context, Expr, Map, Number, Op, Solver, State, Theory, Unknown, Work, unsupported,
};
use std::collections::BTreeMap;

// Bound the total paths retained while the next arithmetic search
// can make many of the remaining conflicts disappear.
const MAX_CONFLICTS: usize = 64;

#[derive(Clone, Copy)]
enum End {
    Cell(usize),
    Fixed(u32),
}

#[derive(Clone, Copy)]
enum Reason {
    Observed(u32, u32),
    Equal(Expr, u32, u32),
}

#[derive(Clone, Copy)]
struct Pin {
    value: u32,
    parent: Option<usize>,
    step: Reason,
}

pub(super) struct Conflict {
    key: u32,
    left: u32,
    right: u32,
    path: Vec<Reason>,
}

#[derive(Default)]
struct Graph {
    adjacent: Vec<Vec<(usize, Reason)>>,
    known: Vec<Option<Pin>>,
    pending: Vec<usize>,
    touched: Vec<usize>,
}

impl Graph {
    fn reset(&mut self, n: usize) {
        self.adjacent.resize_with(n, Vec::new);
        self.known.resize(n, None);
        for i in self.touched.drain(..) {
            self.adjacent[i].clear();
            self.known[i] = None;
        }
        self.pending.clear();
    }

    fn trace(&self, mut pin: Pin, path: &mut Vec<Reason>) {
        loop {
            path.push(pin.step);
            let Some(v) = pin.parent else {
                return;
            };
            pin = self.known[v].expect("assigned parent");
        }
    }

    fn pin(&mut self, base: usize, pin: Pin) -> Option<Pin> {
        if let Some(old) = self.known[base] {
            Some(old)
        } else {
            self.touched.push(base);
            self.known[base] = Some(pin);
            self.pending.push(base);
            None
        }
    }

    fn check(
        &mut self,
        t: &Theory,
        maps: &mut [Map],
        key: u32,
        at: Number,
        work: &mut Work<'_>,
        conflicts: &mut Vec<Conflict>,
    ) -> Result<(), Unknown> {
        let mut next = 0;
        while next < self.pending.len() {
            // Visit all sources before their neighbors so that
            // explanations follow short paths to the nearest pins.
            let v = self.pending[next];
            next += 1;
            let from = self.known[v].expect("assigned");
            let value = t.integer(from.value).map_err(unsupported)?;
            maps[v].put(at, value);
            work.charge(self.adjacent[v].len() + 1)?;
            for i in 0..self.adjacent[v].len() {
                let (u, step) = self.adjacent[v][i];
                let next = Pin {
                    value: from.value,
                    step,
                    parent: Some(v),
                };
                if let Some(prev) = self.pin(u, next)
                    && prev.value != next.value
                    && t.integer(prev.value).map_err(unsupported)? != value
                {
                    // Both ends visit the edge. Report the conflict once.
                    if u < v {
                        continue;
                    }
                    let mut path = Vec::new();
                    self.trace(prev, &mut path);
                    self.trace(next, &mut path);
                    work.charge(path.len())?;
                    conflicts.push(Conflict {
                        key,
                        left: prev.value,
                        right: next.value,
                        path,
                    });
                    if conflicts.len() >= MAX_CONFLICTS {
                        return Ok(());
                    }
                }
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum Guard {
    Bool(Expr, bool),
    Index(u32, bool),
}

impl Graph {
    /// Add one edge, an endpoint fixed by a read or a write, or a
    /// direct equality of observed numbers. This phase only installs
    /// source pins. Propagation starts once every edge is present.
    fn connect(
        &mut self,
        t: &Theory,
        key: u32,
        left: End,
        right: End,
        step: Reason,
    ) -> Result<Option<Conflict>, Unknown> {
        let (x, y, old) = match (left, right) {
            (End::Cell(i), End::Cell(j)) => {
                if i != j {
                    self.adjacent[i].push((j, step));
                    self.adjacent[j].push((i, step));
                    self.touched.extend([i, j]);
                }
                return Ok(None);
            }
            (End::Cell(i), End::Fixed(v)) | (End::Fixed(v), End::Cell(i)) => {
                let Some(prev) = self.pin(
                    i,
                    Pin {
                        value: v,
                        parent: None,
                        step,
                    },
                ) else {
                    return Ok(None);
                };
                (prev.value, v, Some(prev.step))
            }
            (End::Fixed(x), End::Fixed(y)) => (x, y, None),
        };
        if x == y || t.integer(x).map_err(unsupported)? == t.integer(y).map_err(unsupported)? {
            return Ok(None);
        }
        let path = old.into_iter().chain([step]).collect();
        Ok(Some(Conflict {
            key,
            left: x,
            right: y,
            path,
        }))
    }
}

impl Theory {
    fn conditional_write(&self, a: u32, b: u32) -> Option<(u32, u32)> {
        for (write, base) in [(a, b), (b, a)] {
            if let Op::Store(prev, i, _) = self.arrays().terms[write as usize].op
                && prev == base
            {
                return Some((base, i));
            }
        }
        None
    }
    /// The same walk identifies a value during model construction and
    /// records the exact branch conditions when explaining a conflict.
    fn source_at(
        &self,
        cx: &mut Context,
        solver: &Solver,
        mut array: u32,
        at: Number,
        work: &mut Work<'_>,
        mut guard: impl FnMut(Guard),
    ) -> Result<End, Unknown> {
        loop {
            work.step()?;
            let node = &self.arrays().terms[array as usize];
            match node.op {
                Op::Base(i) => return Ok(End::Cell(i)),
                Op::Constant => return Ok(End::Fixed(node.default)),
                Op::Store(prev, i, value) => {
                    let hit = self.integer(i).map_err(unsupported)? == at;
                    guard(Guard::Index(i, hit));
                    if hit {
                        return Ok(End::Fixed(value));
                    }
                    array = prev;
                }
                Op::Choice(c, a, b) => {
                    // When a choice merely enables a write at another
                    // index, either branch gives the same cell. The
                    // index test suffices to explain the read.
                    if let Some((base, index)) = self.conditional_write(a, b)
                        && self.integer(index).map_err(unsupported)? != at
                    {
                        guard(Guard::Index(index, false));
                        array = base;
                        continue;
                    }
                    let left = self.boolean(cx, solver, c).map_err(unsupported)?;
                    guard(Guard::Bool(c, left));
                    array = if left { a } else { b };
                }
                Op::Literal(_) => unreachable!("query-only array"),
            }
        }
    }

    pub(super) fn complete_cells(
        &self,
        cx: &mut Context,
        solver: &Solver,
        indices: &BTreeMap<Number, u32>,
        maps: &mut [Map],
        work: &mut Work<'_>,
    ) -> Result<Vec<Conflict>, Unknown> {
        let a = self.arrays();
        let mut conflicts = Vec::new();
        let mut equal = Vec::new();
        // Linking distinct arrays is optional. On large products of
        // terms and observed indices use the final extensional check
        // to request the missing reads on demand.
        if a.terms.len().saturating_mul(indices.len()) <= 1_000_000 {
            for &(x, y, eq) in &a.equations {
                work.step()?;
                if self.boolean(cx, solver, eq).map_err(unsupported)? {
                    equal.push((x, y, eq));
                }
            }
        }
        let mut observed = BTreeMap::<_, Vec<_>>::new();
        for c in &a.cells {
            observed
                .entry(self.integer(c.index).map_err(unsupported)?)
                .or_default()
                .push(c);
        }
        let mut graph = Graph::default();
        for (&at, &key) in indices {
            graph.reset(a.bases.len());
            if let Some(reads) = observed.get(&at) {
                for c in reads {
                    let end = self.source_at(cx, solver, c.array, at, work, |_| {})?;
                    let step = Reason::Observed(c.array, c.index);
                    if let Some(c) = graph.connect(self, key, end, End::Fixed(c.value), step)? {
                        conflicts.push(c);
                        if conflicts.len() >= MAX_CONFLICTS {
                            return Ok(conflicts);
                        }
                    }
                }
            }
            for &(x, y, eq) in &equal {
                let left = self.source_at(cx, solver, x, at, work, |_| {})?;
                let right = self.source_at(cx, solver, y, at, work, |_| {})?;
                if let Some(c) = graph.connect(self, key, left, right, Reason::Equal(eq, x, y))? {
                    conflicts.push(c);
                    if conflicts.len() >= MAX_CONFLICTS {
                        return Ok(conflicts);
                    }
                }
            }
            graph.check(self, maps, key, at, work, &mut conflicts)?;
            if conflicts.len() >= MAX_CONFLICTS {
                return Ok(conflicts);
            }
        }
        Ok(conflicts)
    }
}

impl Conflict {
    pub(super) fn lemma(
        self,
        state: &mut State<'_, '_>,
        solver: &Solver,
        work: &mut Work<'_>,
    ) -> Result<Expr, Unknown> {
        let mut conditions = Vec::new();
        {
            let t = state.env.arithmetic.as_ref().expect("arrays");
            let at = t.integer(self.key).map_err(unsupported)?;
            for step in self.path {
                work.step()?;
                match step {
                    Reason::Observed(a, i) => {
                        conditions.push(Guard::Index(i, true));
                        t.source_at(state.cx, solver, a, at, work, |g| conditions.push(g))?;
                    }
                    Reason::Equal(eq, x, y) => {
                        conditions.push(Guard::Bool(eq, true));
                        for side in [x, y] {
                            t.source_at(state.cx, solver, side, at, work, |g| conditions.push(g))?;
                        }
                    }
                }
            }
        }
        // A read or a matching store is already a name for this
        // position. Avoid adding equalities to an unrelated index
        // merely because the candidate model gave it the same value.
        let representative = conditions
            .iter()
            .find_map(|g| match *g {
                Guard::Index(k, true) => Some(k),
                _ => None,
            })
            .unwrap_or(self.key);
        let mut conclusion = state
            .same_integer(self.left, self.right)
            .map_err(unsupported)?;
        let mut seen = crate::hash::IdSet::default();
        for g in conditions {
            let (atom, sign) = match g {
                Guard::Bool(e, b) => (e, b),
                Guard::Index(i, hit) => {
                    if i == representative {
                        continue;
                    }
                    (
                        state.same_integer(representative, i).map_err(unsupported)?,
                        hit,
                    )
                }
            };
            if !seen.insert((atom.index(), sign)) {
                continue;
            }
            let disjunct = if sign {
                state.cx.not(atom).map_err(unsupported)?
            } else {
                atom
            };
            conclusion = state
                .cx
                .bin(BinOp::Or, disjunct, conclusion)
                .map_err(unsupported)?;
        }
        Ok(conclusion)
    }
}
