//! Decision order and phases. The opening decides by decayed activity in a heap (Moskewicz et
//! al.'s VSIDS). After it the search alternates between two modes. In the focused one variables
//! wait in a queue, those of the last conflicts in front (variable move to front,
//! Ryan 2004; Biere and Fröhlich, "Evaluating CDCL Variable Scoring Schemes", 2015): a bump
//! and a backtracked variable cost a constant. In the stable one they are ordered by
//! exponentially decayed activity in a heap, and take the values of the longest assignment
//! found without conflict (target phases; Biere and Fleury, "Chasing Target Phases", 2020).

use super::removed::Removed;
use super::{Lit, Value, Var};

const NIL: u32 = u32::MAX;

/// Which order decides, and when the search restarts and chooses phases by it.
#[derive(Copy, Clone, PartialEq, Eq)]
pub(super) enum Mode {
    /// Activities, as they were in the heap: of equal ones any, but always the same.
    Opening,
    Focused,
    /// Activities, and of equal ones the variable made first.
    Stable,
}

/// Both orders. Only the current mode's is kept up to date; see [`Order::switch`].
#[derive(Clone)]
pub(super) struct Order {
    pub(super) mode: Mode,
    scores: Vec<f64>,
    bump: f64,
    /// A binary max-heap by activity, with the keys inline. But in focused mode it holds every
    /// unassigned variable that is not removed (and some assigned ones, dropped when they
    /// reach the top).
    heap: Vec<(f64, Var)>,
    /// Places in the heap.
    index: Vec<u32>,
    links: Vec<[u32; 2]>,
    stamps: Vec<u32>,
    first: u32,
    last: u32,
    /// In focused mode every variable behind this one in the queue is assigned.
    search: u32,
    clock: u32,
}

impl Default for Order {
    fn default() -> Self {
        Order {
            mode: Mode::Opening,
            scores: Vec::new(),
            bump: 1.0,
            heap: Vec::new(),
            index: Vec::new(),
            links: Vec::new(),
            stamps: Vec::new(),
            first: NIL,
            last: NIL,
            search: NIL,
            clock: 0,
        }
    }
}

const PREV: usize = 0;
const NEXT: usize = 1;

impl Order {
    pub(super) fn push(&mut self) {
        let v = self.scores.len() as u32;
        self.scores.push(0.0);
        self.index.push(NIL);
        self.links.push([NIL; 2]);
        self.stamps.push(0);
        self.insert(v);
        self.enqueue(v);
        self.search = v;
    }

    fn enqueue(&mut self, v: Var) {
        if self.clock == u32::MAX {
            self.renumber();
        }
        self.clock += 1;
        self.stamps[v as usize] = self.clock;
        self.links[v as usize] = [self.last, NIL];
        match self.last {
            NIL => self.first = v,
            l => self.links[l as usize][NEXT] = v,
        }
        self.last = v;
    }

    fn dequeue(&mut self, v: Var) {
        let [prev, next] = self.links[v as usize];
        match prev {
            NIL => self.first = next,
            p => self.links[p as usize][NEXT] = next,
        }
        match next {
            NIL => self.last = prev,
            n => self.links[n as usize][PREV] = prev,
        }
    }

    fn renumber(&mut self) {
        self.clock = 0;
        let mut v = self.first;
        while v != NIL {
            self.clock += 1;
            self.stamps[v as usize] = self.clock;
            v = self.links[v as usize][NEXT];
        }
    }

    /// Moves `v` to the front of the queue.
    pub(super) fn move_to_front(&mut self, v: Var, unassigned: bool) {
        if self.last != v {
            if self.search == v {
                // Behind it nothing changes; every variable up to it stays assigned.
                self.search = match self.links[v as usize] {
                    [NIL, next] => next,
                    [prev, _] => prev,
                };
            }
            self.dequeue(v);
            self.enqueue(v);
        }
        if unassigned {
            self.search = v;
        }
    }

    pub(super) fn stamp(&self, v: Var) -> u32 {
        self.stamps[v as usize]
    }

    pub(super) fn score(&self, v: Var) -> f64 {
        self.scores[v as usize]
    }

    /// Whether the next variable was in one of the last two dozen conflicts.
    pub(super) fn hot(&mut self, values: &[[Value; 2]]) -> bool {
        (self.next(values)).is_some_and(|v| self.scores[v as usize] >= 0.3 * self.bump)
    }

    pub(super) fn focused(&self) -> bool {
        self.mode == Mode::Focused
    }

    pub(super) fn stable(&self) -> bool {
        self.mode == Mode::Stable
    }

    /// Whether the current mode decides `a` before `b`.
    pub(super) fn precedes(&self, a: Var, b: Var) -> bool {
        if self.focused() {
            self.stamps[a as usize] > self.stamps[b as usize]
        } else {
            self.first((self.scores[a as usize], a), (self.scores[b as usize], b))
        }
    }

    /// Whether the heap has `a` before `b`: the more active. Of equals, in stable mode, the one
    /// made first: in a circuit those are its inputs, and what they imply follows without a
    /// decision.
    fn first(&self, a: (f64, Var), b: (f64, Var)) -> bool {
        a.0 > b.0 || a.0 == b.0 && a.1 < b.1 && self.mode != Mode::Opening
    }

    /// Whether the heap may have `a` above `b`.
    fn above(&self, a: (f64, Var), b: (f64, Var)) -> bool {
        !self.first(b, a)
    }

    /// Before the first search: `v` is decided before the variables not preferred.
    pub(super) fn prefer(&mut self, v: Var) {
        self.scores[v as usize] = 0.5;
        if self.index[v as usize] != NIL {
            let at = self.index[v as usize] as usize;
            self.heap[at].0 = 0.5;
            let at = self.up(at);
            self.down(at);
        }
        self.move_to_front(v, true);
    }

    pub(super) fn bump_score(&mut self, v: Var) {
        let s = &mut self.scores[v as usize];
        *s += self.bump;
        let s = *s;
        let at = self.index[v as usize];
        if at != NIL {
            self.heap[at as usize].0 = s;
            self.up(at as usize);
        }
        if s > 1e100 {
            for s in &mut self.scores {
                *s *= 1e-100;
            }
            for (s, _) in &mut self.heap {
                *s *= 1e-100;
            }
            self.bump *= 1e-100;
        }
    }

    pub(super) fn decay(&mut self) {
        self.bump /= 0.95;
    }

    /// The assignments `undone` are taken back.
    pub(super) fn unassigned(&mut self, undone: &[Lit]) {
        if !self.focused() {
            for l in undone.iter().rev() {
                self.insert(l.var());
            }
        } else {
            let mut best = self.search;
            let mut stamp = self.stamps[best as usize];
            for l in undone {
                let s = self.stamps[l.var() as usize];
                if s > stamp {
                    (best, stamp) = (l.var(), s);
                }
            }
            self.search = best;
        }
    }

    /// The first unassigned variable in the order of the current mode.
    pub(super) fn next(&mut self, values: &[[Value; 2]]) -> Option<Var> {
        let unset = |v: Var| values[v as usize][0] == Value::Unset;
        if !self.focused() {
            while let Some(&(_, v)) = self.heap.first() {
                if unset(v) {
                    return Some(v);
                }
                self.pop();
            }
            None
        } else {
            let mut v = self.search;
            while v != NIL && !unset(v) {
                v = self.links[v as usize][PREV];
            }
            if v == NIL {
                return None;
            }
            self.search = v;
            Some(v)
        }
    }

    /// [`next`](Self::next), to be decided now.
    pub(super) fn take(&mut self, values: &[[Value; 2]]) -> Option<Var> {
        let v = self.next(values)?;
        if !self.focused() {
            self.pop();
        }
        Some(v)
    }

    /// Ends the opening: stable mode, with no activities.
    pub(super) fn start(&mut self, removed: &Removed) {
        self.scores.fill(0.0);
        self.bump = 1.0;
        self.heap.clear();
        self.index.fill(NIL);
        self.switch(true, removed);
    }

    /// Changes the mode: the order that was not kept up to date is made valid again.
    pub(super) fn switch(&mut self, stable: bool, removed: &Removed) {
        self.mode = if stable { Mode::Stable } else { Mode::Focused };
        if stable {
            for v in 0..self.scores.len() as Var {
                if !removed.contains(v) {
                    self.insert(v);
                }
            }
        } else {
            self.search = self.last;
        }
    }

    /// Takes a removed variable out of both orders. (No variable is assigned but at level 0.)
    pub(super) fn remove(&mut self, v: Var) {
        self.dequeue(v);
        self.search = self.last;
        let at = self.index[v as usize];
        if at != NIL {
            let (_, moved) = self.heap.pop().expect("a variable of the heap");
            self.index[v as usize] = NIL;
            if moved != v {
                self.heap[at as usize] = (self.scores[moved as usize], moved);
                self.index[moved as usize] = at;
                let at = self.up(at as usize);
                self.down(at);
            }
        }
    }

    pub(super) fn restore(&mut self, v: Var) {
        self.insert(v);
        self.enqueue(v);
        self.search = self.last;
    }

    fn insert(&mut self, v: Var) {
        if self.index[v as usize] == NIL {
            self.heap.push((self.scores[v as usize], v));
            self.up(self.heap.len() - 1);
        }
    }

    fn pop(&mut self) {
        let last = self.heap.pop().expect("a nonempty heap");
        let top = self.heap.first().map_or(last.1, |t| t.1);
        self.index[top as usize] = NIL;
        if !self.heap.is_empty() {
            self.heap[0] = last;
            self.down(0);
        }
    }

    /// Restores the heap at `i`, whose key may have grown: the new place.
    fn up(&mut self, mut i: usize) -> usize {
        let e = self.heap[i];
        while i > 0 {
            let parent = (i - 1) / 2;
            let p = self.heap[parent];
            if self.above(p, e) {
                break;
            }
            self.heap[i] = p;
            self.index[p.1 as usize] = i as u32;
            i = parent;
        }
        self.heap[i] = e;
        self.index[e.1 as usize] = i as u32;
        i
    }

    fn down(&mut self, mut i: usize) {
        let e = self.heap[i];
        loop {
            let l = 2 * i + 1;
            let Some(&(mut c)) = self.heap.get(l) else {
                break;
            };
            let mut at = l;
            if let Some(&r) = self.heap.get(l + 1)
                && self.first(r, c)
            {
                (c, at) = (r, l + 1);
            }
            if self.above(e, c) {
                break;
            }
            self.heap[i] = c;
            self.index[c.1 as usize] = i as u32;
            i = at;
        }
        self.heap[i] = e;
        self.index[e.1 as usize] = i as u32;
    }
}

/// The value a variable is decided with: the one it had last, or in stable mode the one in
/// the longest assignment without conflict since the phases were last changed.
#[derive(Clone, Default)]
pub(super) struct Phases {
    pub(super) saved: Vec<bool>,
    initial: Vec<bool>,
    target: Vec<Value>,
    best: Vec<Value>,
    target_len: usize,
    best_len: usize,
    changes: u32,
}

impl Phases {
    pub(super) fn push(&mut self) {
        self.saved.push(false);
        self.initial.push(false);
        self.target.push(Value::Unset);
        self.best.push(Value::Unset);
    }

    pub(super) fn prefer(&mut self, v: Var, value: bool) {
        self.saved[v as usize] = value;
        self.initial[v as usize] = value;
    }

    /// The variable of `l` is decided so next, unless its phases change first.
    pub(super) fn suggest(&mut self, l: Lit) {
        let v = l.var() as usize;
        self.saved[v] = !l.is_neg();
        if self.target[v] != Value::Unset {
            self.target[v] = if l.is_neg() {
                Value::False
            } else {
                Value::True
            };
        }
    }

    /// The initial phases again.
    pub(super) fn reset(&mut self) {
        self.saved.copy_from_slice(&self.initial);
    }

    pub(super) fn of(&self, v: Var, stable: bool) -> bool {
        match self.target[v as usize] {
            Value::True if stable => true,
            Value::False if stable => false,
            _ => self.saved[v as usize],
        }
    }

    /// `trail`, an assignment that propagates without conflict.
    pub(super) fn reached(&mut self, trail: &[Lit]) {
        let value = |l: Lit| {
            if l.is_neg() {
                Value::False
            } else {
                Value::True
            }
        };
        if trail.len() > self.target_len {
            self.target_len = trail.len();
            for &l in trail {
                self.target[l.var() as usize] = value(l);
            }
        }
        if trail.len() > self.best_len {
            self.best_len = trail.len();
            for &l in trail {
                self.best[l.var() as usize] = value(l);
            }
        }
    }

    /// Forgets the target, and starts from other phases: the initial ones, their complements,
    /// then those of the longest assignment since the last change by turns with these two.
    pub(super) fn change(&mut self) {
        let turn = self.changes;
        self.changes += 1;
        let both = self.saved.iter_mut().zip(&mut self.best);
        for ((saved, best), &initial) in both.zip(&self.initial) {
            match turn {
                0 => *saved = initial,
                1 => *saved = !initial,
                _ if turn.is_multiple_of(2) => {
                    if *best != Value::Unset {
                        *saved = *best == Value::True;
                    }
                }
                _ => *saved = initial ^ (turn % 4 == 1),
            }
            *best = Value::Unset;
        }
        self.target.fill(Value::Unset);
        self.target_len = 0;
        self.best_len = 0;
    }
}
