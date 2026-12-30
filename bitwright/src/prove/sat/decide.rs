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
    heap: Vec<Entry>,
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
    /// `n` more variables, unassigned: the last of the heap, in front of the queue.
    pub(super) fn add(&mut self, n: u32) {
        let from = self.scores.len() as u32;
        let vars = from..from + n;
        self.scores.resize(vars.end as usize, 0.0);
        // (No activity is less than theirs, and they were made last.)
        let at = self.heap.len() as u32;
        self.index.extend(at..at + n);
        self.heap.extend(vars.clone().map(|v| (0.0, v)));
        self.links.resize(vars.end as usize, [NIL; 2]);
        self.stamps.resize(vars.end as usize, 0);
        for v in vars {
            self.enqueue(v);
            self.search = v;
        }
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
            let (a, b) = ((self.scores[a as usize], a), (self.scores[b as usize], b));
            if self.mode == Mode::Opening {
                by_activity(a, b)
            } else {
                by_activity_and_age(a, b)
            }
        }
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
    fn up(&mut self, i: usize) -> usize {
        if self.mode == Mode::Opening {
            self.up_by(i, by_activity)
        } else {
            self.up_by(i, by_activity_and_age)
        }
    }

    fn down(&mut self, i: usize) {
        if self.mode == Mode::Opening {
            self.down_by(i, by_activity);
        } else {
            self.down_by(i, by_activity_and_age);
        }
    }

    #[inline]
    fn up_by(&mut self, mut i: usize, first: impl Fn(Entry, Entry) -> bool) -> usize {
        let e = self.heap[i];
        while i > 0 {
            let parent = (i - 1) / 2;
            let p = self.heap[parent];
            if !first(e, p) {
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

    #[inline]
    fn down_by(&mut self, mut i: usize, first: impl Fn(Entry, Entry) -> bool) {
        let heap = &mut self.heap[..];
        let e = heap[i];
        while let Some(&[l, r]) = heap.get(2 * i + 1..2 * i + 3) {
            // Which child is as good as random: added, not branched on.
            let at = 2 * i + 1 + usize::from(first(r, l));
            let c = heap[at];
            if !first(c, e) {
                break;
            }
            heap[i] = c;
            self.index[c.1 as usize] = i as u32;
            i = at;
        }
        // An only child is the last of the heap.
        if 2 * i + 2 == heap.len() {
            let c = heap[2 * i + 1];
            if first(c, e) {
                heap[i] = c;
                self.index[c.1 as usize] = i as u32;
                i = 2 * i + 1;
            }
        }
        heap[i] = e;
        self.index[e.1 as usize] = i as u32;
    }
}

/// An entry of the heap: a variable by its activity.
type Entry = (f64, Var);

/// The heap's order in the opening: of equals, neither is first.
fn by_activity(a: Entry, b: Entry) -> bool {
    a.0 > b.0
}

/// The heap's order in stable mode: of equals, the one made first is. In a circuit those are its
/// inputs, and what they imply follows without a decision.
fn by_activity_and_age(a: Entry, b: Entry) -> bool {
    a.0 > b.0 || a.0 == b.0 && a.1 < b.1
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::Rng;

    /// The heap as it is told in a textbook. Which of equally active variables is decided first
    /// is a matter of where it puts them, and with that the work of every search is.
    #[derive(Default)]
    struct Plain(Vec<Entry>);

    impl Plain {
        fn up(&mut self, mut i: usize, first: fn(Entry, Entry) -> bool) {
            while i > 0 && first(self.0[i], self.0[(i - 1) / 2]) {
                self.0.swap(i, (i - 1) / 2);
                i = (i - 1) / 2;
            }
        }
        fn pop(&mut self, first: fn(Entry, Entry) -> bool) -> Var {
            let (_, top) = self.0.swap_remove(0);
            let mut i = 0;
            loop {
                let mut c = 2 * i + 1;
                if c + 1 < self.0.len() && first(self.0[c + 1], self.0[c]) {
                    c += 1;
                }
                if c >= self.0.len() || !first(self.0[c], self.0[i]) {
                    return top;
                }
                self.0.swap(i, c);
                i = c;
            }
        }
    }

    #[test]
    fn equally_active_variables_are_decided_in_the_order_of_a_plain_heap() {
        for (mode, first) in [
            (Mode::Opening, by_activity as fn(Entry, Entry) -> bool),
            (Mode::Stable, by_activity_and_age),
        ] {
            let mut rng = Rng(0x4ea9);
            let mut order = Order {
                mode,
                ..Order::default()
            };
            let mut plain = Plain::default();
            let mut values: Vec<[Value; 2]> = Vec::new();
            for _ in 0..30_000 {
                match rng.below(8) {
                    0 if values.len() < 300 => {
                        let n = rng.below(20) as u32;
                        order.add(n);
                        for _ in 0..n {
                            plain.0.push((0.0, values.len() as u32));
                            plain.up(plain.0.len() - 1, first);
                            values.push([Value::Unset; 2]);
                        }
                    }
                    // (Few activities: most are equal to others.)
                    1..=3 if !values.is_empty() => {
                        let v = rng.below(values.len() as u64) as u32;
                        if order.score(v) < 5.0 {
                            order.bump_score(v);
                            if let Some(at) = plain.0.iter().position(|e| e.1 == v) {
                                plain.0[at].0 += 1.0;
                                plain.up(at, first);
                            }
                        }
                    }
                    4 | 5 => {
                        let v = order.take(&values);
                        assert_eq!(v, (!plain.0.is_empty()).then(|| plain.pop(first)));
                        if let Some(v) = v {
                            values[v as usize] = [Value::True, Value::False];
                        }
                    }
                    _ if !values.is_empty() => {
                        let v = rng.below(values.len() as u64) as u32;
                        if values[v as usize][0] != Value::Unset {
                            values[v as usize] = [Value::Unset; 2];
                            order.unassigned(&[Lit::pos(v)]);
                            plain.0.push((order.score(v), v));
                            plain.up(plain.0.len() - 1, first);
                        }
                    }
                    _ => {}
                }
                assert_eq!(order.heap, plain.0);
            }
        }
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
    pub(super) fn add(&mut self, n: usize) {
        let len = self.saved.len() + n;
        self.saved.resize(len, false);
        self.initial.resize(len, false);
        self.target.resize(len, Value::Unset);
        self.best.resize(len, Value::Unset);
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
