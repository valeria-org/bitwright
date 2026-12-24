//! Bounded variable elimination (Eén and Biere, "Effective Preprocessing in SAT through
//! Variable and Clause Elimination", 2005): the clauses of a variable are replaced by their
//! resolvents where these are not more than a bound. If some of the clauses define the
//! variable as a gate, only resolvents of one of them with one of the others are needed: the
//! rest follow from these.
//!
//! The clauses taken away go to [`Removed`](super::removed::Removed), which gives the
//! variable its value back in a model and brings it back if it is mentioned again.

use super::arena::Cref;
use super::subsume::{Covers, Marks};
use super::{Lit, Reason, Solver, Value, Var};

/// A clause of the variable being eliminated.
#[derive(Copy, Clone)]
enum Of {
    /// By its other literal.
    Binary(Lit),
    Long(Cref),
}

#[derive(Copy, Clone)]
enum Fresh {
    Binary(Lit, Lit),
    Long(Cref),
}

/// A variable with more clauses of one sign is not tried.
const MAX_OCCURRENCES: usize = 1000;
/// Nor is one with a longer clause; nor does a longer resolvent come in.
const MAX_LENGTH: usize = 100;
/// The most clauses an elimination may add beyond those it takes away.
const MAX_BOUND: usize = 16;

struct Work {
    /// Irredundant clauses of the arena, by literal. Deleted ones, and clauses that lost the
    /// literal, are dropped when met.
    under: Vec<Vec<Cref>>,
    marks: Marks,
    /// New and shortened clauses, to compare with others.
    fresh: Vec<Fresh>,
    queue: Queue,
    /// Scratch: the clauses of the variable by sign, with whether they define it as a gate;
    /// one of them without it; and its resolvents one after another.
    sides: [Vec<(Of, bool)>; 2],
    first: Vec<Lit>,
    resolvents: Vec<Lit>,
    ends: Vec<usize>,
}

const NONE: u32 = u32::MAX;

/// Variables by the number of resolvents they may give, least first: a binary heap, and the
/// place of each variable in it.
struct Queue {
    heap: Vec<(usize, Var)>,
    index: Vec<u32>,
}

impl Queue {
    /// Makes a heap of what was pushed.
    fn order(&mut self) {
        // (A sorted vector is one.)
        self.heap.sort_unstable();
        for (at, &(_, v)) in self.heap.iter().enumerate() {
            self.index[v as usize] = at as u32;
        }
    }

    /// Puts `v` in, or moves it if it is there.
    fn put(&mut self, score: usize, v: Var) {
        let at = match self.index[v as usize] {
            NONE => {
                self.heap.push((score, v));
                self.heap.len() - 1
            }
            at => at as usize,
        };
        self.heap[at] = (score, v);
        let at = self.up(at);
        self.down(at);
    }

    fn pop(&mut self) -> Option<(usize, Var)> {
        let last = self.heap.pop()?;
        let top = match self.heap.first_mut() {
            Some(top) => {
                let top = core::mem::replace(top, last);
                self.down(0);
                top
            }
            None => last,
        };
        self.index[top.1 as usize] = NONE;
        Some(top)
    }

    fn up(&mut self, mut at: usize) -> usize {
        let e = self.heap[at];
        while at > 0 && e < self.heap[(at - 1) / 2] {
            self.set(at, self.heap[(at - 1) / 2]);
            at = (at - 1) / 2;
        }
        self.set(at, e);
        at
    }

    fn down(&mut self, mut at: usize) {
        let e = self.heap[at];
        while let Some(&(mut child)) = self.heap.get(2 * at + 1) {
            let mut to = 2 * at + 1;
            if let Some(&right) = self.heap.get(to + 1)
                && right < child
            {
                (child, to) = (right, to + 1);
            }
            if e <= child {
                break;
            }
            self.set(at, child);
            at = to;
        }
        self.set(at, e);
    }

    fn set(&mut self, at: usize, e: (usize, Var)) {
        self.heap[at] = e;
        self.index[e.1 as usize] = at as u32;
    }
}

impl Solver {
    /// Eliminates variables for about `limit` ticks: whether it tried them all. At level 0,
    /// propagated, with no fixed literal in a clause.
    pub(super) fn eliminate(&mut self, limit: u64) -> bool {
        let from = self.trail.len();
        // Learned clauses are left alone, and those with a removed variable deleted after.
        self.unwatch_all();
        let mut count = vec![0u32; self.lists.len()];
        for &c in &self.irredundant {
            for l in self.arena.lits(c) {
                count[l.0 as usize] += 1;
            }
        }
        let mut w = Work {
            under: (count.iter())
                .map(|&n| Vec::with_capacity(n as usize))
                .collect(),
            marks: Marks::over(self.lists.len()),
            fresh: Vec::new(),
            queue: Queue {
                heap: Vec::new(),
                index: vec![NONE; self.lists.len() / 2],
            },
            sides: [Vec::new(), Vec::new()],
            first: Vec::new(),
            resolvents: Vec::new(),
            ends: Vec::new(),
        };
        for &c in &self.irredundant {
            self.ticks += 1;
            for l in self.arena.lits(c) {
                w.under[l.0 as usize].push(c);
            }
        }
        for v in 0..self.num_vars() {
            if self.may_go(v) {
                let score = self.occurrence_score(&w, v);
                w.queue.heap.push((score, v));
            }
        }
        w.queue.order();
        // (What this took is not of the variables' making.)
        let stop = self.ticks + limit;
        while let Some((score, v)) = w.queue.pop() {
            if self.ticks >= stop || self.unsat {
                break;
            }
            if !self.may_go(v) {
                continue;
            }
            // (A clause that came in since does not move a variable in the queue.)
            let now = self.occurrence_score(&w, v);
            if now > score {
                w.queue.put(now, v);
                continue;
            }
            self.upkeep.changed[v as usize] = false;
            self.try_eliminate(&mut w, v);
            self.compare_fresh(&mut w);
        }
        let all = self.ticks < stop;
        if all && !self.unsat && self.upkeep.bound < MAX_BOUND {
            // Every variable was tried: next time a little more is allowed.
            self.upkeep.bound = (self.upkeep.bound * 2).max(1);
            self.upkeep.changed.fill(true);
        }
        // What is left has no removed variable but in learned clauses.
        if !self.removed.is_empty() {
            let mut learnt = core::mem::take(&mut self.learnt);
            learnt.retain(|&c| {
                let gone = (self.arena.lits(c).iter()).any(|l| self.removed.contains(l.var()));
                if gone {
                    self.delete_clause(c);
                }
                !gone
            });
            self.learnt = learnt;
            for i in 0..self.lists.len() {
                let gone_here = self.removed.contains(Lit(i as u32).var());
                let list = &mut self.lists[i].bins;
                let binaries = &mut self.binaries;
                let removed = &self.removed;
                list.retain(|b| {
                    let keep = !gone_here && !removed.contains(b.lit().var());
                    binaries[usize::from(b.learnt())] -= usize::from(!keep);
                    keep
                });
            }
        }
        self.drop_garbage();
        self.watch_all(from);
        all
    }

    fn occurrence_score(&self, w: &Work, v: Var) -> usize {
        let of = |l: Lit| w.under[l.0 as usize].len() + self.lists[(!l).0 as usize].bins.len();
        let (a, b) = (of(Lit::pos(v)), of(Lit::neg(v)));
        a * b
    }

    /// Whether `v` is there, open, and has not been tried with the clauses it has now.
    fn may_go(&self, v: Var) -> bool {
        self.upkeep.changed[v as usize]
            && !self.removed.contains(v)
            && self.values[v as usize][0] == Value::Unset
    }

    fn enqueue(&self, w: &mut Work, v: Var) {
        if self.may_go(v) {
            w.queue.put(self.occurrence_score(w, v), v);
        }
    }

    /// The irredundant clauses with literal `l` go to `side`: `false` if there are too many,
    /// or a very long one.
    fn collect_side(&mut self, w: &mut Work, l: Lit, side: usize) -> bool {
        let out = &mut w.sides[side];
        out.clear();
        let bins = &self.lists[(!l).0 as usize].bins;
        self.ticks += 1 + (bins.len() as u64 >> 4);
        for b in bins {
            let x = b.lit();
            if !b.learnt()
                && !self.removed.contains(x.var())
                && self.values[x.var() as usize][0] == Value::Unset
            {
                out.push((Of::Binary(x), false));
            }
        }
        let arena = &self.arena;
        let mut long = false;
        w.under[l.0 as usize].retain(|&c| {
            self.ticks += 1;
            if arena.is_garbage(c) || !arena.lits(c).contains(&l) {
                return false;
            }
            long |= arena.len(c) > MAX_LENGTH;
            out.push((Of::Long(c), false));
            true
        });
        !long && out.len() <= MAX_OCCURRENCES
    }

    /// Eliminates `v` if that adds few enough clauses.
    fn try_eliminate(&mut self, w: &mut Work, v: Var) {
        let x = Lit::pos(v);
        if !self.collect_side(w, x, 0) || !self.collect_side(w, !x, 1) {
            return;
        }
        let gate = self.find_gate(w, x);
        let most = w.sides[0].len() + w.sides[1].len() + self.upkeep.bound;
        w.resolvents.clear();
        w.ends.clear();
        for &(p, p_defines) in &w.sides[0] {
            w.first.clear();
            for_each_other(self, p, x, |l| w.first.push(l));
            w.marks.set(&w.first, true);
            let mut fits = true;
            for &(q, q_defines) in &w.sides[1] {
                if gate && p_defines == q_defines {
                    continue;
                }
                self.ticks += 1;
                let start = w.resolvents.len();
                let mut tautology = false;
                for_each_other(self, q, !x, |l| {
                    tautology |= w.marks.has(!l);
                    if !w.marks.has(l) {
                        w.resolvents.push(l);
                    }
                });
                if tautology {
                    w.resolvents.truncate(start);
                    continue;
                }
                w.resolvents.extend_from_slice(&w.first);
                w.ends.push(w.resolvents.len());
                if w.resolvents.len() - start > MAX_LENGTH || w.ends.len() > most {
                    fits = false;
                    break;
                }
            }
            w.marks.set(&w.first, false);
            if !fits {
                return;
            }
        }
        self.replace_by_resolvents(w, x);
    }

    /// Marks the clauses that define `x` as an and, an or, an exclusive or or a multiplexer
    /// of other variables: whether there are any.
    fn find_gate(&mut self, w: &mut Work, x: Lit) -> bool {
        // y = l1 ∧ .. ∧ lk: ¬y ∨ li for each i, and y ∨ ¬l1 ∨ .. ∨ ¬lk.
        for s in 0..2 {
            let y = if s == 0 { x } else { !x };
            let Work { sides, marks, .. } = w;
            let (base, inputs) = {
                let [a, b] = sides;
                if s == 0 { (a, b) } else { (b, a) }
            };
            let partner = |of: &(Of, bool)| match of.0 {
                Of::Binary(l) => Some(l),
                Of::Long(_) => None,
            };
            for l in inputs.iter().filter_map(partner) {
                marks.set(&[l], true);
            }
            let found = (base.iter()).position(|&(of, _)| {
                self.ticks += 1;
                let mut all = true;
                for_each_other(self, of, y, |l| all &= marks.has(!l));
                all
            });
            for l in inputs.iter().filter_map(partner) {
                marks.set(&[l], false);
            }
            if let Some(i) = found {
                base[i].1 = true;
                for_each_other(self, base[i].0, y, |l| marks.set(&[!l], true));
                for of in inputs.iter_mut() {
                    if let Of::Binary(l) = of.0
                        && marks.has(l)
                    {
                        // Once each, should a clause be there twice.
                        marks.set(&[l], false);
                        of.1 = true;
                    }
                }
                return true;
            }
        }
        // x = (c ? t : e): ¬x ∨ ¬c ∨ t, ¬x ∨ c ∨ e, x ∨ ¬c ∨ ¬t, x ∨ c ∨ ¬e.
        let ternary = |s: &[(Of, bool)], y: Lit| -> Vec<(usize, Lit, Lit)> {
            (s.iter().enumerate())
                .filter_map(|(i, &(of, _))| match of {
                    Of::Long(c) => match *self.arena.lits(c) {
                        [a, b, d] => Some(if a == y {
                            (i, b, d)
                        } else if b == y {
                            (i, a, d)
                        } else {
                            (i, a, b)
                        }),
                        _ => None,
                    },
                    Of::Binary(_) => None,
                })
                .collect()
        };
        let (pos, neg) = (ternary(&w.sides[0], x), ternary(&w.sides[1], !x));
        if pos.len() < 2 || neg.len() < 2 || neg.len() > 64 || pos.len() > 64 {
            return false;
        }
        self.ticks += (neg.len() * neg.len()) as u64 / 8;
        let with = |a: Lit, b: Lit| {
            (pos.iter())
                .find(|&&(_, p, q)| (p, q) == (a, b) || (p, q) == (b, a))
                .map(|&(i, ..)| i)
        };
        for (k, &(i, a, b)) in neg.iter().enumerate() {
            for &(j, d, f) in &neg[k + 1..] {
                for (c, t) in [(!a, b), (!b, a)] {
                    let e = if d == c {
                        f
                    } else if f == c {
                        d
                    } else {
                        continue;
                    };
                    if let (Some(m), Some(n)) = (with(!c, !t), with(c, !e)) {
                        w.sides[1][i].1 = true;
                        w.sides[1][j].1 = true;
                        w.sides[0][m].1 = true;
                        w.sides[0][n].1 = true;
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Removes the variable of `x`: its clauses are kept aside, and the resolvents come in.
    /// (The proof is not told that the clauses go: they may come back.)
    fn replace_by_resolvents(&mut self, w: &mut Work, x: Lit) {
        self.removed.begin(x.var());
        self.order.remove(x.var());
        let mut start = 0;
        for i in 0..w.ends.len() {
            let lits = &w.resolvents[start..w.ends[i]];
            if let Some(p) = &mut self.proof {
                p.push(super::Step::Add(lits.to_vec()));
            }
            start = w.ends[i];
        }
        for (s, y) in [(0, x), (1, !x)] {
            for k in 0..w.sides[s].len() {
                match w.sides[s][k].0 {
                    Of::Binary(l) => {
                        self.removed.push(y, [y, l].into_iter());
                        self.lost(w, l.var());
                    }
                    Of::Long(c) => {
                        self.removed.push(y, self.arena.lits(c).iter().copied());
                        self.arena.delete(c);
                        for k in super::propagate::others(&self.arena.words, c) {
                            self.lost(w, self.arena.words[k].var());
                        }
                    }
                }
            }
        }
        let from = self.trail.len();
        let mut start = 0;
        for i in 0..w.ends.len() {
            w.first.clear();
            w.first.extend_from_slice(&w.resolvents[start..w.ends[i]]);
            start = w.ends[i];
            let lits = core::mem::take(&mut w.first);
            self.add_between(w, &lits);
            w.first = lits;
        }
        self.settle(w, from);
    }

    /// An irredundant clause with `v` went.
    fn lost(&mut self, w: &mut Work, v: Var) {
        self.upkeep.changed[v as usize] = true;
        self.enqueue(w, v);
    }

    /// Adds a clause that was logged, while there are no watches.
    fn add_between(&mut self, w: &mut Work, lits: &[Lit]) {
        match *lits {
            [] => self.unsat = true,
            [l] => match self.value(l) {
                Value::True => {}
                Value::False => self.contradiction(),
                Value::Unset => self.assign(l, Reason::NONE),
            },
            [a, b] => {
                self.note_new(lits);
                self.add_binary(a, b, false);
                w.fresh.push(Fresh::Binary(a, b));
            }
            _ => {
                self.note_new(lits);
                let c = self.arena.push(lits, false, 0);
                self.irredundant.push(c);
                for l in lits {
                    w.under[l.0 as usize].push(c);
                }
                w.fresh.push(Fresh::Long(c));
            }
        }
    }

    /// Propagates what was fixed since place `at` of the trail through the irredundant
    /// clauses, which lose fixed literals.
    fn settle(&mut self, w: &mut Work, mut at: usize) {
        while at < self.trail.len() && !self.unsat {
            let l = self.trail[at];
            at += 1;
            for k in 0..self.lists[l.0 as usize].bins.len() {
                let q = self.lists[l.0 as usize].bins[k].lit();
                if self.removed.contains(q.var()) {
                    continue;
                }
                match self.value(q) {
                    Value::True => {}
                    Value::False => return self.contradiction(),
                    Value::Unset => {
                        self.log_add(&[q]);
                        self.assign(q, Reason::NONE);
                    }
                }
            }
            for c in core::mem::take(&mut w.under[l.0 as usize]) {
                self.ticks += 1;
                if !self.arena.is_garbage(c) && self.arena.lits(c).contains(&l) {
                    self.delete_clause(c);
                    for k in super::propagate::others(&self.arena.words, c) {
                        self.enqueue(w, self.arena.words[k].var());
                    }
                }
            }
            for c in core::mem::take(&mut w.under[(!l).0 as usize]) {
                self.ticks += 1;
                if !self.arena.is_garbage(c) && self.arena.lits(c).contains(&!l) {
                    self.shorten_between(w, c, !l);
                }
            }
        }
    }

    /// Takes the literal `l` out of clause `c`, while there are no watches.
    fn shorten_between(&mut self, w: &mut Work, c: Cref, l: Lit) {
        let lits: Vec<Lit> = (self.arena.lits(c).iter().copied())
            .filter(|&x| x != l)
            .collect();
        self.note_lost(c);
        self.log_add(&lits);
        self.log_clause_deleted(c);
        if let [_, _] = lits[..] {
            self.arena.delete(c);
            self.add_between(w, &lits);
        } else {
            self.note_new(&lits);
            self.arena.lits_mut(c)[..lits.len()].copy_from_slice(&lits);
            self.arena.truncate(c, lits.len());
            self.arena.set_tried(c, false);
            w.fresh.push(Fresh::Long(c));
        }
        for x in &lits {
            self.enqueue(w, x.var());
        }
        self.enqueue(w, l.var());
    }

    /// Subsumes and shortens other irredundant clauses by the new ones.
    fn compare_fresh(&mut self, w: &mut Work) {
        while let Some(f) = w.fresh.pop() {
            let lits = match f {
                Fresh::Binary(a, b) => vec![a, b],
                Fresh::Long(c) if self.arena.is_garbage(c) => continue,
                Fresh::Long(c) => self.arena.lits(c).to_vec(),
            };
            if lits
                .iter()
                .any(|&l| self.value(l) != Value::Unset || self.removed.contains(l.var()))
            {
                continue;
            }
            let around = |l: Lit| w.under[l.0 as usize].len() + w.under[(!l).0 as usize].len();
            let rare = (lits.iter().copied().min_by_key(|&l| around(l))).expect("not empty");
            if around(rare) > MAX_OCCURRENCES {
                continue;
            }
            for at in [rare, !rare] {
                for k in 0..w.under[at.0 as usize].len() {
                    let d = w.under[at.0 as usize][k];
                    self.ticks += 1;
                    if self.arena.is_garbage(d)
                        || self.arena.len(d) < lits.len()
                        || matches!(f, Fresh::Long(c) if c == d)
                    {
                        continue;
                    }
                    w.marks.set(self.arena.lits(d), true);
                    let found = w.marks.covered_by(&lits);
                    w.marks.set(self.arena.lits(d), false);
                    match found {
                        Covers::No => {}
                        Covers::All => {
                            self.delete_clause(d);
                            for k in super::propagate::others(&self.arena.words, d) {
                                self.enqueue(w, self.arena.words[k].var());
                            }
                        }
                        Covers::But(l) => self.shorten_between(w, d, l),
                    }
                }
            }
        }
    }
}

/// The literals of a clause of the variable of `x` but for `x`.
fn for_each_other(s: &Solver, of: Of, x: Lit, mut f: impl FnMut(Lit)) {
    match of {
        Of::Binary(l) => f(l),
        Of::Long(c) => (s.arena.lits(c).iter().copied())
            .filter(|&l| l != x)
            .for_each(f),
    }
}
