//! The clause database: which learned clauses are kept, and compaction of the arena.

use super::arena::Cref;
use super::{Because, Bin, Lists, Lit, Reason, Solver, Step, TIER1, Value, Watch};

/// Learned clauses of at most this glue are never deleted in the opening.
pub(super) const OPENING_TIER: u32 = 2;

/// How much the learned clauses took part in conflicts, the last ones most. The opening alone
/// chooses by it, among clauses of equal glue (Eén and Sörensson, "An Extensible SAT-solver",
/// 2003).
#[derive(Clone)]
pub(super) struct ClauseActivity {
    /// Of each clause of [`Solver::learnt`], whose places in the arena ascend meanwhile.
    pub(super) of: Vec<f32>,
    bump: f32,
}

impl Default for ClauseActivity {
    fn default() -> Self {
        ClauseActivity {
            of: Vec::new(),
            bump: 1.0,
        }
    }
}

impl ClauseActivity {
    /// After a conflict: later ones count more.
    pub(super) fn decay(&mut self) {
        self.bump /= 0.999;
    }
}

impl Solver {
    /// A learned clause took part in a conflict of the opening.
    pub(super) fn bump_clause(&mut self, c: Cref) {
        let activity = &mut self.activity;
        let at = (self.learnt.binary_search(&c)).expect("learned clauses are in order");
        activity.of[at] += activity.bump;
        if activity.of[at] > 1e20 {
            for a in &mut activity.of {
                *a *= 1e-20;
            }
            activity.bump *= 1e-20;
        }
    }

    /// [`reduce`](Self::reduce) in the opening: half of the clauses go, those of most glue, and
    /// of equals the least active.
    pub(super) fn reduce_opening(&mut self) {
        debug_assert_eq!(self.activity.of.len(), self.learnt.len());
        let keep = OPENING_TIER;
        #[cfg(test)]
        // (Small formulas have no clauses of more.)
        let keep = if self.stressed { 0 } else { keep };
        let mut idle: Vec<(u32, f32, Cref)> = (self.learnt.iter().zip(&self.activity.of))
            .map(|(&c, &active)| (self.arena.glue(c), active, c))
            .filter(|&(glue, ..)| glue > keep)
            .collect();
        // (Of equals the oldest goes first.)
        idle.sort_unstable_by(|a, b| {
            (b.0.cmp(&a.0))
                .then(a.1.total_cmp(&b.1))
                .then(a.2.cmp(&b.2))
        });
        for &(_, _, c) in &idle[..idle.len() / 2] {
            if !self.locked(c) {
                self.delete_clause(c);
            }
        }
        let mut kept = self.learnt.iter().map(|&c| !self.arena.is_garbage(c));
        (self.activity.of).retain(|_| kept.next().expect("one for each clause"));
        self.learnt.retain(|&c| !self.arena.is_garbage(c));
        self.collect_if_wasteful();
    }

    /// Logs a clause that follows from those before it by unit propagation.
    pub(super) fn log_add(&mut self, lits: &[Lit]) {
        if let Some(p) = &mut self.proof {
            p.push(Step::Add(lits.to_vec()));
        }
    }

    pub(super) fn log_delete(&mut self, lits: &[Lit]) {
        if let Some(p) = &mut self.proof {
            p.push(Step::Delete(lits.to_vec()));
        }
    }

    /// Deletes a clause that is not a reason above level 0.
    pub(super) fn delete_clause(&mut self, c: Cref) {
        self.note_lost(c);
        if let Some(p) = &mut self.proof {
            let lits = self.arena.lits(c);
            // A clause that holds at level 0 takes no part in propagation. A checker may use
            // it as the reason of a literal there, and would have to start again without it.
            let held = lits.iter().any(|&l| {
                self.values[l.var() as usize][usize::from(l.is_neg())] == Value::True
                    && self.vars[l.var() as usize].level == 0
            });
            if !held {
                p.push(Step::Delete(lits.to_vec()));
            }
        }
        self.arena.delete(c);
    }

    /// An irredundant clause goes, or gets shorter: elimination may pay now for its variables.
    pub(super) fn note_lost(&mut self, c: Cref) {
        if !self.arena.is_learnt(c) {
            for l in self.arena.lits(c) {
                self.upkeep.changed[l.var() as usize] = true;
            }
        }
    }

    /// A clause is added or gets shorter: it may subsume or shorten others.
    pub(super) fn note_new(&mut self, lits: &[Lit]) {
        for l in lits {
            self.upkeep.fresh[l.var() as usize] = true;
        }
    }

    /// Whether `c` is the reason of a literal on the trail.
    pub(super) fn locked(&self, c: Cref) -> bool {
        // (Propagation leaves the implied literal in one of the watched places.)
        self.arena.lits(c)[..2].iter().any(|&l| {
            self.value(l) == Value::True && self.vars[l.var() as usize].reason == Reason::clause(c)
        })
    }

    /// Deletes three quarters of the learned clauses that were not used lately, those of the
    /// highest glue and then length first. A clause of glue up to [`TIER1`] is always kept.
    pub(super) fn reduce(&mut self) {
        let mut out = core::mem::take(&mut self.learnt);
        let mut idle: Vec<(u32, u32, Cref)> = Vec::new();
        for &c in &out {
            if self.arena.glue(c) <= TIER1 {
                continue;
            }
            match self.arena.used(c) {
                0 if !self.locked(c) => {
                    idle.push((self.arena.glue(c), self.arena.len(c) as u32, c));
                }
                0 => {}
                used => self.arena.set_used(c, used - 1),
            }
        }
        // (Of equals the oldest goes first.)
        idle.sort_unstable_by(|a, b| (b.0, b.1).cmp(&(a.0, a.1)).then(a.2.cmp(&b.2)));
        for &(_, _, c) in &idle[..idle.len() * 3 / 4] {
            self.delete_clause(c);
        }
        out.retain(|&c| !self.arena.is_garbage(c));
        self.learnt = out;
        self.collect_if_wasteful();
    }

    pub(super) fn collect_if_wasteful(&mut self) {
        if self.arena.wasted * 4 > self.arena.words.len() {
            self.collect();
        }
    }

    /// Compacts the arena: every list of clauses, watch and reason follows. The clauses are
    /// laid out in the order in which the watch lists of recently bumped variables meet them.
    pub(super) fn collect(&mut self) {
        self.ticks += self.arena.words.len() as u64 / 16;
        let mut to = Vec::with_capacity(self.arena.words.len() - self.arena.wasted);
        if self.pace.opening.is_some() {
            // The learned clauses stay in order, by which their activities are found.
            for &c in self.irredundant.iter().chain(&self.learnt) {
                self.arena.move_to(c, &mut to);
            }
        }
        let mut order: Vec<u32> = (0..self.num_vars()).collect();
        order.sort_unstable_by_key(|&v| core::cmp::Reverse(self.order.stamp(v)));
        for v in order {
            for l in [v << 1, v << 1 | 1] {
                self.lists[l as usize].longs.retain_mut(|w| {
                    match self.arena.move_to(w.clause, &mut to) {
                        Some(c) => {
                            w.clause = c;
                            true
                        }
                        None => false,
                    }
                });
            }
        }
        for list in [&mut self.irredundant, &mut self.learnt] {
            list.retain_mut(|c| match self.arena.move_to(*c, &mut to) {
                Some(at) => {
                    *c = at;
                    true
                }
                None => false,
            });
        }
        for l in &self.trail {
            let a = &mut self.vars[l.var() as usize];
            if let Because::Clause(c) = a.reason.why() {
                // (A deleted reason is one of level 0, where none is asked for.)
                a.reason = (self.arena.move_to(c, &mut to)).map_or(Reason::NONE, Reason::clause);
            }
        }
        self.arena.words = to;
        self.arena.wasted = 0;
    }

    /// At level 0 and propagated: deletes the clauses that hold and the literals that are
    /// false, if any variable was fixed since the last time.
    pub(super) fn simplify(&mut self) {
        debug_assert!(self.trail_lim.is_empty() && self.qhead == self.trail.len());
        if self.simplified == self.trail.len() {
            return;
        }
        // The clauses that fixed these literals may go.
        for i in self.simplified..self.trail.len() {
            let l = self.trail[i];
            if self.vars[l.var() as usize].reason != Reason::NONE {
                self.vars[l.var() as usize].reason = Reason::NONE;
                self.log_add(&[l]);
            }
        }
        self.simplified = self.trail.len();
        let mut buffer = core::mem::take(&mut self.clause_buffer);
        for k in 0..2 {
            let mut list = core::mem::take(self.clauses_mut(k));
            list.retain(|&c| {
                let lits = self.arena.lits(c);
                self.ticks += 1;
                let mut open = 0;
                for &l in lits {
                    match self.value(l) {
                        Value::True => {
                            self.delete_clause(c);
                            return false;
                        }
                        Value::Unset => open += 1,
                        Value::False => {}
                    }
                }
                if open == lits.len() {
                    return true;
                }
                // Both watched literals are open: one false after propagation would mean that
                // the other holds. So the watches stay as they are.
                debug_assert!(lits[..2].iter().all(|&l| self.value(l) == Value::Unset));
                buffer.clear();
                buffer.extend(lits.iter().filter(|&&l| self.value(l) == Value::Unset));
                self.note_lost(c);
                self.log_add(&buffer);
                self.log_clause_deleted(c);
                if let [a, b] = buffer[..] {
                    let learnt = self.arena.is_learnt(c);
                    self.arena.delete(c);
                    self.add_binary(a, b, learnt);
                    return false;
                }
                self.arena.lits_mut(c)[..open].copy_from_slice(&buffer);
                self.arena.truncate(c, open);
                true
            });
            *self.clauses_mut(k) = list;
        }
        self.clause_buffer = buffer;
        // A binary clause with a fixed literal holds.
        for i in 0..self.lists.len() {
            let mut bins = core::mem::take(&mut self.lists[i].bins);
            if self.value(Lit(i as u32)) == Value::Unset {
                bins.retain(|b: &Bin| {
                    let keep = self.value(b.lit()) == Value::Unset;
                    self.binaries[usize::from(b.learnt())] -= usize::from(!keep);
                    keep
                });
                self.lists[i].bins = bins;
            } else {
                for b in &bins {
                    self.binaries[usize::from(b.learnt())] -= 1;
                }
                self.lists[i] = Lists::default();
            }
        }
    }

    /// Takes the clauses deleted since out of the lists of clauses.
    pub(super) fn drop_garbage(&mut self) {
        let arena = &self.arena;
        self.irredundant.retain(|&c| !arena.is_garbage(c));
        self.learnt.retain(|&c| !arena.is_garbage(c));
    }

    pub(super) fn clauses_mut(&mut self, k: usize) -> &mut Vec<Cref> {
        if k == 0 {
            &mut self.irredundant
        } else {
            &mut self.learnt
        }
    }

    /// Puts `lits`, some of clause `c`'s literals, in the place of `c`: what follows from it by
    /// unit propagation. There are two at least, and the first two can be watched: neither is
    /// false. Whether `c` is still a clause of the arena (a binary one moves to the lists).
    pub(super) fn replace(&mut self, c: Cref, lits: &[Lit]) -> bool {
        debug_assert!(lits.len() >= 2 && lits.len() < self.arena.len(c));
        self.note_lost(c);
        self.note_new(lits);
        self.log_add(lits);
        self.log_clause_deleted(c);
        if let &[a, b] = lits {
            let learnt = self.arena.is_learnt(c);
            self.arena.delete(c);
            self.add_binary(a, b, learnt);
            return false;
        }
        for k in 0..2 {
            let w = self.arena.lits(c)[k];
            let watches = &mut self.lists[(!w).0 as usize].longs;
            self.ticks += watches.len() as u64 >> 3;
            watches.retain(|x| x.clause != c);
        }
        self.arena.lits_mut(c)[..lits.len()].copy_from_slice(lits);
        self.arena.truncate(c, lits.len());
        self.watch(c);
        true
    }

    /// Watches the first two literals of `c`.
    pub(super) fn watch(&mut self, c: Cref) {
        let [a, b] = [self.arena.lits(c)[0], self.arena.lits(c)[1]];
        for (w, blocker) in [(a, b), (b, a)] {
            (self.lists[(!w).0 as usize].longs).push(Watch { clause: c, blocker });
        }
    }

    pub(super) fn log_clause_deleted(&mut self, c: Cref) {
        if let Some(p) = &mut self.proof {
            p.push(Step::Delete(self.arena.lits(c).to_vec()));
        }
    }
}
