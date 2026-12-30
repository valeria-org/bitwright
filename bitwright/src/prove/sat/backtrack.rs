//! Backtracking. After a conflict high above the level its learned clause belongs to, undoing
//! all levels between would have the search make most of them again. Chronological
//! backtracking (Nadel and Ryvchin, "Chronological Backtracking", 2018; Möhle and Biere,
//! "Backing Backtracking", 2019) undoes only the last one, and puts the asserted literal on
//! the trail with its own, lower, level.
//!
//! So a level's part of the trail may have literals of lower levels ([`Solver::mixed`]).
//! They stay when it is undone, and are propagated again. A literal of level 0 is never put
//! above it: the trail up to the first decision is what is fixed.
//!
//! A theory follows the trail from its end, so there the levels have to stay in order. The
//! literal then gets the level it is put on, and when that one is undone but not the lower one
//! it belongs to, it is assigned once more ([`Solver::reinstate`]).

use super::{Conflict, Lit, ORDERED, Reason, Solver, Value};

/// Conflicts this many levels above the one of the learned clause undo one level.
const FAR: u32 = 100;
/// The same with a theory, whose part of the work to undo and redo is the larger.
pub(super) const AWAY: u32 = 8;

/// A literal assigned at a level above the one it belongs to.
#[derive(Copy, Clone)]
pub(super) struct Early {
    lit: Lit,
    /// The level it was put on.
    at: u32,
    /// The highest level of its reason.
    belongs: u32,
}

impl Solver {
    pub(super) fn cancel_until(&mut self, level: u32) {
        if self.decision_level() <= level {
            return;
        }
        let keep = self.trail_lim[level as usize];
        // (That some of these stay assigned does the order no harm.)
        self.order.unassigned(&self.trail[keep..]);
        let mut end = keep;
        let ordered = self.mixed == ORDERED;
        let mut lower = false;
        for i in keep..self.trail.len() {
            let l = self.trail[i];
            let v = l.var() as usize;
            if !ordered && self.vars[v].level <= level {
                lower |= self.vars[v].level < level;
                self.vars[v].at = end as u32;
                self.trail[end] = l;
                end += 1;
                continue;
            }
            self.phases.saved[v] = !l.is_neg();
            self.values[v] = [Value::Unset; 2];
        }
        self.trail.truncate(end);
        self.trail_lim.truncate(level as usize);
        self.qhead = keep;
        if self.mixed > level {
            self.mixed = if lower { level } else { ORDERED };
        }
        while let Some(&e) = self.early.last()
            && e.at > level
        {
            self.early.pop();
            if e.belongs <= level {
                let reason = self.vars[e.lit.var() as usize].reason;
                self.waiting.push((e.lit, reason, e.belongs));
            }
        }
    }

    /// Assigns a literal on the current level that belongs to `level`, this one or below.
    pub(super) fn assign_early(&mut self, l: Lit, reason: Reason, level: u32) {
        self.assign(l, reason);
        if level < self.decision_level() {
            self.early.push(Early {
                lit: l,
                at: self.decision_level(),
                belongs: level,
            });
        }
    }

    /// Assigns the literals again that the last backtrack undid but not their reasons. (One
    /// that is false by now makes its reason a conflict, which propagation finds.)
    pub(super) fn reinstate(&mut self) {
        while let Some((l, reason, level)) = self.waiting.pop() {
            if level <= self.decision_level() && self.value(l) == Value::Unset {
                self.assign_early(l, reason, level);
            }
        }
    }

    /// Assigns a literal that belongs to `level`, the current one or below.
    pub(super) fn assign_at(&mut self, l: Lit, reason: Reason, level: u32) {
        debug_assert!(level > 0 || self.trail_lim.is_empty());
        self.assign(l, reason);
        self.vars[l.var() as usize].level = level;
        if level < self.decision_level() {
            self.mixed = self.mixed.min(self.decision_level());
        }
    }

    /// The level to backtrack to instead of `back`: all but the last one if that is far, else
    /// those above `back` whose decisions the search would make again.
    pub(super) fn chronological_level(&mut self, back: u32) -> u32 {
        let level = self.decision_level();
        if level - back <= 1 {
            return back;
        }
        if level - back > FAR && !self.near() {
            return level - 1;
        }
        // The first variable in the order among those that would be undone comes back soon:
        // the levels up to its own can stay.
        let start = self.trail_lim[back as usize];
        let mut best = start;
        for i in start..self.trail.len() {
            if (self.order).precedes(self.trail[i].var(), self.trail[best].var()) {
                best = i;
            }
        }
        let below = self.trail_lim.partition_point(|&at| at <= best) as u32;
        below.clamp(back, level - 1)
    }

    /// Tests want both kinds of chronological backtracking on a few levels.
    fn near(&self) -> bool {
        #[cfg(test)]
        if self.stressed {
            return self.conflicts.is_multiple_of(2);
        }
        false
    }

    /// Goes back to the highest level of a conflict on a mixed trail. If only one literal is
    /// of that level, the clause should have implied it below: it does now, and `false` says
    /// that there is nothing to analyze.
    pub(super) fn raise(&mut self, conflict: Conflict) -> bool {
        let level_of = |s: &Solver, l: Lit| s.vars[l.var() as usize].level;
        let (first, second, reason) = match conflict {
            Conflict::Binary(a, b) => {
                if level_of(self, a) >= level_of(self, b.lit()) {
                    (a, b.lit(), Reason::binary(b))
                } else {
                    (b.lit(), a, Reason::binary(b.seen_from(a)))
                }
            }
            Conflict::Clause(c) => {
                // The two highest literals are watched: they are the first to be undone.
                for k in 0..2 {
                    let lits = self.arena.lits(c);
                    let mut top = k;
                    for i in k + 1..lits.len() {
                        if level_of(self, lits[i]) > level_of(self, lits[top]) {
                            top = i;
                        }
                    }
                    if top == k {
                        continue;
                    }
                    let (old, new, other) = (lits[k], lits[top], lits[1 - k]);
                    self.arena.lits_mut(c).swap(k, top);
                    if top > 1 {
                        let list = (!old).0 as usize;
                        let at = (self.longs.of(list).iter().position(|w| w.clause == c))
                            .expect("a clause is watched in its first two literals");
                        self.longs.swap_remove(list, at);
                        let watch = super::Watch {
                            clause: c,
                            blocker: other,
                        };
                        self.longs.push((!new).0 as usize, watch);
                    }
                }
                let lits = self.arena.lits(c);
                (lits[0], lits[1], Reason::clause(c))
            }
            Conflict::Lemma => unreachable!("a theory's trail is in order"),
        };
        let (level, next) = (level_of(self, first), level_of(self, second));
        if level == next || next == 0 {
            // (With the others fixed the clause is a unit, learned at level 0.)
            self.cancel_until(level);
            return true;
        }
        self.cancel_until(level - 1);
        self.assign_at(first, reason, next);
        false
    }
}
