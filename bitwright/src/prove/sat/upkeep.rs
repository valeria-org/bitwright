//! Inprocessing: at restarts, once in a while, the search goes back to level 0 and the
//! clauses are made fewer, shorter and stronger. The work is bounded by a share of the
//! search's own since the last time, in [`ticks`](Solver::ticks).
//!
//! It is charged to the search's propagations, at the rate the search makes them. A round is
//! done in slices, each some hundredths of a second, between which the search looks at its
//! limits. A slice is not interrupted: what goes beyond the limit is a debt, which the next
//! calls pay before they do anything else. So no call counts more than its limits, none works
//! much longer than they allow, and a search in many small calls is the search in one.

use super::arena::NO_CLAUSE;
use super::{Because, Lit, Reason, Solver, TIER1, TIER2, Value};

/// The parts of a round, in this order.
const STEPS: [Step; 9] = [
    Step::Tidy,
    Step::Substitute,
    Step::Probe,
    // Learned clauses that stay, and with a small part of the work irredundant ones: with more
    // of it the clauses of gates get lost, and the search needs more conflicts.
    Step::VivifyMiddle,
    Step::VivifyCore,
    Step::VivifyIrredundant,
    Step::Subsume,
    Step::Eliminate,
    Step::Collect,
];

#[derive(Copy, Clone)]
enum Step {
    Tidy,
    Substitute,
    Probe,
    VivifyMiddle,
    VivifyCore,
    VivifyIrredundant,
    Subsume,
    Eliminate,
    Collect,
}

impl Step {
    /// The work it may do: the search's since the last round, divided by this.
    fn part(self) -> u64 {
        match self {
            Step::Tidy | Step::Substitute | Step::Eliminate | Step::Collect => 1,
            Step::Probe => 50,
            Step::VivifyMiddle | Step::VivifyCore | Step::Subsume => 20,
            Step::VivifyIrredundant => 100,
        }
    }
}

/// The most ticks a step takes at a time.
const SLICE: u64 = 1 << 21;

#[derive(Clone)]
pub(super) struct Upkeep {
    /// The next round, in conflicts, and how many there were.
    pub(super) at: u64,
    rounds: u64,
    /// The place in [`STEPS`] in the current round, the ticks spent on that step so far, and
    /// the search's work that the round is measured by.
    step: usize,
    used: u64,
    share: u64,
    /// Ticks spent here so far.
    pub(super) spent: u64,
    /// Ticks of the search at the last round.
    seen: u64,
    /// Propagations charged for this work, and those not charged yet.
    paid: u64,
    pub(super) debt: u64,
    /// By variable: whether an irredundant clause with it was lost, or a clause with it was
    /// added, since elimination or subsumption considered it last.
    pub(super) changed: Vec<bool>,
    pub(super) fresh: Vec<bool>,
    /// Failed literal probing: the literal to go on from, and by literal how many were fixed
    /// when it was tried last.
    pub(super) probe_from: u32,
    pub(super) probed: Vec<u32>,
    /// How many clauses more than it takes away an elimination may add.
    pub(super) bound: usize,
}

impl Default for Upkeep {
    fn default() -> Self {
        Upkeep {
            at: u64::MAX,
            rounds: 0,
            step: 0,
            used: 0,
            share: 0,
            spent: 0,
            seen: 0,
            paid: 0,
            debt: 0,
            changed: Vec::new(),
            fresh: Vec::new(),
            probe_from: 0,
            probed: Vec::new(),
            bound: 0,
        }
    }
}

impl Upkeep {
    #[cfg(test)]
    pub(super) fn charged(&self) -> u64 {
        self.paid + self.debt
    }

    pub(super) fn add_vars(&mut self, n: usize) {
        let len = self.changed.len() + n;
        self.changed.resize(len, true);
        self.fresh.resize(len, false);
        self.probed.resize(2 * len, u32::MAX);
    }
}

/// Conflicts from the end of the opening to the first inprocessing.
const UPKEEP: u64 = 2000;

impl Solver {
    /// Pays the debt as far as `room` propagations go: how many that takes.
    pub(super) fn pay(&mut self, room: u64) -> u64 {
        let now = self.upkeep.debt.min(room);
        self.upkeep.debt -= now;
        self.upkeep.paid += now;
        now
    }

    /// The opening is over: from now on the search's work earns inprocessing.
    pub(super) fn start_upkeep(&mut self) {
        self.upkeep.at = self.conflicts + self.every(UPKEEP);
        self.upkeep.seen = self.ticks - self.upkeep.spent;
        #[cfg(test)]
        if self.stressed {
            // Before the first decision: small formulas have few conflicts.
            self.upkeep.at = self.conflicts;
        }
    }

    /// Whether it is time for the next part of a round. A round goes over the whole formula
    /// several times, whatever its share: that takes about as long as a tick of the search for
    /// each word (measured: 0.4 to 1.6). So on a formula so large that some thousand conflicts
    /// are less work, a round waits until the search has done as much.
    pub(super) fn upkeep_due(&self) -> bool {
        if self.conflicts < self.upkeep.at {
            return false;
        }
        #[cfg(test)]
        if self.stressed {
            return true;
        }
        let size = self.bins.count() + self.arena.words.len() + self.binaries[0] + self.binaries[1];
        let searched = self.ticks - self.upkeep.spent - self.upkeep.seen;
        self.upkeep.step > 0 || searched >= size as u64
    }

    /// The next part of a round of inprocessing, at level 0. Variables may be removed if
    /// `remove`: the caller neither reads the trail nor assumes literals. The solver may be
    /// `unsat` after. The next part is due at once, until the round is over.
    pub(super) fn inprocess(&mut self, remove: bool) {
        debug_assert!(self.trail_lim.is_empty());
        let before = self.ticks;
        let search = before - self.upkeep.spent;
        if self.upkeep.step == 0 {
            self.upkeep.share = (search - self.upkeep.seen).max(100_000);
            self.upkeep.seen = search;
        }
        let done = self.inprocess_step(remove);
        let spent = self.ticks - before;
        self.upkeep.spent += spent;
        self.upkeep.used += spent;
        if done {
            self.upkeep.used = 0;
            self.upkeep.step += 1;
            if self.upkeep.step == STEPS.len() {
                self.upkeep.step = 0;
                self.upkeep.rounds += 1;
                self.upkeep.at =
                    self.conflicts + self.every(UPKEEP) * (self.upkeep.rounds + 1).isqrt();
            }
        }
        // As many propagations as the search would have made in this time, by those it made (not
        // those charged so far, or charges would grow by themselves).
        let made = self.propagations - self.upkeep.paid;
        let charge = u128::from(made) * u128::from(spent) / u128::from(search.max(1));
        self.upkeep.debt += charge as u64;
    }

    /// Works on the current step for a slice at most: whether it is done.
    fn inprocess_step(&mut self, remove: bool) -> bool {
        if self.probe(NO_CLAUSE).is_some() {
            self.contradiction();
            return true;
        }
        self.simplify();
        let step = STEPS[self.upkeep.step];
        let share = self.upkeep.share / step.part();
        let left = share.saturating_sub(self.upkeep.used);
        let slice = self.slice();
        let limit = left.min(slice);
        let finished = match step {
            Step::Tidy => {
                self.tidy_binaries();
                true
            }
            Step::Substitute => {
                if remove {
                    self.substitute();
                }
                true
            }
            Step::Probe => self.probe_literals(limit),
            Step::VivifyMiddle => self.vivify(Some(TIER1 + 1..=TIER2), limit),
            Step::VivifyCore => self.vivify(Some(1..=TIER1), limit),
            Step::VivifyIrredundant => self.vivify(None, limit),
            Step::Subsume => {
                // (It starts from the shortest clauses each time.)
                self.subsume(limit);
                true
            }
            Step::Eliminate => !remove || self.eliminate(limit),
            Step::Collect => {
                self.collect_if_wasteful();
                true
            }
        };
        finished || self.unsat || left <= slice
    }

    fn slice(&self) -> u64 {
        #[cfg(test)]
        if self.stressed {
            // (Small formulas are done with sooner than a slice.)
            return 64 + self.ticks % 256;
        }
        SLICE
    }

    /// Fixes a literal at level 0 that follows by unit propagation: `false` when that is a
    /// contradiction. The watches must be in place.
    pub(super) fn fix(&mut self, l: Lit) -> bool {
        debug_assert!(self.trail_lim.is_empty());
        match self.value(l) {
            Value::True => return true,
            Value::Unset => {
                self.log_add(&[l]);
                self.assign(l, Reason::NONE);
                if self.probe(NO_CLAUSE).is_none() {
                    return true;
                }
            }
            Value::False => {}
        }
        self.contradiction();
        false
    }

    /// Takes the watches of all long clauses away.
    pub(super) fn unwatch_all(&mut self) {
        self.longs.clear();
        self.ticks += self.longs.count() as u64 / 8;
    }

    /// Puts the watches back after [`unwatch_all`](Self::unwatch_all), and propagates what
    /// was fixed meanwhile, from place `from` of the trail.
    pub(super) fn watch_all(&mut self, from: usize) {
        debug_assert!(self.trail_lim.is_empty());
        for l in &self.trail[from..] {
            // No clause is asked for as a reason at level 0.
            debug_assert!(matches!(
                self.vars[l.var() as usize].reason.why(),
                Because::Decided
            ));
        }
        let mut buffer = core::mem::take(&mut self.clause_buffer);
        for k in 0..2 {
            let mut list = core::mem::take(self.clauses_mut(k));
            self.ticks += list.len() as u64;
            list.retain(|&c| {
                if self.unsat || self.arena.is_garbage(c) {
                    return !self.arena.is_garbage(c);
                }
                let lits = self.arena.lits(c);
                let len = lits.len();
                if lits.iter().any(|&l| self.value(l) == Value::True) {
                    self.delete_clause(c);
                    return false;
                }
                buffer.clear();
                buffer.extend(lits.iter().filter(|&&l| self.value(l) == Value::Unset));
                if buffer.len() == len {
                    self.watch(c);
                    return true;
                }
                self.shrink_unwatched(c, &buffer)
            });
            *self.clauses_mut(k) = list;
        }
        self.clause_buffer = buffer;
        self.qhead = from;
        if !self.unsat && self.probe(NO_CLAUSE).is_some() {
            self.contradiction();
        }
    }

    /// Puts `lits`, what is left of `c`, in its place, and watches it: whether it is still a
    /// clause of the arena. A unit is queued on the trail.
    fn shrink_unwatched(&mut self, c: super::arena::Cref, lits: &[Lit]) -> bool {
        self.note_lost(c);
        self.note_new(lits);
        self.log_add(lits);
        self.log_clause_deleted(c);
        let learnt = self.arena.is_learnt(c);
        match *lits {
            [] => {
                self.unsat = true;
                self.arena.delete(c);
                false
            }
            [l] => {
                self.assign(l, Reason::NONE);
                self.arena.delete(c);
                false
            }
            [a, b] => {
                self.arena.delete(c);
                self.add_binary(a, b, learnt);
                false
            }
            _ => {
                self.arena.lits_mut(c)[..lits.len()].copy_from_slice(lits);
                self.arena.truncate(c, lits.len());
                self.watch(c);
                true
            }
        }
    }
}
