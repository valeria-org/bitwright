//! A conflict-driven clause-learning SAT solver: two watched literals with blockers, first-UIP
//! learning with recursive minimization, a search that alternates between a focused mode
//! (variables of the last conflicts first, restarts by the glue of the learned clauses) and a
//! stable one (decayed activities, few restarts, the phases of the longest assignment), three
//! tiers of learned clauses by glue, and inprocessing between restarts: vivification,
//! subsumption, failed literals, equivalent literals and bounded variable elimination. Every
//! clause added is a reverse-unit-propagation (RUP) consequence of the clauses before it, so
//! the solver can log a DRUP proof (additions and deletions) that [`super::drup`] checks
//! independently.
//!
//! Written from the published descriptions of these techniques (Marques-Silva and Sakallah's
//! GRASP learning, Moskewicz et al.'s watched literals and VSIDS, Eén and Sörensson's MiniSat
//! paper, Audemard and Simon's LBD, Wetzler, Heule and Hunt's DRAT format, and the papers
//! named in the modules), not from any solver's code.

mod analyze;
mod arena;
mod backtrack;
mod binary;
mod decide;
mod eliminate;
mod lists;
mod propagate;
mod reduce;
mod removed;
mod subsume;
mod upkeep;
mod vivify;

#[cfg(test)]
pub(super) mod tests;

use arena::{Arena, Cref};
use decide::{Order, Phases};
use lists::Lists;
use reduce::ClauseActivity;
use removed::Removed;
use upkeep::Upkeep;

/// A variable, from 0.
pub type Var = u32;

/// A literal: `2·var` for the positive one, `2·var + 1` for the negative.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Lit(pub u32);

impl Lit {
    /// The positive literal of `v`.
    pub fn pos(v: Var) -> Lit {
        Lit(v << 1)
    }
    /// The negative literal of `v`.
    pub fn neg(v: Var) -> Lit {
        Lit((v << 1) | 1)
    }
    /// `v` if `positive`, else `¬v`.
    pub fn new(v: Var, positive: bool) -> Lit {
        Lit((v << 1) | u32::from(!positive))
    }
    /// The variable.
    pub fn var(self) -> Var {
        self.0 >> 1
    }
    /// Whether the literal is negative.
    pub fn is_neg(self) -> bool {
        self.0 & 1 == 1
    }
    /// DIMACS form: `var + 1`, negated if negative.
    pub fn dimacs(self) -> i64 {
        let v = i64::from(self.var()) + 1;
        if self.is_neg() { -v } else { v }
    }
}

impl core::ops::Not for Lit {
    type Output = Lit;
    fn not(self) -> Lit {
        Lit(self.0 ^ 1)
    }
}

/// A step of a DRUP proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    /// A clause added (implied by reverse unit propagation).
    Add(Vec<Lit>),
    /// A clause deleted.
    Delete(Vec<Lit>),
}

/// The answer of [`Solver::solve`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    /// Satisfiable: the value of every variable.
    Sat(Vec<bool>),
    /// Unsatisfiable (with a proof, when logging was on).
    Unsat,
    /// A limit was reached: another call goes on from here.
    Unknown,
}

/// A SAT search behind a circuit that grows ([`Incremental`](super::Incremental)): bitwright's
/// own [`Solver`], or another one a host links in (CaDiCaL, through the `bitwright-cadical`
/// crate). Variables are numbered from 0 in the order they are made. A backend can be sent to
/// another thread, so that what holds one can.
pub trait Backend: core::fmt::Debug + Send {
    /// A new variable.
    fn new_var(&mut self) -> Var;

    /// `n` new variables. The default makes them one by one.
    fn new_vars(&mut self, n: u32) -> core::ops::Range<Var> {
        let mut vars = 0..0;
        for i in 0..n {
            let v = self.new_var();
            if i == 0 {
                vars.start = v;
            }
            vars.end = v + 1;
        }
        vars
    }

    /// Adds a clause.
    fn add_clause(&mut self, lits: &[Lit]);

    /// Adds a clause, with two of its literals to watch first if the search can use the
    /// hint. The default ignores it.
    fn add_clause_watching(&mut self, lits: &[Lit], watches: [Lit; 2]) {
        let _ = watches;
        self.add_clause(lits);
    }

    /// Hints that `l` is likely in the next model: a search that decides its variable may try
    /// that value first. The default ignores it.
    fn suggest(&mut self, l: Lit) {
        let _ = l;
    }

    /// Whether the clauses and `assumptions` hold together, within `limits` of search
    /// counted from this call (a search that counts otherwise honours them as it can). The
    /// assumptions are of this call only; what the search learned stays.
    fn solve_assuming(&mut self, assumptions: &[Lit], limits: Limits) -> Answer;

    /// After `solve_assuming` answered `Unsat`: assumptions of that call that conflict with
    /// the clauses (none when the clauses alone are contradictory).
    fn failed_assumptions(&self) -> Vec<Lit>;

    /// Conflicts of every search so far.
    fn conflicts(&self) -> u64;

    /// Propagations of every search so far (0 from a search that does not count them).
    fn propagations(&self) -> u64;

    /// Whether [`conflicts`](Self::conflicts) is an exact count of search conflicts (`false`
    /// for a backend that does not expose its conflict counter).
    fn exact_conflicts(&self) -> bool {
        true
    }
}

impl Backend for Solver {
    fn new_var(&mut self) -> Var {
        Solver::new_var(self)
    }

    fn new_vars(&mut self, n: u32) -> core::ops::Range<Var> {
        Solver::new_vars(self, n)
    }

    fn add_clause(&mut self, lits: &[Lit]) {
        Solver::add_clause(self, lits);
    }

    fn add_clause_watching(&mut self, lits: &[Lit], watches: [Lit; 2]) {
        Solver::add_clause_watching(self, lits, watches);
    }

    fn suggest(&mut self, l: Lit) {
        self.phases.suggest(l);
    }

    fn solve_assuming(&mut self, assumptions: &[Lit], limits: Limits) -> Answer {
        Solver::solve_assuming(self, assumptions, limits)
    }

    fn failed_assumptions(&self) -> Vec<Lit> {
        self.failed.clone()
    }

    fn conflicts(&self) -> u64 {
        self.conflicts
    }

    fn propagations(&self) -> u64 {
        self.propagations
    }
}

impl<B: Backend + ?Sized> Backend for Box<B> {
    fn new_var(&mut self) -> Var {
        (**self).new_var()
    }

    fn new_vars(&mut self, n: u32) -> core::ops::Range<Var> {
        (**self).new_vars(n)
    }

    fn add_clause(&mut self, lits: &[Lit]) {
        (**self).add_clause(lits);
    }

    fn add_clause_watching(&mut self, lits: &[Lit], watches: [Lit; 2]) {
        (**self).add_clause_watching(lits, watches);
    }

    fn suggest(&mut self, l: Lit) {
        (**self).suggest(l);
    }

    fn solve_assuming(&mut self, assumptions: &[Lit], limits: Limits) -> Answer {
        (**self).solve_assuming(assumptions, limits)
    }

    fn failed_assumptions(&self) -> Vec<Lit> {
        (**self).failed_assumptions()
    }

    fn conflicts(&self) -> u64 {
        (**self).conflicts()
    }

    fn propagations(&self) -> u64 {
        (**self).propagations()
    }

    fn exact_conflicts(&self) -> bool {
        (**self).exact_conflicts()
    }
}

/// The most work one call of [`Solver::solve_within`] may do, counted from the call's start.
/// Both counters are deterministic: the same clauses and limits give the same answer.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Limits {
    /// Conflicts.
    pub conflicts: u64,
    /// Propagations (literals propagated), which track the time a call takes more closely than
    /// conflicts do: each conflict costs more propagation on a larger formula.
    pub propagations: u64,
}

impl Limits {
    /// At most `conflicts` conflicts, and any number of propagations.
    pub fn conflicts(conflicts: u64) -> Limits {
        Limits {
            conflicts,
            propagations: u64::MAX,
        }
    }
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
enum Value {
    True,
    False,
    Unset,
}

/// A clause of three or more literals in the watch list of the negation of one of its first
/// two literals.
#[derive(Copy, Clone)]
struct Watch {
    clause: Cref,
    /// A literal of the clause: when it is true, the clause is.
    blocker: Lit,
}

/// The other literal of a binary clause, whether the clause was learned, and whether that
/// literal is the first of the two. (The order matters in the opening alone: there the literals
/// of a conflict are met in it, which tells apart variables of equal activity.)
#[derive(Copy, Clone, PartialEq, Eq)]
struct Bin(u32);

impl Bin {
    const LEARNT: u32 = 1 << 30;
    const FIRST: u32 = 1 << 29;

    fn new(l: Lit, learnt: bool, first: bool) -> Bin {
        debug_assert!(l.0 < Bin::FIRST);
        let flag = |on: bool, bit: u32| if on { bit } else { 0 };
        Bin(l.0 | flag(learnt, Bin::LEARNT) | flag(first, Bin::FIRST))
    }
    fn lit(self) -> Lit {
        Lit(self.0 & !(Bin::LEARNT | Bin::FIRST))
    }
    fn learnt(self) -> bool {
        self.0 & Bin::LEARNT != 0
    }
    fn first(self) -> bool {
        self.0 & Bin::FIRST != 0
    }
    /// The same clause, seen from its literal `l`, which is not this one.
    fn seen_from(self, l: Lit) -> Bin {
        Bin(l.0 | (self.0 & Bin::LEARNT) | (!self.0 & Bin::FIRST))
    }
}

/// Why a literal is on the trail: [`Because`], in a word.
#[derive(Copy, Clone, PartialEq, Eq)]
struct Reason(u32);

enum Because {
    /// A decision, or a fact of level 0.
    Decided,
    /// A binary clause: its other literal, which is false.
    Binary(Bin),
    Clause(Cref),
}

impl Reason {
    const NONE: Reason = Reason(u32::MAX);
    const BINARY: u32 = 1 << 31;

    fn binary(other: Bin) -> Reason {
        Reason(other.0 | Reason::BINARY)
    }
    fn clause(c: Cref) -> Reason {
        debug_assert!(c < Reason::BINARY);
        Reason(c)
    }
    fn why(self) -> Because {
        if self == Reason::NONE {
            Because::Decided
        } else if self.0 & Reason::BINARY != 0 {
            Because::Binary(Bin(self.0 & !Reason::BINARY))
        } else {
            Because::Clause(self.0)
        }
    }
}

/// A clause with every literal false.
#[derive(Copy, Clone)]
enum Conflict {
    Binary(Lit, Bin),
    Clause(Cref),
    /// The lemma of a theory, in [`Solver::lemma`].
    Lemma,
}

#[derive(Copy, Clone)]
struct Assigned {
    level: u32,
    reason: Reason,
    /// The place on the trail.
    at: u32,
}

/// No part of the trail has a literal of another level.
const ORDERED: u32 = u32::MAX;

/// A theory that follows a search. Closures do, without a say in decisions beyond a hint.
pub(crate) trait Follow<E> {
    /// The trail, how much of it is as in the last call, and the conflicts and propagations
    /// so far. Returns a lemma, or may ask for a decision.
    fn step(
        &mut self,
        trail: &[Lit],
        retained: usize,
        conflicts: u64,
        propagations: u64,
        hint: &mut Option<Lit>,
    ) -> Result<Option<Vec<Lit>>, E>;

    /// The value to try first for a variable about to be decided.
    fn phase(&mut self, _v: Var) -> Option<bool> {
        None
    }

    /// What to decide next, once the assumptions are.
    fn next(&mut self) -> Next {
        Next::Own
    }

    /// What the search has most of its work with.
    fn style(&self) -> Style {
        Style::Mixed
    }
}

/// What a theory asks of the search it follows.
#[derive(Copy, Clone, PartialEq, Eq)]
pub(crate) enum Style {
    Mixed,
    /// Atoms of the theory, long trails of them: little of the trail is given up for a
    /// conflict.
    Atoms,
    /// Circuits: all the search does for a formula without a theory helps here.
    Circuits,
}

/// The next decision of a search with a theory.
#[derive(Copy, Clone, Debug)]
pub(crate) enum Next {
    /// The search's own choice.
    Own,
    /// This unassigned literal.
    Decide(Lit),
    /// None: the assignment is enough, whatever the other variables are.
    Enough,
}

impl<E, F> Follow<E> for F
where
    F: FnMut(&[Lit], usize, u64, u64, &mut Option<Lit>) -> Result<Option<Vec<Lit>>, E>,
{
    fn step(
        &mut self,
        trail: &[Lit],
        retained: usize,
        conflicts: u64,
        propagations: u64,
        hint: &mut Option<Lit>,
    ) -> Result<Option<Vec<Lit>>, E> {
        self(trail, retained, conflicts, propagations, hint)
    }
}

/// No theory: the clauses alone.
struct Alone;

impl Follow<core::convert::Infallible> for Alone {
    fn step(
        &mut self,
        _trail: &[Lit],
        _retained: usize,
        _conflicts: u64,
        _propagations: u64,
        _hint: &mut Option<Lit>,
    ) -> Result<Option<Vec<Lit>>, core::convert::Infallible> {
        Ok(None)
    }
}

/// Who asks for a search.
#[derive(Copy, Clone, PartialEq, Eq)]
enum Kind {
    /// The clauses alone: variables may be removed from them on the way.
    Whole,
    /// Literals are assumed, others in the next call: none may be missing.
    Assuming,
    /// A theory reads the trail and adds clauses.
    Theory,
}

/// Learned clauses of at most this glue, their levels with that of the conflict, are never deleted by [`Solver::reduce`].
const TIER1: u32 = 3;
/// Those of at most this glue outlive one reduction more after each use.
const TIER2: u32 = 7;

/// A CDCL solver. Clauses are added, then [`solve`](Self::solve) is called; a call that ends
/// on its limits keeps the search where it stopped, so the next call goes on from there, and
/// calls of `a` then `b` conflicts do exactly what one call of `a + b` would. Adding a clause
/// after a call starts the search again from the top level, keeping what was learned.
#[derive(Clone)]
pub struct Solver {
    arena: Arena,
    /// The clauses of the arena that stand for the formula, and those learned.
    irredundant: Vec<Cref>,
    learnt: Vec<Cref>,
    activity: ClauseActivity,
    /// Entries of binary clauses in the lists, two a clause: irredundant and learned.
    binaries: [usize; 2],
    /// What follows from a literal that becomes true: binary clauses with its negation, and
    /// longer clauses that watch its negation.
    bins: Lists<Bin>,
    longs: Lists<Watch>,
    /// Positive and negative literal values, updated together on assignment/backtrack.
    /// Propagation can read its watch's literal directly without decoding polarity.
    values: Vec<[Value; 2]>,
    vars: Vec<Assigned>,
    trail: Vec<Lit>,
    trail_lim: Vec<usize>,
    qhead: usize,
    /// The first decision level whose part of the trail has a literal of a lower level
    /// ([`backtrack`]), or [`ORDERED`].
    mixed: u32,
    /// A theory follows the search, so the trail stays in the order of the levels.
    followed: bool,
    /// Under a theory, how many levels a conflict may give up at once.
    away: u32,
    /// Literals assigned at a higher level than their reason needs (see `backtrack`).
    early: Vec<backtrack::Early>,
    /// Those a backtrack undid without undoing their reason, to be assigned again.
    waiting: Vec<(Lit, Reason, u32)>,
    order: Order,
    phases: Phases,
    removed: Removed,
    /// Reused while normalizing incoming clauses; never retained as a clause's storage.
    clause_buffer: Vec<Lit>,
    /// The formula is already contradictory (an empty clause, or a top-level conflict).
    unsat: bool,
    /// After [`solve_assuming`](Self::solve_assuming) answered `Unsat`: assumptions that are
    /// contradictory with the clauses (none when the clauses alone are).
    failed: Vec<Lit>,
    proof: Option<Vec<Step>>,
    pace: Pace,
    upkeep: Upkeep,
    /// Literals of the trail (of level 0) that [`simplify`](Self::simplify) has dealt with.
    simplified: usize,
    /// Conflict analysis: marks by variable, the clause learned, the variables met, those
    /// marked by minimization and its path, and a stamp by level.
    seen: Vec<u8>,
    learnt_lits: Vec<Lit>,
    analyzed: Vec<Var>,
    marked: Vec<Var>,
    analyzed_block: Vec<Var>,
    stack: Vec<(Var, Reason, u32)>,
    level_seen: Vec<u32>,
    level_stamp: u32,
    /// The clause of a theory, all false, that conflict analysis starts from.
    lemma: Vec<Lit>,
    /// Work: cache lines of watch lists and clauses visited, about. Search and inprocessing
    /// are balanced by it.
    ticks: u64,
    /// Tests do in a few conflicts what takes a search thousands.
    #[cfg(test)]
    stressed: bool,
    /// Lemmas offered by preprocessing as RUP consequences that unit propagation did not
    /// confirm, so they were not added.
    pub(super) rejected_lemmas: u64,
    /// Clauses learned so far, units included (kept or since deleted).
    pub lemmas: u64,
    /// Conflicts so far.
    pub conflicts: u64,
    /// Decisions so far.
    pub decisions: u64,
    /// Propagations so far.
    pub propagations: u64,
}

/// When the search restarts, changes its mode and phases, and reduces its clauses: all in
/// conflicts, so that a search is the same every time.
#[derive(Clone)]
struct Pace {
    /// The propagations with which the opening ends, while it lasts ([`OPENING`]).
    opening: Option<u64>,
    /// Moving averages of the glue of learned clauses, in focused mode.
    fast: Average,
    slow: Average,
    restart_at: u64,
    /// The index into the Luby sequence, in stable mode.
    luby: u32,
    switches: u64,
    switch_at: u64,
    rephase_at: u64,
    rephases: u64,
    reduce_at: u64,
    reductions: u64,
}

impl Default for Pace {
    fn default() -> Self {
        Pace {
            opening: Some(OPENING),
            fast: Average::over(33.0),
            slow: Average::over(1e5),
            restart_at: OPENING_RESTART,
            luby: 0,
            switches: 0,
            switch_at: u64::MAX,
            rephase_at: u64::MAX,
            rephases: 0,
            reduce_at: OPENING_REDUCE,
            reductions: 0,
        }
    }
}

/// Propagations of a solver's opening: plain search by decayed activity, with no other modes or
/// phases, no shrinking, no chronological backtracking and no inprocessing. Most questions are
/// decided by then, and many are asked with a limit no greater, all of which should go into
/// the proof. A long search changes over later for it: by a second or two at most on large
/// formulas.
///
/// A search with a theory never ends it. What follows is worth its new start for the variables
/// it removes, and a theory needs them all.
const OPENING: u64 = 1 << 22;
/// Conflicts in the unit of the Luby sequence that spaces restarts in the opening.
const OPENING_RESTART: u64 = 100;
/// Conflicts before the first reduction in the opening.
const OPENING_REDUCE: u64 = 2000;
/// Conflicts of the first phase after the opening, a stable one. With no activities yet it decides
/// variables in the order they were made: in a circuit the inputs first, and the rest follows.
/// Many satisfiable circuits need no more than that.
const FIRST_PHASE: u64 = 600;
/// Conflicts of the second phase, a focused one.
const SECOND_PHASE: u64 = 1000;
/// Conflicts in the unit of the Luby sequence that spaces restarts in stable mode.
const STABLE_RESTART: u64 = 1024;
const REPHASE: u64 = 1000;
const REDUCE: u64 = 300;

/// An exponential moving average, without the bias of its start.
#[derive(Clone)]
struct Average {
    value: f64,
    alpha: f64,
    beta: f64,
    wait: u64,
    period: u64,
}

impl Average {
    fn over(window: f64) -> Average {
        Average {
            value: 0.0,
            alpha: 1.0 / window,
            beta: 1.0,
            wait: 0,
            period: 0,
        }
    }

    fn update(&mut self, y: f64) {
        // Smoothing halves until it is `alpha`: the first values count as in a mean.
        self.value += self.beta * (y - self.value);
        if self.beta > self.alpha {
            if self.wait > 0 {
                self.wait -= 1;
            } else {
                self.period = 2 * self.period + 1;
                self.wait = self.period;
                self.beta = (self.beta * 0.5).max(self.alpha);
            }
        }
    }
}

impl core::fmt::Debug for Solver {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Solver")
            .field("vars", &self.values.len())
            .field("clauses", &self.num_clauses())
            .field("conflicts", &self.conflicts)
            .field("decisions", &self.decisions)
            .finish()
    }
}

impl Default for Solver {
    fn default() -> Self {
        Solver::new()
    }
}

/// A clause of the solver: a slice of its literals.
#[derive(Copy, Clone, Debug)]
pub(crate) enum ClauseRef<'a> {
    Binary([Lit; 2]),
    Long(&'a [Lit]),
}

impl core::ops::Deref for ClauseRef<'_> {
    type Target = [Lit];
    fn deref(&self) -> &[Lit] {
        match self {
            ClauseRef::Binary(c) => c,
            ClauseRef::Long(c) => c,
        }
    }
}

impl Solver {
    /// An empty solver.
    pub fn new() -> Solver {
        Solver {
            arena: Arena::default(),
            irredundant: Vec::new(),
            learnt: Vec::new(),
            activity: ClauseActivity::default(),
            binaries: [0; 2],
            bins: Lists::default(),
            longs: Lists::default(),
            values: Vec::new(),
            vars: Vec::new(),
            trail: Vec::new(),
            trail_lim: Vec::new(),
            qhead: 0,
            mixed: ORDERED,
            followed: false,
            away: u32::MAX,
            early: Vec::new(),
            waiting: Vec::new(),
            order: Order::default(),
            phases: Phases::default(),
            removed: Removed::default(),
            clause_buffer: Vec::new(),
            unsat: false,
            failed: Vec::new(),
            proof: None,
            pace: Pace::default(),
            upkeep: Upkeep::default(),
            simplified: 0,
            seen: Vec::new(),
            learnt_lits: Vec::new(),
            analyzed: Vec::new(),
            marked: Vec::new(),
            analyzed_block: Vec::new(),
            stack: Vec::new(),
            level_seen: Vec::new(),
            level_stamp: 0,
            lemma: Vec::new(),
            ticks: 0,
            #[cfg(test)]
            stressed: false,
            rejected_lemmas: 0,
            lemmas: 0,
            conflicts: 0,
            decisions: 0,
            propagations: 0,
        }
    }

    /// Records a DRUP proof of every learned and deleted clause.
    pub fn log_proof(&mut self) {
        self.proof = Some(Vec::new());
    }

    /// The proof logged so far (see [`log_proof`](Self::log_proof)).
    pub fn take_proof(&mut self) -> Option<Vec<Step>> {
        self.proof.take()
    }

    /// The number of variables.
    pub fn num_vars(&self) -> u32 {
        self.values.len() as u32
    }

    /// The number of clauses kept, learned ones included (units are assignments, not
    /// clauses).
    pub fn num_clauses(&self) -> usize {
        self.irredundant.len() + self.binaries[0] / 2 + self.num_learnts()
    }

    /// The normalized formula before a decision or unit assignment. A
    /// structural pre-solver must see all constraints, including units
    /// which would otherwise be represented only on the trail.
    pub(crate) fn unassigned_clauses(&self) -> Option<impl Iterator<Item = ClauseRef<'_>> + Clone> {
        if self.unsat || !self.trail.is_empty() || !self.removed.is_empty() {
            return None;
        }
        Some(
            (self.irredundant.iter())
                .map(|&c| ClauseRef::Long(self.arena.lits(c)))
                .chain(self.binary_clauses(false).map(ClauseRef::Binary)),
        )
    }

    /// Each binary clause once, the learned ones too if asked for.
    fn binary_clauses(&self, learnt: bool) -> impl Iterator<Item = [Lit; 2]> + Clone {
        self.bins.iter().enumerate().flat_map(move |(i, bins)| {
            let a = !Lit(i as u32);
            (bins.iter())
                .filter(move |b| a < b.lit() && (learnt || !b.learnt()))
                .map(move |b| [a, b.lit()])
        })
    }

    /// The immediate consequences of a literal through binary clauses.
    #[cfg(feature = "smtlib")]
    pub(crate) fn binary_implications(&self, l: Lit) -> impl Iterator<Item = Lit> + '_ {
        self.bins.of(l.0 as usize).iter().map(|b| b.lit())
    }

    /// Every clause a search elsewhere needs to stand in for this one: together they are
    /// equivalent to the clauses added so far, over all variables (none is missing because
    /// inprocessing removed it). Learnt binaries may be included. Only between searches.
    pub(crate) fn export(&self, add: &mut dyn FnMut(&[Lit])) {
        if self.unsat {
            return add(&[]);
        }
        for l in &self.trail[..self.num_fixed()] {
            add(&[*l]);
        }
        for c in self.binary_clauses(true) {
            add(&c);
        }
        for &c in &self.irredundant {
            add(self.arena.lits(c));
        }
        for c in self.removed.clauses() {
            add(c);
        }
    }

    /// The number of learned clauses kept.
    pub fn num_learnts(&self) -> usize {
        self.learnt.len() + self.binaries[1] / 2
    }

    /// The number of variables assigned with no decision made: fixed by the clauses and the
    /// units learned, whatever the search does next.
    pub fn num_fixed(&self) -> usize {
        self.trail_lim.first().copied().unwrap_or(self.trail.len())
    }

    /// Run bounded unit propagation before a theory solver's first
    /// decision. Only root assignments can be used as unconditional facts.
    pub(crate) fn root_units(&mut self, stop: u64) -> Option<&[Lit]> {
        if self.unsat || !self.trail_lim.is_empty() {
            return None;
        }
        if self.propagate_until(stop).is_some() {
            self.contradiction();
            return None;
        }
        Some(&self.trail)
    }

    /// The clauses are contradictory at level 0, by unit propagation.
    fn contradiction(&mut self) {
        self.unsat = true;
        self.log_add(&[]);
    }

    /// A new variable.
    pub fn new_var(&mut self) -> Var {
        self.new_vars(1).start
    }

    /// `n` new variables.
    pub(super) fn new_vars(&mut self, n: u32) -> core::ops::Range<Var> {
        let from = self.num_vars();
        let more = n as usize;
        let len = self.values.len() + more;
        if more > 1 {
            // A gate of a circuit takes about so much.
            self.arena.words.reserve(16 * more);
            self.longs.reserve(16 * more);
            self.bins.reserve(4 * more);
        }
        self.values.resize(len, [Value::Unset; 2]);
        let unassigned = Assigned {
            level: 0,
            reason: Reason::NONE,
            at: 0,
        };
        self.vars.resize(len, unassigned);
        self.phases.add(more);
        self.seen.resize(len, 0);
        self.bins.add(2 * more);
        self.longs.add(2 * more);
        self.removed.add_vars(more);
        self.upkeep.add_vars(more);
        self.order.add(n);
        from..from + n
    }

    fn value(&self, l: Lit) -> Value {
        self.values.as_flattened()[l.0 as usize]
    }

    pub(super) fn prefer_selector(&mut self, l: Lit) {
        self.phases.prefer(l.var(), l.is_neg());
        self.order.prefer(l.var());
    }

    /// Bind a literal on a private unsearched template. Leave propagation on the
    /// trail for `solve_within`, so it is subject to the target's propagation limit.
    pub(super) fn bind_root(&mut self, l: Lit) -> bool {
        debug_assert_eq!(self.decision_level(), 0);
        self.readmit(&[l]);
        match self.value(l) {
            Value::False => false,
            Value::True => true,
            Value::Unset => {
                self.assign(l, Reason::NONE);
                true
            }
        }
    }

    /// Adds a clause (the search goes back to the top level first). Returns `false` when the
    /// formula is now known unsatisfiable.
    pub fn add_clause(&mut self, lits: &[Lit]) -> bool {
        self.add_incoming_clause(lits, false, None)
    }

    /// Initial watches for an encoding clause may follow its gate's roles instead of the
    /// numeric variable order. Normalization and proof premises remain unchanged.
    pub(super) fn add_clause_watching(&mut self, lits: &[Lit], watches: [Lit; 2]) -> bool {
        self.add_incoming_clause(lits, false, Some(watches))
    }

    /// A RUP consequence established by native preprocessing, logged as a proof step rather
    /// than admitted as an additional premise. Binary consequences are retained glue clauses.
    /// The claim is checked first, by the solver's own unit propagation: a lemma it does not
    /// confirm is dropped (and counted), so a mistake in the preprocessing that offers it can
    /// cost a deduction but never decide a question wrongly, with or without a certificate.
    pub(super) fn add_rup_clause(&mut self, lits: &[Lit]) -> bool {
        if self.unsat {
            return false;
        }
        if !self.follows_by_propagation(lits) {
            self.rejected_lemmas += 1;
            return !self.unsat;
        }
        if self.unsat {
            return false;
        }
        // Normalize before logging so tautologies and level-0 satisfied lemmas are not
        // emitted as proof steps or added to the clause database.
        let mut buffer = core::mem::take(&mut self.clause_buffer);
        buffer.clear();
        buffer.extend_from_slice(lits);
        buffer.sort_unstable();
        buffer.dedup();
        let tautology = buffer.windows(2).any(|w| w[0].var() == w[1].var());
        let result = if tautology || buffer.iter().any(|&l| self.value(l) == Value::True) {
            true
        } else {
            buffer.retain(|&l| self.value(l) != Value::False);
            self.log_add(&buffer);
            self.add_normalized_clause(&mut buffer, true, None)
        };
        self.clause_buffer = buffer;
        result
    }

    /// Whether `lits` follows from the clauses by reverse unit propagation: at the top level,
    /// with every literal of it false, propagation meets a conflict. (A conflict at the top
    /// level alone makes the formula unsatisfiable, which is recorded.)
    fn follows_by_propagation(&mut self, lits: &[Lit]) -> bool {
        self.admit(lits);
        if self.unsat {
            return true;
        }
        if self.propagate().is_some() {
            self.contradiction();
            return true;
        }
        if lits.iter().any(|&l| self.value(l) == Value::True) {
            return true;
        }
        self.trail_lim.push(self.trail.len());
        let mut conflict = false;
        for &l in lits {
            match self.value(l) {
                Value::Unset => self.assign(!l, Reason::NONE),
                Value::False => {}
                // A tautology: its negation is contradictory.
                Value::True => {
                    conflict = true;
                    break;
                }
            }
        }
        if !conflict {
            conflict = self.propagate().is_some();
        }
        self.undo_probe(0);
        conflict
    }

    /// Back to the top level, where every variable of `lits` exists and is in the formula.
    fn admit(&mut self, lits: &[Lit]) {
        self.cancel_until(0);
        for &l in lits {
            if l.var() >= self.num_vars() {
                self.new_vars(l.var() + 1 - self.num_vars());
            }
        }
        self.readmit(lits);
    }

    #[cfg(test)]
    pub(super) fn proof_steps(&self) -> Option<&[Step]> {
        self.proof.as_deref()
    }

    fn add_incoming_clause(
        &mut self,
        lits: &[Lit],
        learnt: bool,
        watches: Option<[Lit; 2]>,
    ) -> bool {
        if self.unsat {
            return false;
        }
        let short = match *lits {
            [a, b] => self.add_short_clause([a, b], learnt, watches),
            [a, b, c] => self.add_short_clause([a, b, c], learnt, watches),
            [a, b, c, d] => self.add_short_clause([a, b, c, d], learnt, watches),
            _ => false,
        };
        if short {
            return true;
        }
        let mut buffer = core::mem::take(&mut self.clause_buffer);
        buffer.clear();
        buffer.extend_from_slice(lits);
        let result = self.add_buffered_clause(&mut buffer, learnt, watches);
        self.clause_buffer = buffer;
        result
    }

    /// Adds a clause that is nothing but new to a solver at the top level, as almost all of a
    /// circuit's gates are: of different variables, all there and unassigned. Whether it did;
    /// another clause is left to [`add_buffered_clause`](Self::add_buffered_clause), which does
    /// the same with this one.
    fn add_short_clause<const N: usize>(
        &mut self,
        mut c: [Lit; N],
        learnt: bool,
        watches: Option<[Lit; 2]>,
    ) -> bool {
        if !self.trail_lim.is_empty() || !self.removed.is_empty() {
            return false;
        }
        for end in (1..N).rev() {
            for i in 0..end {
                if c[i + 1] < c[i] {
                    c.swap(i, i + 1);
                }
            }
        }
        if c.windows(2).any(|w| w[0].var() == w[1].var())
            || c.iter()
                .any(|l| self.values.get(l.var() as usize) != Some(&[Value::Unset; 2]))
        {
            return false;
        }
        self.add_normalized_clause(&mut c, learnt, watches)
    }

    fn add_buffered_clause(
        &mut self,
        c: &mut Vec<Lit>,
        learnt: bool,
        watches: Option<[Lit; 2]>,
    ) -> bool {
        c.sort_unstable();
        c.dedup();
        // A tautology is always true.
        if c.windows(2).any(|w| w[0].var() == w[1].var()) {
            self.cancel_until(0);
            return true;
        }
        self.admit(c);
        if self.unsat {
            return false;
        }
        // Literals false at level 0 are dropped (the propagation that made them false is a
        // RUP step, so the shorter clause is too); a true one satisfies the clause.
        if c.iter().any(|&l| self.value(l) == Value::True) {
            return true;
        }
        let original_len = c.len();
        c.retain(|&l| self.value(l) != Value::False);
        if c.len() != original_len || original_len == 0 {
            self.log_add(c);
        }
        self.add_normalized_clause(c, learnt, watches)
    }

    fn add_normalized_clause(
        &mut self,
        c: &mut [Lit],
        learnt: bool,
        watches: Option<[Lit; 2]>,
    ) -> bool {
        match c.len() {
            0 => {
                self.unsat = true;
                false
            }
            1 => {
                self.assign(c[0], Reason::NONE);
                if self.propagate().is_some() {
                    self.contradiction();
                    return false;
                }
                true
            }
            _ => {
                if let Some(watches) = watches {
                    let mut selected = 0;
                    for wanted in watches {
                        if let Some(i) = c[selected..].iter().position(|&l| l == wanted) {
                            c.swap(selected, selected + i);
                            selected += 1;
                        }
                    }
                }
                self.attach(c, learnt, 2);
                true
            }
        }
    }

    /// Adds a clause of two literals or more, watched in the first two: the reason of the
    /// first, when the others are false. The glue matters for a learned one.
    fn attach(&mut self, lits: &[Lit], learnt: bool, glue: u32) -> Reason {
        if !learnt || glue <= TIER2 {
            self.note_new(lits);
        }
        if let &[a, b] = lits {
            self.add_binary(a, b, learnt);
            return Reason::binary(Bin::new(b, learnt, false));
        }
        let c = (self.arena).push(lits, learnt, if learnt { glue } else { 0 });
        self.watch(c);
        self.clauses_mut(usize::from(learnt)).push(c);
        if learnt && self.pace.opening.is_some() {
            self.activity.of.push(0.0);
        }
        Reason::clause(c)
    }

    fn add_binary(&mut self, a: Lit, b: Lit, learnt: bool) {
        (self.bins).push((!a).0 as usize, Bin::new(b, learnt, false));
        (self.bins).push((!b).0 as usize, Bin::new(a, learnt, true));
        self.binaries[usize::from(learnt)] += 2;
    }

    fn decision_level(&self) -> u32 {
        self.trail_lim.len() as u32
    }

    /// Takes back the levels above `level`, decided at level 0 outside the search, without a
    /// trace: phases and decision order stay as they were.
    fn undo_probe(&mut self, level: u32) {
        if self.decision_level() <= level {
            return;
        }
        let keep = self.trail_lim[level as usize];
        for l in self.trail.drain(keep..) {
            self.values[l.var() as usize] = [Value::Unset; 2];
        }
        self.trail_lim.truncate(level as usize);
        self.qhead = keep;
    }

    /// Solves within `max_conflicts` conflicts (see [`solve_within`](Self::solve_within)).
    pub fn solve(&mut self, max_conflicts: u64) -> Answer {
        self.solve_within(Limits::conflicts(max_conflicts))
    }

    /// Solves within `limits`, counted from this call. On [`Answer::Unknown`] the search stays
    /// where it stopped: the next call goes on from there. A zero allowance pauses an
    /// undecided search without work; a contradiction already established is still returned.
    pub fn solve_within(&mut self, limits: Limits) -> Answer {
        self.search(limits, &[], Kind::Whole, Alone)
            .unwrap_or_else(|e| match e {})
    }

    /// Check a theory on each propagated partial trail. The second argument
    /// counts the prefix retained since the previous call, even if a suffix
    /// was unwound and assigned again. A theory lemma must be valid and
    /// all its literals false except possibly the first, which can be unset
    /// to propagate an implication with that clause as reason. Such a solver
    /// is private to the theory and cannot produce a propositional proof.
    pub(crate) fn solve_with_theory<E>(
        &mut self,
        limits: Limits,
        mut theory: impl FnMut(&[Lit], usize, u64, u64) -> Result<Option<Vec<Lit>>, E>,
    ) -> Result<Answer, E> {
        self.solve_guided(limits, |trail, keep, c, p, _| theory(trail, keep, c, p))
    }

    /// The theory can suggest an ordinary decision at a propagation
    /// fixpoint. A hint cannot override an assignment or assert a fact.
    /// Search without guidance keeps the usual phase and activity order.
    pub(crate) fn solve_guided<E>(
        &mut self,
        limits: Limits,
        theory: impl FnMut(&[Lit], usize, u64, u64, &mut Option<Lit>) -> Result<Option<Vec<Lit>>, E>,
    ) -> Result<Answer, E> {
        self.search(limits, &[], Kind::Theory, theory)
    }

    /// [`solve_guided`](Self::solve_guided) under assumptions, decided first and in order.
    /// After [`Answer::Unsat`], [`failed`](Self::failed) names those that conflict with the
    /// clauses and the theory's lemmas.
    pub(crate) fn solve_guided_under<E>(
        &mut self,
        assumptions: &[Lit],
        limits: Limits,
        theory: impl Follow<E>,
    ) -> Result<Answer, E> {
        self.failed.clear();
        let answer = self.search(limits, assumptions, Kind::Theory, theory);
        self.cancel_until(0);
        answer
    }

    /// The assumptions the last refutation under assumptions rests on.
    pub(crate) fn failed(&self) -> &[Lit] {
        &self.failed
    }

    /// Solves under `assumptions`, decided first and in order, within `limits` counted from
    /// this call. [`Answer::Unsat`] when the clauses and the assumptions together are
    /// contradictory; the clauses alone are then still satisfiable unless
    /// [`is_unsat`](Self::is_unsat) says so. Assumptions are decisions, so every clause
    /// learned on the way follows from the clauses alone: it is logged and kept, and once the
    /// answer is `Unsat` the negation of the assumptions follows from them by unit propagation
    /// ([`add_rup_clause`](Self::add_rup_clause) accepts it). The search starts at the top
    /// level and ends there: unlike [`solve_within`](Self::solve_within), an unfinished call
    /// is not resumed.
    pub(super) fn solve_assuming(&mut self, assumptions: &[Lit], limits: Limits) -> Answer {
        self.failed.clear();
        let answer = self
            .search(limits, assumptions, Kind::Assuming, Alone)
            .unwrap_or_else(|e| match e {});
        self.cancel_until(0);
        answer
    }

    /// The search of every call above.
    fn search<E>(
        &mut self,
        limits: Limits,
        assumptions: &[Lit],
        kind: Kind,
        mut theory: impl Follow<E>,
    ) -> Result<Answer, E> {
        if self.unsat {
            return Ok(Answer::Unsat);
        }
        if limits.conflicts == 0 || limits.propagations == 0 {
            return Ok(Answer::Unknown);
        }
        let (c0, p0) = (self.conflicts, self.propagations);
        let propagation_stop = p0.saturating_add(limits.propagations);
        match kind {
            Kind::Whole => {}
            Kind::Assuming => self.admit(assumptions),
            Kind::Theory => {
                // The theory reads the trail: every variable is on it, in the order of the
                // levels.
                if !assumptions.is_empty() {
                    self.admit(assumptions);
                }
                self.restore_all();
                if self.mixed != ORDERED {
                    self.cancel_until(0);
                }
            }
        }
        if self.unsat {
            return Ok(Answer::Unsat);
        }
        // Clauses that came back are propagated to the end: what that takes beyond the limit
        // is owed.
        let beyond = self.propagations.saturating_sub(propagation_stop);
        self.propagations -= beyond;
        self.upkeep.debt += beyond;
        let mut retained = 0;
        self.followed = kind == Kind::Theory;
        let style = theory.style();
        self.away = match style {
            Style::Atoms => backtrack::AWAY,
            _ => u32::MAX,
        };
        let opens = kind != Kind::Theory || style == Style::Circuits;
        loop {
            if self.upkeep.debt > 0 {
                self.propagations += self.pay(propagation_stop - self.propagations);
                if self.propagations >= propagation_stop {
                    return Ok(Answer::Unknown);
                }
            }
            // Backjumping resets qhead to the exact surviving prefix,
            // before the new asserting literal is propagated.
            retained = retained.min(self.qhead);
            self.reinstate();
            let learned = if let Some(c) = self.propagate_until(propagation_stop) {
                // (A theory is told how much of the trail is as it was: levels go from the end.)
                let chronological = kind != Kind::Theory && self.pace.opening.is_none();
                self.learn(c, chronological, assumptions.len() as u32)
            } else {
                if self.propagations >= propagation_stop {
                    return Ok(Answer::Unknown);
                }
                let mut hint = None;
                let lemma = theory.step(
                    &self.trail,
                    retained,
                    self.conflicts - c0,
                    self.propagations - p0,
                    &mut hint,
                )?;
                retained = self.trail.len();
                if let Some(mut clause) = lemma {
                    if clause
                        .first()
                        .is_some_and(|&l| self.value(l) == Value::Unset)
                    {
                        self.imply_theory(&mut clause);
                        continue;
                    }
                    self.learn_theory(clause)
                } else {
                    if opens && (self.pace.opening).is_some_and(|end| self.propagations >= end) {
                        self.end_opening();
                        continue;
                    }
                    if self.upkeep_due() {
                        self.cancel_until(0);
                        retained = retained.min(self.qhead);
                        self.inprocess(kind == Kind::Whole);
                        if self.unsat {
                            return Ok(Answer::Unsat);
                        }
                        continue;
                    }
                    if self.restart(assumptions.len() as u32, kind) {
                        continue;
                    }
                    let level = self.decision_level() as usize;
                    let d = if let Some(&a) = assumptions.get(level) {
                        match self.value(a) {
                            // Already true: an empty level keeps levels and assumptions
                            // aligned.
                            Value::True => {
                                self.trail_lim.push(self.trail.len());
                                continue;
                            }
                            // Falsified by the assumptions before it (and the clauses).
                            Value::False => {
                                self.analyze_final(a);
                                return Ok(Answer::Unsat);
                            }
                            Value::Unset => a,
                        }
                    } else {
                        let next = match hint.filter(|&l| self.value(l) == Value::Unset) {
                            Some(l) => Next::Decide(l),
                            // What the last conflicts were about goes first.
                            None => match theory.next() {
                                Next::Decide(_) if self.order.hot(&self.values) => Next::Own,
                                next => next,
                            },
                        };
                        let own = match next {
                            Next::Decide(l) if self.value(l) == Value::Unset => Some(l),
                            Next::Enough => None,
                            _ => self.order.take(&self.values).map(|v| {
                                let phase = theory.phase(v);
                                Lit::new(
                                    v,
                                    phase.unwrap_or_else(|| self.phases.of(v, self.order.stable())),
                                )
                            }),
                        };
                        let Some(l) = own else {
                            let mut model: Vec<bool> =
                                self.values.iter().map(|v| v[0] == Value::True).collect();
                            self.removed.extend(&mut model);
                            self.cancel_until(0);
                            return Ok(Answer::Sat(model));
                        };
                        l
                    };
                    self.decisions += 1;
                    self.trail_lim.push(self.trail.len());
                    self.assign(d, Reason::NONE);
                    continue;
                }
            };
            if !learned {
                return Ok(Answer::Unsat);
            }
            if self.conflicts - c0 >= limits.conflicts || self.propagations >= propagation_stop {
                return Ok(Answer::Unknown);
            }
        }
    }

    /// Enqueue a theory implication at the highest level of its
    /// antecedents. Watch one of those literals so backtracking below
    /// that level leaves both watches unassigned.
    fn imply_theory(&mut self, clause: &mut Vec<Lit>) {
        debug_assert!(self.proof.is_none());
        debug_assert!(clause[1..].iter().all(|&l| self.value(l) == Value::False));
        // A literal false at level 0 has no place in a clause: `simplify` looks only at what
        // was fixed since it ran last. Until it first runs, after the opening, the clause stays
        // as it came: a binary one would propagate before others.
        if self.simplified > 0 {
            let implied = clause[0];
            clause.retain(|&l| l == implied || self.vars[l.var() as usize].level > 0);
        }
        let (level, at) = clause[1..]
            .iter()
            .enumerate()
            .map(|(i, l)| (self.vars[l.var() as usize].level, i + 1))
            .max()
            .unwrap_or((0, 0));
        let reason = if level == 0 {
            self.cancel_until(0);
            Reason::NONE
        } else {
            clause.swap(1, at);
            self.attach(clause, true, clause.len() as u32)
        };
        self.assign_early(clause[0], reason, level);
    }

    fn learn_theory(&mut self, clause: Vec<Lit>) -> bool {
        debug_assert!(self.proof.is_none());
        debug_assert!(clause.iter().all(|&l| self.value(l) == Value::False));
        let level = clause
            .iter()
            .map(|l| self.vars[l.var() as usize].level)
            .max()
            .unwrap_or(0);
        self.cancel_until(level);
        self.lemma = clause;
        self.learn(Conflict::Lemma, false, 0)
    }

    /// Learns from the conflict: the first-UIP clause, logged, kept and asserted after
    /// backtracking (chronologically if that is allowed and pays, but never into the `fixed`
    /// first levels when the clause belongs there). `false` when the conflict is at the top
    /// level: the formula is unsatisfiable, which is recorded.
    fn learn(&mut self, conflict: Conflict, chronological: bool, fixed: u32) -> bool {
        self.conflicts += 1;
        if self.mixed != ORDERED && !self.raise(conflict) {
            return true;
        }
        let Some(&clean) = self.trail_lim.last() else {
            self.contradiction();
            return false;
        };
        if self.order.stable() {
            // Every level but the last propagated without conflict.
            self.phases.reached(&self.trail[..clean]);
        }
        let (back, glue) = self.analyze(conflict);
        self.lemmas += 1;
        if self.order.focused() {
            self.pace.fast.update(f64::from(glue));
            self.pace.slow.update(f64::from(glue));
        }
        let to = if chronological && back > 0 && back >= fixed {
            self.chronological_level(back)
        } else if self.followed && back > 0 && self.decision_level() - back > self.away {
            self.decision_level() - 1
        } else {
            back
        };
        self.cancel_until(to);
        let learnt = core::mem::take(&mut self.learnt_lits);
        self.log_add(&learnt);
        let reason = match learnt[..] {
            [_] => Reason::NONE,
            _ => self.attach(&learnt, true, glue),
        };
        if let Because::Clause(c) = reason.why() {
            self.arena.set_used(c, if glue <= TIER2 { 2 } else { 1 });
        }
        if self.followed {
            self.assign_early(learnt[0], reason, back);
            self.reinstate();
        } else {
            self.assign_at(learnt[0], reason, back);
        }
        self.learnt_lits = learnt;
        if self.pace.opening.is_some() {
            if let Because::Clause(c) = reason.why() {
                self.bump_clause(c);
            }
            self.activity.decay();
            if self.conflicts >= self.pace.reduce_at {
                self.pace.reduce_at =
                    self.conflicts + self.every(1500 + 100 * (self.conflicts / 2000).isqrt());
                self.reduce_opening();
            }
        }
        true
    }

    /// So many conflicts, but for tests that want everything to happen soon.
    fn every(&self, conflicts: u64) -> u64 {
        #[cfg(test)]
        if self.stressed {
            return 1 + conflicts / 1024;
        }
        conflicts
    }

    /// Starts the search proper, with what the opening learned, as if it had made no decision.
    fn end_opening(&mut self) {
        self.cancel_until(0);
        self.phases.reset();
        self.order.start(&self.removed);
        self.pace.opening = None;
        self.activity = ClauseActivity::default();
        self.pace.luby = 0;
        self.pace.restart_at = self.conflicts + 2;
        self.pace.reduce_at = self.conflicts + self.every(REDUCE);
        self.pace.switch_at = self.conflicts + self.every(FIRST_PHASE);
        self.pace.rephase_at = self.conflicts + self.every(REPHASE);
        self.start_upkeep();
    }

    /// What is due between two decisions, at a propagation fixpoint: reduction, a change of
    /// mode or phases, a restart (to the end of the `fixed` first levels at most). Whether
    /// the search has to propagate again.
    fn restart(&mut self, fixed: u32, kind: Kind) -> bool {
        if self.pace.opening.is_some() {
            return self.restart_opening(fixed, kind);
        }
        if self.conflicts >= self.pace.reduce_at {
            self.pace.reductions += 1;
            self.pace.reduce_at = self.conflicts + self.every(REDUCE) * (self.pace.reductions + 1);
            self.reduce();
        }
        let due = self.switch_mode()
            || self.conflicts >= self.pace.restart_at
                && (self.order.stable() || self.pace.fast.value > 1.1 * self.pace.slow.value);
        if !due {
            return false;
        }
        if self.order.stable() {
            self.phases.reached(&self.trail);
            self.pace.luby += 1;
            self.pace.restart_at =
                self.conflicts + self.every(STABLE_RESTART) * luby(self.pace.luby - 1);
        } else {
            self.pace.restart_at = self.conflicts + 2;
        }
        if self.conflicts >= self.pace.rephase_at {
            self.pace.rephases += 1;
            self.pace.rephase_at = self.conflicts + self.every(REPHASE) * (self.pace.rephases + 1);
            self.cancel_until(fixed.min(self.decision_level()));
            self.phases.change();
        }
        let keep = self.reusable_levels().max(fixed).min(self.decision_level());
        self.cancel_until(keep);
        true
    }

    /// [`restart`](Self::restart) in the opening: in Luby's sequence.
    fn restart_opening(&mut self, fixed: u32, kind: Kind) -> bool {
        if self.conflicts < self.pace.restart_at {
            return false;
        }
        self.pace.luby += 1;
        self.pace.restart_at = self.conflicts + self.every(OPENING_RESTART) * luby(self.pace.luby);
        let keep = match kind {
            // Keep decided assumptions and their propagations across restarts.
            Kind::Assuming => fixed.min(self.decision_level()),
            _ => self.unrivalled_levels(),
        };
        self.cancel_until(keep);
        true
    }

    /// The decision levels a restart in the opening can keep: a prefix whose decisions have no
    /// less activity than any variable the restart would free. Those that are implied now
    /// could be decided first after it, so they count too.
    fn unrivalled_levels(&mut self) -> u32 {
        let Some(next) = self.order.next(&self.values) else {
            return self.decision_level();
        };
        let mut rival = self.order.score(next);
        let mut keep = self.decision_level();
        let mut end = self.trail.len();
        for level in (0..self.trail_lim.len()).rev() {
            let start = self.trail_lim[level];
            for l in &self.trail[start..end] {
                rival = rival.max(self.order.score(l.var()));
            }
            let decided = (self.trail.get(start)).map_or(0.0, |d| self.order.score(d.var()));
            if decided < rival {
                keep = level as u32;
            }
            end = start;
        }
        keep
    }

    /// Changes between the focused and the stable mode when it is time: whether it did.
    fn switch_mode(&mut self) -> bool {
        if self.conflicts < self.pace.switch_at {
            return false;
        }
        // From the second one, each phase takes twice the conflicts of the one before.
        self.pace.switch_at =
            self.conflicts + (self.every(SECOND_PHASE) << self.pace.switches.min(32));
        self.pace.switches += 1;
        self.pace.luby = 0;
        self.order.switch(!self.order.stable(), &self.removed);
        true
    }

    /// The decision levels a restart can keep (van der Tak, Ramos and Heule, "Reusing the
    /// Assignment Trail in CDCL Solvers", 2011): those whose decisions come before the next
    /// one in the current order, which the search would make again.
    fn reusable_levels(&mut self) -> u32 {
        // With every variable assigned, keep the completed model instead of undoing and
        // rebuilding it.
        let Some(next) = self.order.next(&self.values) else {
            return self.decision_level();
        };
        (self.trail_lim.iter())
            .take_while(|&&at| {
                self.trail
                    .get(at)
                    .is_some_and(|d| self.order.precedes(d.var(), next))
            })
            .count() as u32
    }

    /// Whether the clauses are known to be contradictory.
    pub(super) fn is_unsat(&self) -> bool {
        self.unsat
    }

    /// Adds `clauses` proved by another solver over a subset of these clauses (in the same
    /// variables): `justification`'s additions, that proof's steps, are logged first. Each of
    /// them followed by unit propagation from the other solver's clauses and the additions
    /// before it, so it does from this solver's, a superset (its deletions are dropped: a
    /// clause kept longer only helps propagation). The clauses are logged too, though they are
    /// among the additions: this solver may hold one already, and a checker needs as many
    /// copies as there are to delete. `false` when the formula is now known unsatisfiable.
    pub(super) fn import(&mut self, justification: Vec<Step>, clauses: &[Vec<Lit>]) -> bool {
        if let Some(p) = &mut self.proof {
            p.extend(
                justification
                    .into_iter()
                    .filter(|s| matches!(s, Step::Add(_))),
            );
        }
        for c in clauses {
            self.log_add(c);
            if !self.add_incoming_clause(c, true, None) {
                return false;
            }
        }
        !self.unsat
    }
}

/// The Luby sequence 1, 1, 2, 1, 1, 2, 4, ... (restart `i`'s length in units).
fn luby(i: u32) -> u64 {
    let mut size = 1u64;
    let mut seq = 0u32;
    let x = u64::from(i);
    while size < x + 1 {
        seq += 1;
        size = 2 * size + 1;
    }
    let mut x = x;
    while size - 1 != x {
        size = (size - 1) >> 1;
        seq -= 1;
        x %= size;
    }
    1 << seq
}
