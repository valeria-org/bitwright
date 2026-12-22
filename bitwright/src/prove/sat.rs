//! A conflict-driven clause-learning SAT solver: two watched literals with blockers, VSIDS
//! decisions with phase saving, first-UIP learning with recursive minimization, Luby restarts,
//! and a learned-clause database reduced by literal block distance. Every learned clause is a
//! reverse-unit-propagation (RUP) consequence of the clauses before it, so the solver can log
//! a DRUP proof (additions and deletions) that [`super::drup`] checks independently.
//!
//! Written from the published descriptions of these techniques (Marques-Silva and Sakallah's
//! GRASP learning, Moskewicz et al.'s watched literals and VSIDS, Eén and Sörensson's MiniSat
//! paper, Audemard and Simon's LBD, Wetzler, Heule and Hunt's DRAT format), not from any
//! solver's code.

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

    /// Adds a clause.
    fn add_clause(&mut self, lits: &[Lit]);

    /// Adds a clause, with two of its literals to watch first if the search can use the
    /// hint. The default ignores it.
    fn add_clause_watching(&mut self, lits: &[Lit], watches: [Lit; 2]) {
        let _ = watches;
        self.add_clause(lits);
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

    fn add_clause(&mut self, lits: &[Lit]) {
        Solver::add_clause(self, lits);
    }

    fn add_clause_watching(&mut self, lits: &[Lit], watches: [Lit; 2]) {
        Solver::add_clause_watching(self, lits, watches);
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

    fn add_clause(&mut self, lits: &[Lit]) {
        (**self).add_clause(lits);
    }

    fn add_clause_watching(&mut self, lits: &[Lit], watches: [Lit; 2]) {
        (**self).add_clause_watching(lits, watches);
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

/// A clause: its literals are `arena[start..start + len]`, the two watched ones first.
#[derive(Copy, Clone)]
struct Clause {
    start: u32,
    /// Only clauses of length at least two are attached. A length of
    /// zero marks a deleted clause until its arena space is collected.
    len: u32,
}

#[derive(Copy, Clone, Default)]
struct ClauseScore {
    /// Original and temporary clauses have zero LBD. Every learned
    /// clause contains its asserting literal, so its LBD is positive.
    lbd: u32,
    activity: f32,
}

impl Clause {
    fn deleted(self) -> bool {
        self.len == 0
    }
}

#[derive(Copy, Clone)]
struct Watch {
    clause: u32,
    /// A literal of the clause: when it is true, the clause is (for a binary clause, the other
    /// literal, which the watched one's falsity implies).
    blocker: Lit,
}

/// A CDCL solver. Clauses are added, then [`solve`](Self::solve) is called; a call that ends
/// on its limits keeps the search where it stopped, so the next call goes on from there, and
/// calls of `a` then `b` conflicts do exactly what one call of `a + b` would. Adding a clause
/// after a call starts the search again from the top level, keeping what was learned.
#[derive(Clone)]
pub struct Solver {
    clauses: Vec<Clause>,
    /// Propagation only reads clause ranges. Keep activity and LBD in
    /// a separate array so each hot entry takes eight bytes.
    scores: Vec<ClauseScore>,
    /// Premises before the first learned clause have no scores and are
    /// never removed. Every later clause, including a new premise, has
    /// an entry at its ID minus this offset.
    score_base: usize,
    /// Every clause's literals, one after another.
    arena: Vec<Lit>,
    /// Reused while normalizing incoming clauses; never retained as a clause's storage.
    clause_buffer: Vec<Lit>,
    /// Literals of deleted clauses still in the arena.
    wasted: usize,
    /// Clauses of three or more literals, under the negation of each watched literal.
    watches: Vec<Vec<Watch>>,
    /// Binary clauses, likewise (the other literal as the blocker).
    bins: Vec<Vec<Watch>>,
    /// Positive and negative literal values, updated together on assignment/backtrack.
    /// Propagation can read its watch's literal directly without decoding polarity.
    values: Vec<[Value; 2]>,
    level: Vec<u32>,
    reason: Vec<u32>,
    trail: Vec<Lit>,
    trail_lim: Vec<usize>,
    qhead: usize,
    activity: Vec<f64>,
    var_inc: f64,
    cla_inc: f32,
    heap: Heap,
    phase: Vec<bool>,
    seen: Vec<u8>,
    /// The formula is already contradictory (an empty clause, or a top-level conflict).
    unsat: bool,
    /// After [`solve_assuming`](Self::solve_assuming) answered `Unsat`: assumptions that are
    /// contradictory with the clauses (none when the clauses alone are).
    failed: Vec<Lit>,
    proof: Option<Vec<Step>>,
    /// Restarts so far (the index into the Luby sequence).
    restarts: u32,
    /// Conflicts since the last restart.
    here: u64,
    /// When to reduce the learned clauses next (in conflicts).
    next_reduce: u64,
    /// Learned clauses not deleted.
    learnts: usize,
    /// Indices of live learned clauses in `clauses` (so `reduce` and rescaling skip problem CNF).
    learnt_ids: Vec<u32>,
    /// Reusable scratch for conflict analysis and LBD stamping.
    analyze_learnt: Vec<Lit>,
    analyze_clear: Vec<Lit>,
    analyze_stack: Vec<(Var, u32, u32)>,
    lbd_seen: Vec<u32>,
    lbd_stamp: u32,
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

impl core::fmt::Debug for Solver {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Solver")
            .field("vars", &self.values.len())
            .field("clauses", &self.clauses.len())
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

impl Solver {
    /// An empty solver.
    pub fn new() -> Solver {
        Solver {
            clauses: Vec::new(),
            scores: Vec::new(),
            score_base: 0,
            arena: Vec::new(),
            clause_buffer: Vec::new(),
            wasted: 0,
            watches: Vec::new(),
            bins: Vec::new(),
            values: Vec::new(),
            level: Vec::new(),
            reason: Vec::new(),
            trail: Vec::new(),
            trail_lim: Vec::new(),
            qhead: 0,
            activity: Vec::new(),
            var_inc: 1.0,
            cla_inc: 1.0,
            heap: Heap::default(),
            phase: Vec::new(),
            seen: Vec::new(),
            unsat: false,
            failed: Vec::new(),
            proof: None,
            restarts: 0,
            here: 0,
            next_reduce: 2000,
            learnts: 0,
            learnt_ids: Vec::new(),
            analyze_learnt: Vec::new(),
            analyze_clear: Vec::new(),
            analyze_stack: Vec::new(),
            lbd_seen: Vec::new(),
            lbd_stamp: 0,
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
        self.clauses.iter().filter(|c| !c.deleted()).count()
    }

    /// The normalized formula before a decision or unit assignment. A
    /// structural pre-solver must see all constraints, including units
    /// which would otherwise be represented only on the trail.
    pub(crate) fn unassigned_clauses(&self) -> Option<impl Iterator<Item = &[Lit]> + Clone> {
        if self.unsat || !self.trail.is_empty() {
            return None;
        }
        Some(
            self.clauses
                .iter()
                .filter(|c| !c.deleted())
                .map(|c| &self.arena[c.start as usize..(c.start + c.len) as usize]),
        )
    }

    /// The immediate consequences of a literal through binary clauses.
    #[cfg(feature = "smtlib")]
    pub(crate) fn binary_implications(&self, l: Lit) -> impl Iterator<Item = Lit> + '_ {
        self.bins[l.0 as usize].iter().map(|w| w.blocker)
    }

    /// The number of learned clauses kept.
    pub fn num_learnts(&self) -> usize {
        self.learnts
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
            self.unsat = true;
            return None;
        }
        Some(&self.trail)
    }

    /// A new variable.
    pub fn new_var(&mut self) -> Var {
        let v = self.values.len() as u32;
        self.values.push([Value::Unset; 2]);
        self.level.push(0);
        self.reason.push(NO_REASON);
        self.activity.push(0.0);
        self.phase.push(false);
        self.seen.push(0);
        self.watches.push(Vec::new());
        self.watches.push(Vec::new());
        self.bins.push(Vec::new());
        self.bins.push(Vec::new());
        self.heap.insert(v, &self.activity);
        v
    }

    fn value(&self, l: Lit) -> Value {
        self.values.as_flattened()[l.0 as usize]
    }

    pub(super) fn prefer_selector(&mut self, l: Lit) {
        self.activity[l.var() as usize] = 0.5;
        self.phase[l.var() as usize] = l.is_neg();
        self.heap.update(l.var(), &self.activity);
    }

    fn lits(&self, c: u32) -> &[Lit] {
        let c = self.clauses[c as usize];
        &self.arena[c.start as usize..(c.start + c.len) as usize]
    }

    /// Bind a literal on a private unsearched template. Leave propagation on the
    /// trail for `solve_within`, so it is subject to the target's propagation limit.
    pub(super) fn bind_root(&mut self, l: Lit) -> bool {
        debug_assert_eq!(self.decision_level(), 0);
        match self.value(l) {
            Value::False => false,
            Value::True => true,
            Value::Unset => {
                self.assign(l, NO_REASON);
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
            if let Some(proof) = &mut self.proof {
                proof.push(Step::Add(buffer.clone()));
            }
            self.add_normalized_clause(&mut buffer, true, None)
        };
        self.clause_buffer = buffer;
        result
    }

    /// Whether `lits` follows from the clauses by reverse unit propagation: at the top level,
    /// with every literal of it false, propagation meets a conflict. (A conflict at the top
    /// level alone makes the formula unsatisfiable, which is recorded.)
    fn follows_by_propagation(&mut self, lits: &[Lit]) -> bool {
        self.cancel_until(0);
        for &l in lits {
            while l.var() >= self.num_vars() {
                self.new_var();
            }
        }
        if self.propagate().is_some() {
            self.unsat = true;
            if let Some(p) = &mut self.proof {
                p.push(Step::Add(Vec::new()));
            }
            return true;
        }
        if lits.iter().any(|&l| self.value(l) == Value::True) {
            return true;
        }
        let mark = self.trail.len();
        self.trail_lim.push(mark);
        let mut conflict = false;
        for &l in lits {
            match self.value(l) {
                Value::Unset => self.assign(!l, NO_REASON),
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
        // Undone without a trace: the phases the search saved stay as they were.
        let saved: Vec<(usize, bool)> = self.trail[mark..]
            .iter()
            .map(|l| (l.var() as usize, self.phase[l.var() as usize]))
            .collect();
        self.cancel_until(0);
        for (v, phase) in saved {
            self.phase[v] = phase;
        }
        conflict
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
        let mut buffer = core::mem::take(&mut self.clause_buffer);
        buffer.clear();
        buffer.extend_from_slice(lits);
        let result = self.add_buffered_clause(&mut buffer, learnt, watches);
        self.clause_buffer = buffer;
        result
    }

    fn add_buffered_clause(
        &mut self,
        c: &mut Vec<Lit>,
        learnt: bool,
        watches: Option<[Lit; 2]>,
    ) -> bool {
        self.cancel_until(0);
        c.sort_unstable();
        c.dedup();
        // A tautology is always true.
        if c.windows(2).any(|w| w[0].var() == w[1].var()) {
            return true;
        }
        for &l in c.iter() {
            while l.var() >= self.num_vars() {
                self.new_var();
            }
        }
        // Literals false at level 0 are dropped (the propagation that made them false is a
        // RUP step, so the shorter clause is too); a true one satisfies the clause.
        if c.iter().any(|&l| self.value(l) == Value::True) {
            return true;
        }
        let original_len = c.len();
        c.retain(|&l| self.value(l) != Value::False);
        if (c.len() != original_len || original_len == 0)
            && let Some(p) = &mut self.proof
        {
            p.push(Step::Add(c.clone()));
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
                self.assign(c[0], NO_REASON);
                if self.propagate().is_some() {
                    self.unsat = true;
                    if let Some(p) = &mut self.proof {
                        p.push(Step::Add(Vec::new()));
                    }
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
                self.attach(c, learnt, if learnt { 2 } else { 0 });
                true
            }
        }
    }

    fn attach(&mut self, lits: &[Lit], learnt: bool, lbd: u32) -> u32 {
        debug_assert_eq!(learnt, lbd > 0);
        let idx = self.clauses.len() as u32;
        let list = if lits.len() == 2 {
            &mut self.bins
        } else {
            &mut self.watches
        };
        list[(!lits[0]).0 as usize].push(Watch {
            clause: idx,
            blocker: lits[1],
        });
        list[(!lits[1]).0 as usize].push(Watch {
            clause: idx,
            blocker: lits[0],
        });
        self.clauses.push(Clause {
            start: self.arena.len() as u32,
            len: lits.len() as u32,
        });
        if !learnt && self.scores.is_empty() {
            self.score_base += 1;
        } else {
            self.scores.push(ClauseScore { lbd, activity: 0.0 });
        }
        self.arena.extend_from_slice(lits);
        if learnt {
            self.learnts += 1;
            self.learnt_ids.push(idx);
        }
        idx
    }

    fn decision_level(&self) -> u32 {
        self.trail_lim.len() as u32
    }

    fn assign(&mut self, l: Lit, reason: u32) {
        let v = l.var() as usize;
        self.values[v] = if l.is_neg() {
            [Value::False, Value::True]
        } else {
            [Value::True, Value::False]
        };
        self.level[v] = self.decision_level();
        self.reason[v] = reason;
        self.trail.push(l);
    }

    /// Unit propagation from `qhead`: the conflicting clause, if any.
    fn propagate(&mut self) -> Option<u32> {
        self.propagate_until(u64::MAX)
    }

    /// Complete each literal's watch list before pausing, leaving the remaining trail queued.
    fn propagate_until(&mut self, stop: u64) -> Option<u32> {
        let dl = self.decision_level();
        while self.qhead < self.trail.len() && self.propagations < stop {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            self.propagations += 1;
            // Binary clauses with ¬p: the other literal holds.
            let pi = p.0 as usize;
            for &w in &self.bins[pi] {
                match self.values.as_flattened()[w.blocker.0 as usize] {
                    Value::True => {}
                    Value::Unset => {
                        let v = w.blocker.var() as usize;
                        self.values[v] = if w.blocker.is_neg() {
                            [Value::False, Value::True]
                        } else {
                            [Value::True, Value::False]
                        };
                        self.level[v] = dl;
                        self.reason[v] = w.clause;
                        self.trail.push(w.blocker);
                    }
                    Value::False => {
                        self.qhead = self.trail.len();
                        return Some(w.clause);
                    }
                }
            }
            // Skip the long-clause loop on a purely binary implication.
            if self.watches[pi].is_empty() {
                continue;
            }
            let mut ws = core::mem::take(&mut self.watches[pi]);
            let false_lit = !p;
            let mut out = 0;
            for i in 0..ws.len() {
                let w = ws[i];
                if self.value(w.blocker) == Value::True {
                    ws[out] = w;
                    out += 1;
                    continue;
                }
                let c = &self.clauses[w.clause as usize];
                if c.deleted() {
                    continue;
                }
                let clause = &mut self.arena[c.start as usize..(c.start + c.len) as usize];
                // Put the falsified watch second. The first is the implied
                // literal if the search for a replacement fails.
                let [a, b, others @ ..] = clause else {
                    unreachable!("two watches")
                };
                // Each live watch belongs to the first two slots. Cancel
                // the known literal to recover the other without branching.
                debug_assert!(*a == false_lit || *b == false_lit);
                let first = Lit(a.0 ^ b.0 ^ false_lit.0);
                *a = first;
                *b = false_lit;
                let kept = Watch {
                    clause: w.clause,
                    blocker: first,
                };
                let values = self.values.as_flattened();
                let value = values[first.0 as usize];
                if value != Value::True {
                    if let Some(new) = others
                        .iter_mut()
                        .find(|l| values[l.0 as usize] != Value::False)
                    {
                        core::mem::swap(b, new);
                        self.watches[(!*b).0 as usize].push(kept);
                        continue;
                    }
                    if value == Value::False {
                        ws[out] = kept;
                        // Preserve the unexamined suffix, including watches
                        // after any that were moved to a different list.
                        if i > out {
                            ws.copy_within(i + 1.., out + 1);
                            ws.truncate(ws.len() - (i - out));
                        }
                        self.watches[pi] = ws;
                        self.qhead = self.trail.len();
                        return Some(w.clause);
                    }
                    self.assign(first, w.clause);
                }
                ws[out] = kept;
                out += 1;
            }
            ws.truncate(out);
            self.watches[pi] = ws;
        }
        None
    }

    fn bump_var(&mut self, v: Var) {
        let a = &mut self.activity[v as usize];
        *a += self.var_inc;
        if *a > 1e100 {
            for x in &mut self.activity {
                *x *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
        self.heap.decrease(v, &self.activity);
    }

    fn bump_clause(&mut self, c: u32) {
        let cl = &mut self.scores[c as usize - self.score_base];
        cl.activity += self.cla_inc;
        if cl.activity > 1e20 {
            for &i in &self.learnt_ids {
                self.scores[i as usize - self.score_base].activity *= 1e-20;
            }
            self.cla_inc *= 1e-20;
        }
    }

    /// Makes `l` the first literal of clause `c` (a reason clause, whose implied literal is
    /// `l`).
    fn implied_first(&mut self, c: u32, l: Lit) {
        let cl = self.clauses[c as usize];
        let s = cl.start as usize;
        if self.arena[s] != l {
            let k = self.arena[s..s + cl.len as usize]
                .iter()
                .position(|&x| x == l)
                .unwrap_or(0);
            self.arena.swap(s, s + k);
        }
    }

    fn next_lbd_stamp(&mut self) -> u32 {
        let need_levels = self.decision_level() as usize + 1;
        if self.lbd_seen.len() < need_levels {
            self.lbd_seen.resize(need_levels, 0);
        }
        self.lbd_stamp = self.lbd_stamp.wrapping_add(1);
        if self.lbd_stamp == 0 {
            self.lbd_seen.fill(0);
            self.lbd_stamp = 1;
        }
        self.lbd_stamp
    }

    fn compute_clause_lbd(&mut self, start: u32, len: u32) -> u32 {
        let stamp = self.next_lbd_stamp();
        let mut lbd = 0u32;
        for k in start as usize..(start + len) as usize {
            let lv = self.level[self.arena[k].var() as usize] as usize;
            if lv == 0 {
                continue;
            }
            if lv >= self.lbd_seen.len() {
                self.lbd_seen.resize(lv + 1, 0);
            }
            if self.lbd_seen[lv] != stamp {
                self.lbd_seen[lv] = stamp;
                lbd += 1;
            }
        }
        lbd.max(1)
    }

    /// First-UIP conflict analysis: the learned clause (asserting literal first), the level to
    /// go back to, and its literal block distance.
    fn analyze(&mut self, confl: u32) -> (Vec<Lit>, u32, u32) {
        let mut learnt = core::mem::take(&mut self.analyze_learnt);
        learnt.clear();
        learnt.push(Lit(0));
        let mut path = 0;
        let mut p: Option<Lit> = None;
        let mut idx = self.trail.len();
        let mut confl = confl;
        loop {
            debug_assert_ne!(confl, NO_REASON, "a reason for every implied literal");
            let c = confl;
            let cl = self.clauses[c as usize];
            if let Some(score) = (c as usize).checked_sub(self.score_base)
                && self.scores[score].lbd > 0
            {
                self.bump_clause(c);
                let lbd = self.scores[score].lbd;
                if lbd > 2 {
                    let new_lbd = self.compute_clause_lbd(cl.start, cl.len);
                    if new_lbd < lbd {
                        self.scores[score].lbd = new_lbd;
                    }
                }
            }
            // A reason's first literal is the implied one (`p`), skipped.
            let s = cl.start as usize + usize::from(p.is_some());
            for k in s..(cl.start + cl.len) as usize {
                let q = self.arena[k];
                let v = q.var() as usize;
                if self.seen[v] == 0 && self.level[v] > 0 {
                    self.bump_var(q.var());
                    self.seen[v] = 1;
                    if self.level[v] >= self.decision_level() {
                        path += 1;
                    } else {
                        learnt.push(q);
                    }
                }
            }
            // The next literal of the trail marked seen.
            loop {
                idx -= 1;
                if self.seen[self.trail[idx].var() as usize] != 0 {
                    break;
                }
            }
            let l = self.trail[idx];
            p = Some(l);
            confl = self.reason[l.var() as usize];
            self.seen[l.var() as usize] = 0;
            path -= 1;
            if path == 0 {
                break;
            }
            if confl != NO_REASON {
                self.implied_first(confl, l);
            }
        }
        learnt[0] = !p.expect("a UIP");
        // Recursive minimization with poison caching: drop literals implied by the others.
        let abstract_levels = learnt[1..].iter().fold(0u32, |acc, l| {
            acc | (1 << (self.level[l.var() as usize] & 31))
        });
        let asserting = learnt[0];
        let mut to_clear = core::mem::take(&mut self.analyze_clear);
        to_clear.clear();
        to_clear.extend_from_slice(&learnt);
        learnt.retain(|&l| {
            l == asserting
                || self.reason[l.var() as usize] == NO_REASON
                || !self.redundant(l, abstract_levels, &mut to_clear)
        });
        for &l in &to_clear {
            self.seen[l.var() as usize] = 0;
        }
        self.analyze_clear = to_clear;
        // The backtrack level: the highest level among the rest, that literal second.
        let mut bt = 0;
        if learnt.len() > 1 {
            let mut max_i = 1;
            for i in 2..learnt.len() {
                if self.level[learnt[i].var() as usize] > self.level[learnt[max_i].var() as usize] {
                    max_i = i;
                }
            }
            learnt.swap(1, max_i);
            bt = self.level[learnt[1].var() as usize];
        }
        let stamp = self.next_lbd_stamp();
        let mut lbd = 0u32;
        for &l in &learnt {
            let lv = self.level[l.var() as usize] as usize;
            if self.lbd_seen[lv] != stamp {
                self.lbd_seen[lv] = stamp;
                lbd += 1;
            }
        }
        (learnt, bt, lbd)
    }

    /// Whether `l` (in the learned clause) is implied by the clause's other literals, through
    /// the reasons of the literals it depends on. Uses `seen[v] = 1` for in-clause/redundant
    /// variables and `seen[v] = 2` for poisoned (known non-redundant) variables.
    fn redundant(&mut self, l: Lit, abstract_levels: u32, to_clear: &mut Vec<Lit>) -> bool {
        let c0 = self.reason[l.var() as usize];
        if c0 == NO_REASON {
            return false;
        }
        self.analyze_stack.clear();
        self.analyze_stack.push((l.var(), c0, 0));
        while let Some(&mut (p_var, c, ref mut pos)) = self.analyze_stack.last_mut() {
            let cl = self.clauses[c as usize];
            if *pos >= cl.len {
                self.analyze_stack.pop();
                continue;
            }
            let q = self.arena[(cl.start + *pos) as usize];
            *pos += 1;
            let v = q.var() as usize;
            if q.var() == p_var || self.level[v] == 0 || self.seen[v] == 1 {
                continue;
            }
            if self.seen[v] == 2
                || self.reason[v] == NO_REASON
                || (abstract_levels >> (self.level[v] & 31)) & 1 == 0
            {
                for &(anc, _, _) in &self.analyze_stack[1..] {
                    self.seen[anc as usize] = 2;
                }
                return false;
            }
            self.seen[v] = 1;
            to_clear.push(q);
            let rc = self.reason[v];
            self.analyze_stack.push((q.var(), rc, 0));
        }
        true
    }

    fn cancel_until(&mut self, level: u32) {
        if self.decision_level() <= level {
            return;
        }
        let lim = self.trail_lim[level as usize];
        for i in (lim..self.trail.len()).rev() {
            let l = self.trail[i];
            let v = l.var() as usize;
            self.phase[v] = !l.is_neg();
            self.values[v] = [Value::Unset; 2];
            self.reason[v] = NO_REASON;
            if !self.heap.contains(l.var()) {
                self.heap.insert(l.var(), &self.activity);
            }
        }
        self.trail.truncate(lim);
        self.trail_lim.truncate(level as usize);
        self.qhead = lim;
    }

    /// The decision levels a restart can keep (van der Tak, Ramos and Heule, "Reusing the
    /// Assignment Trail in CDCL Solvers", 2011): a prefix whose decisions have no lower
    /// priority than variables a restart would free. Root assignments remain fixed;
    /// implications in a discarded suffix become candidates too. Keeping an eligible
    /// prefix avoids rebuilding its propagated literals, which on a large circuit is most
    /// of a restart's cost.
    fn reusable_levels(&mut self) -> u32 {
        // The next decision: the most active unassigned variable (assigned ones leave the
        // heap, and come back when unassigned).
        let next = loop {
            match self.heap.top() {
                // Propagation has completed and every variable is assigned: keep the
                // completed model instead of undoing and rebuilding it at a restart.
                None => return self.decision_level(),
                Some(v) if self.values[v as usize][0] == Value::Unset => break v,
                Some(_) => {
                    self.heap.pop(&self.activity);
                }
            }
        };
        let mut competing = self.activity[next as usize];
        let mut keep = self.decision_level();
        let mut end = self.trail.len();
        // A fresh restart can also choose variables that are currently implied. Build
        // the maximum priority of the suffix that would become unassigned, excluding
        // the root assignments and the implications of already retained decisions.
        for level in (0..self.trail_lim.len()).rev() {
            let start = self.trail_lim[level];
            for literal in &self.trail[start..end] {
                competing = competing.max(self.activity[literal.var() as usize]);
            }
            let decision = self.trail[start].var();
            if self.activity[decision as usize] < competing {
                keep = level as u32;
            }
            end = start;
        }
        keep
    }

    fn pick(&mut self) -> Option<Lit> {
        while let Some(v) = self.heap.pop(&self.activity) {
            if self.values[v as usize][0] == Value::Unset {
                return Some(Lit::new(v, self.phase[v as usize]));
            }
        }
        None
    }

    /// Halves the learned clauses, keeping the glue clauses (LBD ≤ 2) and reasons.
    fn reduce(&mut self) {
        let mut idx: Vec<u32> = self
            .learnt_ids
            .iter()
            .copied()
            .filter(|&i| {
                let c = &self.clauses[i as usize];
                !c.deleted() && self.scores[i as usize - self.score_base].lbd > 2 && c.len > 2
            })
            .collect();
        idx.sort_by(|&a, &b| {
            let (ca, cb) = (
                &self.scores[a as usize - self.score_base],
                &self.scores[b as usize - self.score_base],
            );
            cb.lbd.cmp(&ca.lbd).then(
                ca.activity
                    .partial_cmp(&cb.activity)
                    .unwrap_or(core::cmp::Ordering::Equal),
            )
        });
        let locked = |s: &Solver, c: u32| {
            let l = s.arena[s.clauses[c as usize].start as usize];
            s.value(l) == Value::True && s.reason[l.var() as usize] == c
        };
        for &c in idx.iter().take(idx.len() / 2) {
            if locked(self, c) {
                continue;
            }
            self.learnts -= 1;
            self.wasted += self.clauses[c as usize].len as usize;
            if self.proof.is_some() {
                let lits = self.lits(c).to_vec();
                if let Some(p) = &mut self.proof {
                    p.push(Step::Delete(lits));
                }
            }
            self.clauses[c as usize].len = 0;
        }
        self.learnt_ids
            .retain(|&i| !self.clauses[i as usize].deleted());
        if self.wasted * 4 > self.arena.len() {
            self.collect();
        }
    }

    /// Drops the deleted clauses: the arena is compacted, the clauses renumbered, and every
    /// watch and reason follows.
    fn collect(&mut self) {
        debug_assert_eq!(self.score_base + self.scores.len(), self.clauses.len());
        let mut map = vec![u32::MAX; self.clauses.len()];
        let mut arena = Vec::with_capacity(self.arena.len() - self.wasted);
        let mut kept = 0usize;
        for (i, m) in map.iter_mut().enumerate() {
            let c = self.clauses[i];
            if c.deleted() {
                debug_assert!(i >= self.score_base);
                continue;
            }
            *m = kept as u32;
            let start = arena.len() as u32;
            arena.extend_from_slice(&self.arena[c.start as usize..(c.start + c.len) as usize]);
            self.clauses[kept] = Clause { start, ..c };
            if i >= self.score_base {
                self.scores[kept - self.score_base] = self.scores[i - self.score_base];
            }
            kept += 1;
        }
        self.clauses.truncate(kept);
        self.scores.truncate(kept - self.score_base);
        self.arena = arena;
        self.wasted = 0;
        self.learnt_ids.retain_mut(|i| {
            *i = map[*i as usize];
            *i != u32::MAX
        });
        for ws in self.watches.iter_mut().chain(self.bins.iter_mut()) {
            ws.retain_mut(|w| {
                w.clause = map[w.clause as usize];
                w.clause != u32::MAX
            });
        }
        for r in &mut self.reason {
            if *r != NO_REASON {
                *r = map[*r as usize];
            }
        }
    }

    /// Solves within `max_conflicts` conflicts (see [`solve_within`](Self::solve_within)).
    pub fn solve(&mut self, max_conflicts: u64) -> Answer {
        self.solve_within(Limits::conflicts(max_conflicts))
    }

    /// Solves within `limits`, counted from this call. On [`Answer::Unknown`] the search stays
    /// where it stopped: the next call goes on from there. A zero allowance pauses an
    /// undecided search without work; a contradiction already established is still returned.
    pub fn solve_within(&mut self, limits: Limits) -> Answer {
        self.solve_with_theory(limits, |_, _, _, _| {
            Ok::<_, core::convert::Infallible>(None)
        })
        .unwrap()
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
        mut theory: impl FnMut(&[Lit], usize, u64, u64, &mut Option<Lit>) -> Result<Option<Vec<Lit>>, E>,
    ) -> Result<Answer, E> {
        if self.unsat {
            return Ok(Answer::Unsat);
        }
        if limits.conflicts == 0 || limits.propagations == 0 {
            return Ok(Answer::Unknown);
        }
        let (c0, p0) = (self.conflicts, self.propagations);
        let propagation_stop = p0.saturating_add(limits.propagations);
        let mut retained = 0;
        loop {
            // Backjumping resets qhead to the exact surviving prefix,
            // before the new asserting literal is propagated.
            retained = retained.min(self.qhead);
            let learned = if let Some(c) = self.propagate_until(propagation_stop) {
                self.learn(c)
            } else {
                if self.propagations - p0 >= limits.propagations {
                    return Ok(Answer::Unknown);
                }
                let mut hint = None;
                let lemma = theory(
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
                    self.learn_theory(&clause)
                } else {
                    if self.here >= luby(self.restarts) * 100 {
                        self.restarts += 1;
                        self.here = 0;
                        let keep = self.reusable_levels();
                        self.cancel_until(keep);
                        continue;
                    }
                    let preferred = hint.filter(|&l| self.value(l) == Value::Unset);
                    let Some(d) = preferred.or_else(|| self.pick()) else {
                        let model = self.values.iter().map(|v| v[0] == Value::True).collect();
                        self.cancel_until(0);
                        return Ok(Answer::Sat(model));
                    };
                    self.decisions += 1;
                    self.trail_lim.push(self.trail.len());
                    self.assign(d, NO_REASON);
                    continue;
                }
            };
            if !learned {
                return Ok(Answer::Unsat);
            }
            if self.conflicts - c0 >= limits.conflicts
                || self.propagations - p0 >= limits.propagations
            {
                return Ok(Answer::Unknown);
            }
        }
    }

    /// Enqueue a theory implication at the highest level of its
    /// antecedents. Watch one of those literals so backtracking below
    /// that level leaves both watches unassigned.
    fn imply_theory(&mut self, clause: &mut [Lit]) {
        debug_assert!(self.proof.is_none());
        debug_assert!(clause[1..].iter().all(|&l| self.value(l) == Value::False));
        let (level, at) = clause[1..]
            .iter()
            .enumerate()
            .map(|(i, l)| (self.level[l.var() as usize], i + 1))
            .max()
            .unwrap_or((0, 0));
        self.cancel_until(level);
        let reason = if level == 0 {
            NO_REASON
        } else {
            clause.swap(1, at);
            self.attach(clause, true, clause.len() as u32)
        };
        self.assign(clause[0], reason);
    }

    fn learn_theory(&mut self, clause: &[Lit]) -> bool {
        debug_assert!(self.proof.is_none());
        debug_assert!(clause.iter().all(|&l| self.value(l) == Value::False));
        let level = clause
            .iter()
            .map(|l| self.level[l.var() as usize])
            .max()
            .unwrap_or(0);
        self.cancel_until(level);
        self.conflicts += 1;
        self.here += 1;
        if level == 0 {
            self.unsat = true;
            return false;
        }
        // Analyze a temporary conflict just like a watched one. Only the
        // asserting clause needs to be attached after backjumping.
        let start = self.arena.len();
        let id = self.clauses.len() as u32;
        self.arena.extend_from_slice(clause);
        self.clauses.push(Clause {
            start: start as u32,
            len: clause.len() as u32,
        });
        self.scores.push(ClauseScore::default());
        let (learnt, bt, lbd) = self.analyze(id);
        self.clauses.pop();
        self.scores.pop();
        self.arena.truncate(start);
        self.record(learnt, bt, lbd);
        true
    }

    /// Learns from the conflict `confl`: the first-UIP clause, logged, kept and asserted after
    /// backjumping. `false` when the conflict is at the top level: the formula is
    /// unsatisfiable, which is recorded.
    fn learn(&mut self, confl: u32) -> bool {
        self.conflicts += 1;
        self.here += 1;
        if self.decision_level() == 0 {
            self.unsat = true;
            if let Some(p) = &mut self.proof {
                p.push(Step::Add(Vec::new()));
            }
            return false;
        }
        let (learnt, bt, lbd) = self.analyze(confl);
        self.record(learnt, bt, lbd);
        true
    }

    fn record(&mut self, learnt: Vec<Lit>, bt: u32, lbd: u32) {
        self.lemmas += 1;
        self.cancel_until(bt);
        if let Some(p) = &mut self.proof {
            p.push(Step::Add(learnt.clone()));
        }
        if learnt.len() == 1 {
            self.assign(learnt[0], NO_REASON);
        } else {
            let c = self.attach(&learnt, true, lbd);
            self.bump_clause(c);
            self.assign(learnt[0], c);
        }
        self.analyze_learnt = learnt;
        self.var_inc /= 0.95;
        self.cla_inc /= 0.999;
        if self.conflicts >= self.next_reduce {
            // Let the interval grow sublinearly. Linear growth leaves long
            // searches propagating through increasingly many stale clauses.
            let interval = 1500 + 100 * (self.conflicts / 2000).isqrt();
            self.next_reduce = self.conflicts.saturating_add(interval);
            self.reduce();
        }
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
        if self.unsat {
            return Answer::Unsat;
        }
        if limits.conflicts == 0 || limits.propagations == 0 {
            return Answer::Unknown;
        }
        for &l in assumptions {
            while l.var() >= self.num_vars() {
                self.new_var();
            }
        }
        self.cancel_until(0);
        let (c0, p0) = (self.conflicts, self.propagations);
        let propagation_stop = p0.saturating_add(limits.propagations);
        let answer = loop {
            if let Some(confl) = self.propagate_until(propagation_stop) {
                if !self.learn(confl) {
                    break Answer::Unsat;
                }
                if self.conflicts - c0 >= limits.conflicts
                    || self.propagations - p0 >= limits.propagations
                {
                    break Answer::Unknown;
                }
                continue;
            }
            if self.propagations - p0 >= limits.propagations {
                break Answer::Unknown;
            }
            if self.here >= luby(self.restarts) * 100 {
                self.restarts += 1;
                self.here = 0;
                // Keep decided assumptions and their propagations across restarts.
                let keep = (assumptions.len() as u32).min(self.decision_level());
                self.cancel_until(keep);
                continue;
            }
            let level = self.decision_level() as usize;
            let d = if let Some(&a) = assumptions.get(level) {
                match self.value(a) {
                    // Already true: an empty level keeps levels and assumptions aligned.
                    Value::True => {
                        self.trail_lim.push(self.trail.len());
                        continue;
                    }
                    // Falsified by the assumptions before it (and the clauses).
                    Value::False => {
                        self.analyze_final(a);
                        break Answer::Unsat;
                    }
                    Value::Unset => a,
                }
            } else {
                match self.pick() {
                    Some(d) => d,
                    None => {
                        break Answer::Sat(
                            self.values.iter().map(|v| v[0] == Value::True).collect(),
                        );
                    }
                }
            };
            self.decisions += 1;
            self.trail_lim.push(self.trail.len());
            self.assign(d, NO_REASON);
        };
        self.cancel_until(0);
        answer
    }

    /// `a`, an assumption found false at its turn, and the assumptions decided before it
    /// that its falsity follows from: walked back along the reasons from `a`'s variable to
    /// the decisions, which under assumptions are assumptions.
    fn analyze_final(&mut self, a: Lit) {
        self.failed.push(a);
        let Some(&start) = self.trail_lim.first() else {
            // False at the top level: by the clauses alone, whatever else is assumed.
            return;
        };
        self.seen[a.var() as usize] = 1;
        for i in (start..self.trail.len()).rev() {
            let l = self.trail[i];
            let v = l.var() as usize;
            if self.seen[v] == 0 {
                continue;
            }
            self.seen[v] = 0;
            let c = self.reason[v];
            if c == NO_REASON {
                if l != a {
                    self.failed.push(l);
                }
            } else {
                for k in 0..self.lits(c).len() {
                    let q = self.lits(c)[k].var() as usize;
                    // (Not the implied literal itself: it is done, and a mark left on
                    // it would outlive this walk.)
                    if q != v && self.level[q] > 0 {
                        self.seen[q] = 1;
                    }
                }
            }
        }
        self.seen[a.var() as usize] = 0;
    }

    /// Whether the clauses are known to be contradictory.
    pub(super) fn is_unsat(&self) -> bool {
        self.unsat
    }

    /// Adds `clauses` proved by another solver over a subset of these clauses (in the same
    /// variables): `justification`'s additions, that proof's steps, are logged first. Each of
    /// them followed by unit propagation from the other solver's clauses and the additions
    /// before it, so it does from this solver's, a superset (its deletions are dropped: a
    /// clause kept longer only helps propagation). `false` when the formula is now known
    /// unsatisfiable.
    pub(super) fn import(&mut self, justification: Vec<Step>, clauses: &[Vec<Lit>]) -> bool {
        if let Some(p) = &mut self.proof {
            p.extend(
                justification
                    .into_iter()
                    .filter(|s| matches!(s, Step::Add(_))),
            );
        }
        for c in clauses {
            for &l in c {
                while l.var() >= self.num_vars() {
                    self.new_var();
                }
            }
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

const NO_REASON: u32 = u32::MAX;
const NOT_IN_HEAP: u32 = u32::MAX;

/// A binary max-heap of variables by activity.
#[derive(Clone, Default)]
struct Heap {
    heap: Vec<Var>,
    index: Vec<u32>,
}

impl Heap {
    fn contains(&self, v: Var) -> bool {
        self.index
            .get(v as usize)
            .is_some_and(|&i| i != NOT_IN_HEAP)
    }

    fn insert(&mut self, v: Var, act: &[f64]) {
        if self.index.len() <= v as usize {
            self.index.resize(v as usize + 1, NOT_IN_HEAP);
        }
        if self.contains(v) {
            return;
        }
        self.index[v as usize] = self.heap.len() as u32;
        self.heap.push(v);
        self.up(self.heap.len() - 1, act);
    }

    fn decrease(&mut self, v: Var, act: &[f64]) {
        if let Some(&i) = self.index.get(v as usize)
            && i != NOT_IN_HEAP
        {
            self.up(i as usize, act);
        }
    }

    fn update(&mut self, v: Var, act: &[f64]) {
        if let Some(&i) = self.index.get(v as usize)
            && i != NOT_IN_HEAP
        {
            let i = i as usize;
            if i > 0 && act[self.heap[(i - 1) / 2] as usize] < act[v as usize] {
                self.up(i, act);
            } else {
                self.down(i, act);
            }
        }
    }

    fn top(&self) -> Option<Var> {
        self.heap.first().copied()
    }

    fn pop(&mut self, act: &[f64]) -> Option<Var> {
        let top = *self.heap.first()?;
        let last = self.heap.pop()?;
        self.index[top as usize] = NOT_IN_HEAP;
        if !self.heap.is_empty() {
            self.heap[0] = last;
            self.index[last as usize] = 0;
            self.down(0, act);
        }
        Some(top)
    }

    fn up(&mut self, mut i: usize, act: &[f64]) {
        let v = self.heap[i];
        while i > 0 {
            let parent = (i - 1) / 2;
            if act[self.heap[parent] as usize] >= act[v as usize] {
                break;
            }
            self.heap[i] = self.heap[parent];
            self.index[self.heap[i] as usize] = i as u32;
            i = parent;
        }
        self.heap[i] = v;
        self.index[v as usize] = i as u32;
    }

    fn down(&mut self, mut i: usize, act: &[f64]) {
        let v = self.heap[i];
        loop {
            let l = 2 * i + 1;
            if l >= self.heap.len() {
                break;
            }
            let r = l + 1;
            let c =
                if r < self.heap.len() && act[self.heap[r] as usize] > act[self.heap[l] as usize] {
                    r
                } else {
                    l
                };
            if act[self.heap[c] as usize] <= act[v as usize] {
                break;
            }
            self.heap[i] = self.heap[c];
            self.index[self.heap[i] as usize] = i as u32;
            i = c;
        }
        self.heap[i] = v;
        self.index[v as usize] = i as u32;
    }
}

#[cfg(test)]
mod lemma_tests {
    use super::*;

    #[test]
    fn either_falsified_watch_preserves_the_other_across_backtracking() {
        let clause = [Lit::pos(0), Lit::neg(1), Lit::pos(2), Lit::neg(3)];
        for watches in [[clause[0], clause[1]], [clause[1], clause[0]]] {
            let mut s = Solver::new();
            assert!(s.add_clause_watching(&clause, watches));
            let mut assumptions = clause.map(|l| !l);
            for _ in 0..clause.len() {
                let Answer::Sat(model) = s.solve_assuming(&assumptions[..3], Limits::conflicts(10))
                else {
                    panic!("the remaining literal can satisfy the clause");
                };
                let forced = !assumptions[3];
                assert_ne!(model[forced.var() as usize], forced.is_neg());
                assert_eq!(
                    s.solve_assuming(&assumptions, Limits::conflicts(10)),
                    Answer::Unsat
                );
                assumptions.rotate_left(1);
            }
        }
    }

    #[test]
    fn deletion_keeps_proof_literals_until_collection() {
        let mut s = Solver::new();
        for _ in 0..6 {
            s.new_var();
        }
        let [a, b, c, d, e, f] = [0, 1, 2, 3, 4, 5].map(Lit::pos);
        s.proof = Some(Vec::new());
        s.add_clause(&[a, b, c]);
        assert_eq!(s.score_base, 1);
        assert!(s.scores.is_empty());
        s.attach(&[!a, !b, !c], true, 3);
        s.attach(&[!d, !e, !f], true, 4);
        s.add_clause(&[d, e, f]);
        s.reduce();
        assert_eq!(s.num_learnts(), 1);
        assert_eq!(s.num_clauses(), 3);
        assert!(matches!(s.proof.as_deref(),Some([Step::Delete(lits)]) if lits==&[!d,!e,!f]));
        s.collect();
        assert_eq!(s.clauses.len(), 3);
        assert_eq!(s.arena.len(), 9);
        // The last premise moved past a deleted learned clause. It
        // still has a zero score and the surviving lemma retains its LBD.
        assert_eq!(s.scores.len(), 2);
        assert_eq!(s.scores[0].lbd, 3);
        assert_eq!(s.scores[1].lbd, 0);
        for unit in [d, e, f] {
            assert!(s.add_clause(&[unit]));
        }
        assert!(matches!(s.solve(100), Answer::Sat(_)));
    }

    #[test]
    fn a_lemma_is_added_only_when_propagation_confirms_it() {
        let mut s = Solver::new();
        s.log_proof();
        let (a, b, c) = (s.new_var(), s.new_var(), s.new_var());
        // a = b and b = c.
        for (x, y) in [(a, b), (b, c)] {
            assert!(s.add_clause(&[Lit::neg(x), Lit::pos(y)]));
            assert!(s.add_clause(&[Lit::pos(x), Lit::neg(y)]));
        }
        // a = c follows by unit propagation: kept, and logged as a proof step.
        assert!(s.add_rup_clause(&[Lit::neg(a), Lit::pos(c)]));
        assert_eq!(s.rejected_lemmas, 0);
        let logged = s.proof_steps().unwrap().len();
        // a != c does not follow (and is false): dropped, not logged, the formula intact.
        assert!(s.add_rup_clause(&[Lit::neg(a), Lit::neg(c)]));
        assert_eq!(s.rejected_lemmas, 1);
        assert_eq!(s.proof_steps().unwrap().len(), logged);
        assert!(s.add_clause(&[Lit::pos(a)]));
        assert!(matches!(s.solve(1000), Answer::Sat(_)));
    }

    #[test]
    fn a_tautology_or_a_satisfied_lemma_follows() {
        let mut s = Solver::new();
        let (a, b) = (s.new_var(), s.new_var());
        assert!(s.add_clause(&[Lit::pos(a)]));
        assert!(s.add_rup_clause(&[Lit::pos(b), Lit::neg(b)]));
        assert!(s.add_rup_clause(&[Lit::pos(a), Lit::pos(b)]));
        assert_eq!(s.rejected_lemmas, 0);
    }
}

#[cfg(test)]
mod restart_tests {
    use super::*;

    fn priority(s: &mut Solver, v: Var, value: f64) {
        s.activity[v as usize] = value;
        s.heap.decrease(v, &s.activity);
    }

    fn decide(s: &mut Solver, v: Var) {
        s.trail_lim.push(s.trail.len());
        s.assign(Lit::pos(v), NO_REASON);
        assert!(s.propagate_until(u64::MAX).is_none());
    }

    #[test]
    fn a_higher_priority_implication_prevents_retaining_its_decision() {
        let mut s = Solver::new();
        let root = s.new_var();
        let decision = s.new_var();
        let implied = s.new_var();
        let unset = s.new_var();
        assert!(s.add_clause(&[Lit::pos(root)]));
        assert!(s.add_clause(&[Lit::neg(decision), Lit::pos(implied)]));
        for (v, p) in [
            (root, 1000.0),
            (decision, 10.0),
            (implied, 20.0),
            (unset, 1.0),
        ] {
            priority(&mut s, v, p);
        }
        decide(&mut s, decision);
        assert_eq!(s.values[implied as usize][0], Value::True);
        let keep = s.reusable_levels();
        assert_eq!(keep, 0);
        s.cancel_until(keep);
        assert_eq!(s.pick().unwrap().var(), implied);
        assert_eq!(s.values[root as usize][0], Value::True);
    }

    #[test]
    fn the_restart_keeps_earlier_levels_but_reconsiders_later_implications() {
        let mut s = Solver::new();
        let first = s.new_var();
        let second = s.new_var();
        let implied = s.new_var();
        let unset = s.new_var();
        assert!(s.add_clause(&[Lit::neg(second), Lit::pos(implied)]));
        for (v, p) in [(first, 30.0), (second, 20.0), (implied, 25.0), (unset, 1.0)] {
            priority(&mut s, v, p);
        }
        decide(&mut s, first);
        decide(&mut s, second);
        let keep = s.reusable_levels();
        assert_eq!(keep, 1);
        s.cancel_until(keep);
        assert_eq!(s.values[first as usize][0], Value::True);
        assert_eq!(s.values[second as usize][0], Value::Unset);
        assert_eq!(s.pick().unwrap().var(), implied);
    }

    #[test]
    fn root_priorities_do_not_force_a_restart_of_reusable_levels() {
        let mut s = Solver::new();
        let root = s.new_var();
        let decision = s.new_var();
        let implied = s.new_var();
        let unset = s.new_var();
        assert!(s.add_clause(&[Lit::pos(root)]));
        assert!(s.add_clause(&[Lit::neg(decision), Lit::pos(implied)]));
        for (v, p) in [
            (root, 1000.0),
            (decision, 20.0),
            (implied, 10.0),
            (unset, 1.0),
        ] {
            priority(&mut s, v, p);
        }
        decide(&mut s, decision);
        assert_eq!(s.reusable_levels(), 1);
    }

    #[test]
    fn a_completed_model_is_returned_without_rebuilding_its_trail() {
        let mut s = Solver::new();
        let decision = s.new_var();
        let implied = s.new_var();
        assert!(s.add_clause(&[Lit::neg(decision), Lit::pos(implied)]));
        decide(&mut s, decision);
        s.here = 100;
        assert_eq!(s.reusable_levels(), 1);
        let before = s.decisions;
        assert_eq!(s.solve(1), Answer::Sat(vec![true, true]));
        assert_eq!(s.decisions, before);
    }
}

#[cfg(test)]
mod theory_tests {
    use super::*;
    use crate::testutil::Rng;

    #[test]
    fn conflicts_on_partial_trails_agree_with_truth_tables() {
        let mut rng = Rng(7076831);
        let mut backtracks = 0;
        let mut implications = 0;
        let mut totals = [0; 2];
        for _ in 0..800 {
            let n = 5 + rng.below(5) as usize;
            let mut s = Solver::new();
            for _ in 0..n {
                s.new_var();
            }
            let mut clauses = Vec::new();
            for _ in 0..10 + rng.below(38) {
                let mut clause = Vec::new();
                let mut used = 0;
                let width = 2 + rng.below(3) as usize;
                while clause.len() < width {
                    let i = rng.below(n as u64) as u32;
                    if used & (1 << i) == 0 {
                        used |= 1 << i;
                        clause.push(Lit::new(i, rng.chance(1, 2)));
                    }
                }
                clauses.push(clause);
            }
            let split = clauses.len() / 2;
            for c in &clauses[..split] {
                s.add_clause(c);
            }
            let mut previous = Vec::new();
            let answer = s
                .solve_with_theory(Limits::conflicts(10000), |trail, keep, _, _| {
                    assert_eq!(&previous[..keep], &trail[..keep]);
                    backtracks += usize::from(keep < previous.len());
                    previous.clear();
                    previous.extend_from_slice(trail);
                    let lemma = clauses[split..].iter().find_map(|c| {
                        if c.iter().any(|l| trail.contains(l)) {
                            return None;
                        }
                        let mut unset =
                            c.iter().enumerate().filter(|(_, l)| !trail.contains(&!**l));
                        let mut reason = c.clone();
                        if let Some((i, _)) = unset.next() {
                            if unset.next().is_some() {
                                return None;
                            }
                            implications += 1;
                            reason.swap(i, 0);
                        }
                        Some(reason)
                    });
                    Ok::<_, ()>(lemma)
                })
                .unwrap();
            let valid = |bits: usize| {
                clauses
                    .iter()
                    .all(|c| c.iter().any(|l| (bits >> l.var() & 1 != 0) != l.is_neg()))
            };
            let feasible = (0..1 << n).any(valid);
            match answer {
                Answer::Sat(m) => {
                    let bits = m
                        .iter()
                        .enumerate()
                        .fold(0, |v, (i, &b)| v | (usize::from(b) << i));
                    assert!(feasible && valid(bits));
                }
                Answer::Unsat => assert!(!feasible),
                Answer::Unknown => panic!("small problem should be decided"),
            }
            totals[feasible as usize] += 1;
        }
        assert!(backtracks > 200 && implications > 500 && totals.into_iter().all(|k| k > 100));
    }
}
