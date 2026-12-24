//! Subsumption: a clause goes if another one is part of it, and loses a literal if another
//! one is part of it but for that literal's sign (self-subsuming resolution; Eén and Biere,
//! "Effective Preprocessing in SAT through Variable and Clause Elimination", 2005).

use super::arena::Cref;
use super::{Lit, Solver, TIER2, Value};

/// What a shorter clause does to a longer one.
pub(super) enum Covers {
    No,
    All,
    /// All but the sign of this literal of the longer one.
    But(Lit),
}

/// Marks of the literals of one clause.
#[derive(Clone, Default)]
pub(super) struct Marks(Vec<bool>);

impl Marks {
    pub(super) fn over(literals: usize) -> Marks {
        Marks(vec![false; literals])
    }
    pub(super) fn set(&mut self, lits: &[Lit], on: bool) {
        for l in lits {
            self.0[l.0 as usize] = on;
        }
    }
    pub(super) fn has(&self, l: Lit) -> bool {
        self.0[l.0 as usize]
    }
    /// How the clause `lits` covers the marked one.
    pub(super) fn covered_by(&self, lits: &[Lit]) -> Covers {
        let mut but = None;
        for &l in lits {
            if self.has(l) {
                continue;
            }
            if but.is_some() || !self.has(!l) {
                return Covers::No;
            }
            but = Some(!l);
        }
        but.map_or(Covers::All, Covers::But)
    }
}

impl Solver {
    /// Subsumes and shortens clauses by shorter ones: the irredundant ones and the learned
    /// ones likely to be kept, for about `limit` ticks. At level 0, propagated, with no
    /// fixed literal in a clause.
    pub(super) fn subsume(&mut self, limit: u64) {
        let stop = self.ticks + limit;
        // A clause can be covered only if two of its variables are in clauses added since.
        let mut plan: Vec<(u32, Cref)> = Vec::new();
        for (k, list) in [&self.irredundant, &self.learnt].into_iter().enumerate() {
            for &c in list {
                let len = self.arena.len(c);
                if len <= 1000 && (k == 0 || self.arena.glue(c) <= TIER2) {
                    plan.push((len as u32, c));
                }
            }
        }
        self.ticks += plan.len() as u64;
        plan.sort_unstable();
        let mut occurrences = vec![0u32; self.lists.len()];
        for &(_, c) in &plan {
            for l in self.arena.lits(c) {
                occurrences[l.0 as usize] += 1;
            }
        }
        // Each clause that others are compared with, once: under its rarest literal.
        let mut under: Vec<Vec<Cref>> = vec![Vec::new(); self.lists.len()];
        let mut marks = Marks::over(self.lists.len());
        let mut lits: Vec<Lit> = Vec::new();
        for &(_, c) in &plan {
            if self.ticks >= stop {
                break;
            }
            lits.clear();
            lits.extend_from_slice(self.arena.lits(c));
            let fresh = lits
                .iter()
                .filter(|l| self.upkeep.fresh[l.var() as usize])
                .count();
            if fresh >= 2 {
                marks.set(&lits, true);
                let formula = !self.arena.is_learnt(c);
                let found = self.covering(&lits, formula, &under, &marks);
                marks.set(&lits, false);
                match found {
                    (Covers::No, _) => {}
                    (Covers::All, by) => {
                        if let Some(d) = by
                            && formula
                            && self.arena.is_learnt(d)
                        {
                            // What stands for a clause of the formula is one.
                            self.arena.keep(d);
                            self.irredundant.push(d);
                        }
                        self.delete_clause(c);
                        continue;
                    }
                    (Covers::But(l), _) => {
                        lits.retain(|&x| x != l);
                        if !self.replace(c, &lits) {
                            continue;
                        }
                        self.arena.set_tried(c, false);
                    }
                }
            }
            let rarest = (lits.iter().copied())
                .min_by_key(|l| occurrences[l.0 as usize])
                .expect("a clause has literals");
            under[rarest.0 as usize].push(c);
        }
        if self.ticks < stop {
            self.upkeep.fresh.fill(false);
        }
        self.drop_garbage();
        let arena = &self.arena;
        self.learnt.retain(|&c| arena.is_learnt(c));
    }

    /// How the marked clause, `lits`, is covered, and by which clause of the arena. (A learned
    /// binary one that covers a clause of the formula becomes one.)
    fn covering(
        &mut self,
        lits: &[Lit],
        formula: bool,
        under: &[Vec<Cref>],
        marks: &Marks,
    ) -> (Covers, Option<Cref>) {
        let mut but = Covers::No;
        for &l in lits {
            debug_assert!(self.value(l) == Value::Unset);
            // Binary clauses l ∨ x.
            let bins = &self.lists[(!l).0 as usize].bins;
            self.ticks += 1 + (bins.len() as u64 >> 4);
            for k in 0..bins.len() {
                let b = self.lists[(!l).0 as usize].bins[k];
                if marks.has(b.lit()) {
                    if formula && b.learnt() {
                        self.keep_binary(l, b.lit());
                    }
                    return (Covers::All, None);
                }
                if marks.has(!b.lit()) {
                    but = Covers::But(!b.lit());
                }
            }
            for at in [l, !l] {
                for &d in &under[at.0 as usize] {
                    self.ticks += 1;
                    if self.arena.is_garbage(d) {
                        continue;
                    }
                    match marks.covered_by(self.arena.lits(d)) {
                        Covers::No => {}
                        Covers::All => return (Covers::All, Some(d)),
                        found => but = found,
                    }
                }
            }
        }
        (but, None)
    }

    /// Makes a learned binary clause one of the formula.
    fn keep_binary(&mut self, a: Lit, b: Lit) {
        for (x, y) in [(a, b), (b, a)] {
            let list = &mut self.lists[(!x).0 as usize].bins;
            let e = (list.iter_mut())
                .find(|e| e.lit() == y && e.learnt())
                .expect("a learned binary clause is in both lists");
            *e = super::Bin::new(y, false, e.first());
        }
        self.binaries[1] -= 2;
        self.binaries[0] += 2;
    }
}
