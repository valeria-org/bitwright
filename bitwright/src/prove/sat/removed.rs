//! Variables taken out of the formula, with the clauses that give them their values back.
//!
//! Elimination replaces the clauses of a variable by their resolvents, and substitution
//! replaces a variable by an equal literal. What is left has a model exactly when the formula
//! had one, but it no longer mentions the variable. The clauses taken away are kept here:
//! together with what is left they are equivalent to the formula, so that
//!
//! - a model of the rest extends to the variables removed, the last one first
//!   ([`Removed::extend`]; Järvisalo, Heule and Biere, "Inprocessing Rules", 2012), and
//! - a variable that is mentioned again is brought back before the mention takes effect, by
//!   adding its clauses again ([`Solver::restore`]; Fazekas, Biere and Scholl, "Incremental
//!   Inprocessing in SAT Solving", 2019).
//!
//! The invariant: no clause of the arena or of the lists, no assumption and no literal of the
//! trail mentions a removed variable. Every entrance (added clauses and lemmas, assumptions,
//! bound literals) goes through [`Solver::readmit`], and a search whose theory reads the trail
//! removes nothing and starts by restoring everything.

use super::{Lit, Solver, Var};

const PRESENT: u32 = u32::MAX;

#[derive(Clone, Default)]
pub(super) struct Removed {
    /// By variable: its group, or [`PRESENT`].
    group: Vec<u32>,
    /// In the order of removal: the variable, and where its clauses are in `words`. A group
    /// whose variable came back is empty.
    groups: Vec<(Var, usize, usize)>,
    /// Clauses: the length, then the literals, that of the removed variable first.
    words: Vec<Lit>,
    count: usize,
}

impl Removed {
    pub(super) fn add_vars(&mut self, n: usize) {
        self.group.resize(self.group.len() + n, PRESENT);
    }

    pub(super) fn contains(&self, v: Var) -> bool {
        self.group[v as usize] != PRESENT
    }

    pub(super) fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// Starts the group of `v`, which is present: the clauses pushed next are its own.
    pub(super) fn begin(&mut self, v: Var) {
        debug_assert!(!self.contains(v));
        self.group[v as usize] = self.groups.len() as u32;
        let at = self.words.len();
        self.groups.push((v, at, at));
        self.count += 1;
    }

    /// A clause of the group begun last, in which `l` is the removed variable's literal.
    pub(super) fn push(&mut self, l: Lit, clause: impl Iterator<Item = Lit>) {
        let at = self.words.len();
        self.words.push(Lit(0));
        self.words.push(l);
        self.words.extend(clause.filter(|&x| x != l));
        self.words[at] = Lit((self.words.len() - at - 1) as u32);
        let last = self.groups.last_mut().expect("a group was begun");
        debug_assert_eq!(l.var(), last.0);
        last.2 = self.words.len();
    }

    /// Every clause kept, the literal of the removed variable first.
    pub(super) fn clauses(&self) -> impl Iterator<Item = &[Lit]> {
        (self.groups.iter()).flat_map(|&(_, start, end)| Clauses(&self.words[start..end]))
    }

    /// Gives the removed variables the values that satisfy their clauses, in a model of the
    /// formula that is left.
    pub(super) fn extend(&self, model: &mut [bool]) {
        for &(_, start, end) in self.groups.iter().rev() {
            // At most one polarity of the variable is ever needed: the resolvents hold.
            for c in Clauses(&self.words[start..end]) {
                if c.iter().all(|l| model[l.var() as usize] == l.is_neg()) {
                    model[c[0].var() as usize] = !c[0].is_neg();
                }
            }
        }
    }
}

struct Clauses<'a>(&'a [Lit]);

impl<'a> Iterator for Clauses<'a> {
    type Item = &'a [Lit];

    fn next(&mut self) -> Option<&'a [Lit]> {
        let (len, rest) = self.0.split_first()?;
        let (clause, rest) = rest.split_at(len.0 as usize);
        self.0 = rest;
        Some(clause)
    }
}

impl Solver {
    /// Brings back the removed variables among those of `lits`, which are mentioned again.
    pub(super) fn readmit(&mut self, lits: &[Lit]) {
        if !self.removed.is_empty() && lits.iter().any(|l| self.removed.contains(l.var())) {
            self.restore(lits.iter().map(|l| l.var()).collect());
        }
    }

    /// Brings back every removed variable.
    pub(super) fn restore_all(&mut self) {
        if !self.removed.is_empty() {
            self.restore((0..self.num_vars()).collect());
        }
    }

    /// Brings back the removed variables among `wanted`, and those in their clauses: each was
    /// present when its clauses were taken away, so they mention only variables removed later.
    /// (The proof never said that these clauses were deleted.)
    fn restore(&mut self, mut wanted: Vec<Var>) {
        self.cancel_until(0);
        let mut clauses = Vec::new();
        while let Some(v) = wanted.pop() {
            if !self.removed.contains(v) {
                continue;
            }
            let removed = &mut self.removed;
            let g = core::mem::replace(&mut removed.group[v as usize], PRESENT) as usize;
            let (_, start, end) = removed.groups[g];
            for c in Clauses(&removed.words[start..end]) {
                wanted.extend(c.iter().map(|l| l.var()));
                clauses.push(c.to_vec());
            }
            removed.groups[g].2 = start;
            removed.count -= 1;
            if removed.count == 0 {
                removed.groups.clear();
                removed.words.clear();
            }
            self.order.restore(v);
        }
        for mut c in clauses {
            if self.unsat {
                return;
            }
            self.add_buffered_clause(&mut c, false, None);
        }
    }
}
