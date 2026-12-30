//! A search that starts in bitwright's own solver and goes on in another one.
//!
//! Most questions fall within a few conflicts, where making another solver costs more than
//! the search. The long ones are where a solver with more inprocessing wins, so it gets the
//! clauses already built, never the question again.

use std::sync::{Mutex, PoisonError};

use super::sat::{Answer, Backend, Limits, Lit, Solver, Var};

/// The search that takes over, and the conflicts bitwright's own gets first.
#[derive(Clone, Debug)]
pub(crate) struct Handover {
    pub(crate) to: crate::solve::Backend,
    pub(crate) after: u64,
}

impl Handover {
    /// The first search's share. A circuit where propagation is dear hands over before its
    /// conflicts are spent.
    pub(crate) fn share(&self) -> Limits {
        Limits {
            conflicts: self.after,
            propagations: self.after.saturating_mul(1_000),
        }
    }
}

/// One formula, searched by `own` and then, if there is a [`Handover`], by `other`.
/// Variables have the same numbers in both.
#[derive(Debug)]
pub(crate) struct Relay {
    pub(crate) own: Solver,
    /// Another solver need not be safe to share between threads. A question that holds one
    /// is, so it is read through a lock no two threads ever contend for.
    other: Option<Mutex<Box<dyn Backend>>>,
    handover: Option<Handover>,
    /// What `own` had done before this relay's searches.
    start: Limits,
}

impl Relay {
    pub(crate) fn new(own: Solver, handover: Option<Handover>) -> Self {
        let start = Limits {
            conflicts: own.conflicts,
            propagations: own.propagations,
        };
        Relay {
            own,
            other: None,
            handover,
            start,
        }
    }

    /// Whether the other solver has the formula.
    pub(crate) fn handed_over(&self) -> bool {
        self.other.is_some()
    }

    /// The search that new variables and clauses go to.
    pub(crate) fn current(&mut self) -> &mut dyn Backend {
        match &mut self.other {
            Some(other) => &mut **other.get_mut().unwrap_or_else(PoisonError::into_inner),
            None => &mut self.own,
        }
    }

    /// What the other solver says of itself, once it has the formula.
    fn ask_other<T>(&self, ask: impl FnOnce(&dyn Backend) -> T) -> Option<T> {
        let other = self.other.as_ref()?;
        Some(ask(&**other.lock().unwrap_or_else(PoisonError::into_inner)))
    }

    /// What is left of the first search's share.
    fn left(&self, share: Limits) -> Limits {
        let spent = |now: u64, start: u64| now.saturating_sub(start);
        Limits {
            conflicts: (share.conflicts)
                .saturating_sub(spent(self.own.conflicts, self.start.conflicts)),
            propagations: (share.propagations)
                .saturating_sub(spent(self.own.propagations, self.start.propagations)),
        }
    }

    /// Goes on searching, within `limits` more work of both solvers together.
    pub(crate) fn solve_within(&mut self, limits: Limits) -> Answer {
        let mut rest = limits;
        if self.other.is_none() {
            let Some(handover) = &self.handover else {
                return self.own.solve_within(limits);
            };
            let left = self.left(handover.share());
            let first = Limits {
                conflicts: left.conflicts.min(limits.conflicts),
                propagations: left.propagations.min(limits.propagations),
            };
            if first.conflicts != 0 && first.propagations != 0 {
                let before = (self.own.conflicts, self.own.propagations);
                let answer = self.own.solve_within(first);
                if !matches!(answer, Answer::Unknown) {
                    return answer;
                }
                rest.conflicts = (rest.conflicts).saturating_sub(self.own.conflicts - before.0);
                rest.propagations =
                    (rest.propagations).saturating_sub(self.own.propagations - before.1);
            }
            let left = self.left(handover.share());
            if left.conflicts != 0 && left.propagations != 0 {
                // The caller's limits ended the search, not the share.
                return Answer::Unknown;
            }
            let mut other = handover.to.make();
            other.new_vars(self.own.num_vars());
            self.own.export(&mut |c| other.add_clause(c));
            self.other = Some(Mutex::new(other));
        }
        if rest.conflicts == 0 || rest.propagations == 0 {
            return Answer::Unknown;
        }
        self.current().solve_assuming(&[], rest)
    }
}

impl Backend for Relay {
    fn new_var(&mut self) -> Var {
        self.current().new_var()
    }

    fn new_vars(&mut self, n: u32) -> core::ops::Range<Var> {
        self.current().new_vars(n)
    }

    fn add_clause(&mut self, lits: &[Lit]) {
        self.current().add_clause(lits);
    }

    fn add_clause_watching(&mut self, lits: &[Lit], watches: [Lit; 2]) {
        self.current().add_clause_watching(lits, watches);
    }

    fn suggest(&mut self, l: Lit) {
        self.current().suggest(l);
    }

    fn solve_assuming(&mut self, assumptions: &[Lit], limits: Limits) -> Answer {
        if assumptions.is_empty() {
            self.solve_within(limits)
        } else {
            self.current().solve_assuming(assumptions, limits)
        }
    }

    fn failed_assumptions(&self) -> Vec<Lit> {
        self.ask_other(|o| o.failed_assumptions())
            .unwrap_or_else(|| self.own.failed_assumptions())
    }

    fn conflicts(&self) -> u64 {
        (self.own.conflicts).saturating_add(self.ask_other(|o| o.conflicts()).unwrap_or(0))
    }

    fn propagations(&self) -> u64 {
        (self.own.propagations).saturating_add(self.ask_other(|o| o.propagations()).unwrap_or(0))
    }

    fn exact_conflicts(&self) -> bool {
        self.ask_other(|o| o.exact_conflicts()).unwrap_or(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    fn relay(own: Solver, after: u64) -> (Relay, Arc<AtomicUsize>) {
        let made = Arc::new(AtomicUsize::new(0));
        let count = Arc::clone(&made);
        let to = crate::solve::Backend::new(move || {
            count.fetch_add(1, Ordering::Relaxed);
            Box::new(Solver::new())
        });
        (Relay::new(own, Some(Handover { to, after })), made)
    }

    /// `holes + 1` pigeons, no two in one hole.
    fn pigeons(holes: u32) -> Solver {
        let mut s = Solver::new();
        let at = |p: u32, h: u32| p * holes + h;
        for p in 0..=holes {
            s.add_clause(&(0..holes).map(|h| Lit::pos(at(p, h))).collect::<Vec<_>>());
            for q in 0..p {
                for h in 0..holes {
                    s.add_clause(&[Lit::neg(at(p, h)), Lit::neg(at(q, h))]);
                }
            }
        }
        s
    }

    /// A public question holds a relay, whatever the solver it is given can do.
    #[test]
    fn a_question_can_be_shared_between_threads() {
        fn shared<T: Send + Sync>() {}
        shared::<crate::prove::Question>();
    }

    #[test]
    fn a_long_search_moves_once_and_a_short_one_never_does() {
        let (mut r, made) = relay(pigeons(3), 1_000);
        assert_eq!(r.solve_within(Limits::conflicts(u64::MAX)), Answer::Unsat);
        assert!(!r.handed_over());
        assert_eq!(made.load(Ordering::Relaxed), 0);

        let (mut r, made) = relay(pigeons(6), 20);
        // Stopped by the caller first: the share is not spent yet.
        assert_eq!(r.solve_within(Limits::conflicts(5)), Answer::Unknown);
        assert!(!r.handed_over());
        assert_eq!(r.solve_within(Limits::conflicts(20)), Answer::Unknown);
        assert!(r.handed_over());
        assert_eq!(r.conflicts(), 25);
        assert_eq!(r.solve_within(Limits::conflicts(u64::MAX)), Answer::Unsat);
        assert_eq!(made.load(Ordering::Relaxed), 1);
    }

    /// Clauses given before and after the move, learned units included, all reach the search
    /// that answers.
    #[test]
    fn the_moved_formula_agrees_with_truth_tables() {
        let mut rng = crate::testutil::Rng(57);
        for case in 0..400 {
            let n = 4 + rng.below(6) as u32;
            let clause = |rng: &mut crate::testutil::Rng| -> Vec<Lit> {
                (0..1 + rng.below(3))
                    .map(|_| Lit::new(rng.below(n as u64) as u32, rng.chance(1, 2)))
                    .collect()
            };
            let mut all = Vec::new();
            let mut own = Solver::new();
            for _ in 0..n {
                own.new_var();
            }
            for _ in 0..n * 3 {
                let c = clause(&mut rng);
                own.add_clause(&c);
                all.push(c);
            }
            let (mut r, _) = relay(own, case % 3);
            for _ in 0..4 {
                let holds = |bits: u32| {
                    all.iter()
                        .all(|c| c.iter().any(|l| (bits >> l.var()) & 1 != l.is_neg() as u32))
                };
                match r.solve_within(Limits::conflicts(u64::MAX)) {
                    Answer::Sat(m) => {
                        let bits = (0..n).fold(0, |b, v| b | (u32::from(m[v as usize]) << v));
                        assert!(holds(bits), "case {case}");
                    }
                    Answer::Unsat => assert!(!(0..1 << n).any(holds), "case {case}"),
                    Answer::Unknown => panic!("unlimited search, case {case}"),
                }
                let c = clause(&mut rng);
                r.add_clause(&c);
                all.push(c);
            }
        }
    }
}
