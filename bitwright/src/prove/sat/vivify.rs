//! Vivification (Piette, Hamadi and Saïs, "Vivifying Propositional Clausal Formulae", 2008;
//! Li et al., "Clause vivification by controlled exhaustive propagation", 2020): with the
//! negations of a clause's literals decided one after another, propagation may meet a
//! conflict, or make one of the literals true, before the last one is decided. Then the
//! literals it needed are a shorter clause, or the other clauses imply this one.

use super::arena::Cref;
use super::propagate::others;
use super::{Because, Conflict, Lit, Reason, Solver, Value};

impl Solver {
    /// Vivifies learned clauses with a glue in `tier`, or irredundant ones (`None`), those not
    /// tried yet first, for about `limit` ticks: whether it tried all of them. At level 0,
    /// propagated.
    pub(super) fn vivify(
        &mut self,
        tier: Option<core::ops::RangeInclusive<u32>>,
        limit: u64,
    ) -> bool {
        let stop = self.ticks + limit;
        let mut plan = match tier {
            Some(_) => self.learnt.clone(),
            None => self.irredundant.clone(),
        };
        self.ticks += plan.len() as u64 / 4;
        if let Some(tier) = tier {
            plan.retain(|&c| tier.contains(&self.arena.glue(c)));
        }
        if plan.iter().all(|&c| self.arena.tried(c)) {
            for &c in &plan {
                self.arena.set_tried(c, false);
            }
        }
        plan.retain(|&c| !self.arena.tried(c));
        // (A candidate costs some ticks at the least.)
        let most = (limit / 8) as usize;
        let mut all = plan.len() <= most;
        plan.truncate(most);
        // Clauses that share literals share decisions, if the literals that occur most are
        // decided first, and the clauses are tried in the order that this gives them.
        let mut count = vec![0u32; self.longs.count()];
        for &c in &plan {
            for l in self.arena.lits(c) {
                count[l.0 as usize] += 1;
            }
        }
        let mut lits: Vec<Lit> = Vec::new();
        let mut order: Vec<(usize, usize, Cref)> = Vec::with_capacity(plan.len());
        for &c in &plan {
            let start = lits.len();
            lits.extend_from_slice(self.arena.lits(c));
            lits[start..].sort_unstable_by_key(|l| (core::cmp::Reverse(count[l.0 as usize]), l.0));
            order.push((start, lits.len(), c));
        }
        self.ticks += lits.len() as u64 / 4;
        order.sort_unstable_by(|a, b| {
            let key = |l: &Lit| (core::cmp::Reverse(count[l.0 as usize]), l.0);
            let (x, y) = (&lits[a.0..a.1], &lits[b.0..b.1]);
            (x.iter().map(key))
                .cmp(y.iter().map(key))
                .then(a.2.cmp(&b.2))
        });
        for (start, end, c) in order {
            if self.ticks >= stop || self.unsat {
                all = false;
                break;
            }
            self.vivify_clause(c, &lits[start..end]);
        }
        self.undo_probe(0);
        self.drop_garbage();
        all
    }

    /// Tries `c`, whose literals are `sorted`, on top of what is left of the last clause's
    /// decisions.
    fn vivify_clause(&mut self, c: Cref, sorted: &[Lit]) {
        self.ticks += 1;
        self.arena.set_tried(c, true);
        for &l in sorted {
            let set = self.vars[l.var() as usize];
            if self.value(l) == Value::True {
                if set.level == 0 {
                    self.delete_clause(c);
                    return;
                }
                if set.reason == Reason::clause(c) {
                    self.undo_probe(set.level - 1);
                    break;
                }
            }
        }
        // Decisions are kept as far as this clause would make the same ones.
        let mut kept = 0;
        let mut implied = None;
        let mut conflict = None;
        for &l in sorted {
            if kept < self.decision_level() {
                if self.trail[self.trail_lim[kept as usize]] == !l {
                    kept += 1;
                    continue;
                }
                if self.value(l) == Value::Unset || self.vars[l.var() as usize].level > kept {
                    self.undo_probe(kept);
                }
            }
            match self.value(l) {
                Value::False => {}
                Value::True => {
                    implied = Some(l);
                    break;
                }
                Value::Unset => {
                    self.trail_lim.push(self.trail.len());
                    self.assign(!l, Reason::NONE);
                    kept += 1;
                    conflict = self.probe(c);
                    if conflict.is_some() {
                        break;
                    }
                }
            }
        }
        self.undo_probe(kept);
        // The decisions that the conflict, the implied literal, or the falsity of all the
        // literals rests on: the negations of a clause that follows by unit propagation.
        let learnt_used = self.trace(c, conflict, implied);
        let mut lits = core::mem::take(&mut self.learnt_lits);
        if lits.len() < sorted.len() {
            self.shorten(c, &mut lits);
        } else {
            // The clause follows from the others. A learned one is still of use where only a
            // conflict shows that: it can propagate where they do not. An irredundant one
            // can go if no learned clause, which may be deleted, had a part.
            let drop = if self.arena.is_learnt(c) {
                implied.is_some()
            } else {
                (conflict.is_some() || implied.is_some()) && !learnt_used
            };
            if drop {
                self.delete_clause(c);
            }
            if conflict.is_some() {
                self.undo_probe(kept - 1);
            }
        }
        self.learnt_lits = lits;
    }

    /// Puts the shorter clause `lits` in the place of `c`, and goes back to where it is
    /// neither false nor unit.
    fn shorten(&mut self, c: Cref, lits: &mut [Lit]) {
        match lits {
            [] => {
                self.undo_probe(0);
                self.contradiction();
            }
            &mut [unit] => {
                self.undo_probe(0);
                self.log_add(lits);
                self.delete_clause(c);
                self.assign(unit, Reason::NONE);
                if self.probe(super::arena::NO_CLAUSE).is_some() {
                    self.contradiction();
                }
            }
            _ => {
                for k in 0..2 {
                    let mut last = k;
                    for i in k + 1..lits.len() {
                        if self.vars[lits[i].var() as usize].level
                            > self.vars[lits[last].var() as usize].level
                        {
                            last = i;
                        }
                    }
                    lits.swap(k, last);
                }
                self.undo_probe(self.vars[lits[1].var() as usize].level - 1);
                if self.replace(c, lits) {
                    self.arena.set_tried(c, false);
                }
            }
        }
    }

    /// Follows a conflict, the true literal `implied`, or the falsity of all of `c`, back to
    /// decisions. `learnt_lits` gets the clause of their negations (and `implied`). Whether a
    /// learned clause other than `c` had a part.
    fn trace(&mut self, c: Cref, conflict: Option<Conflict>, implied: Option<Lit>) -> bool {
        self.learnt_lits.clear();
        self.analyzed.clear();
        let mut learnt = false;
        let mut open = 0;
        match (conflict, implied) {
            (Some(Conflict::Binary(a, b)), _) => {
                learnt |= b.learnt();
                self.reach(a);
                self.reach(b.lit());
            }
            (Some(Conflict::Clause(d)), _) => {
                learnt |= self.arena.is_learnt(d);
                self.reach_all(d, None);
            }
            (Some(Conflict::Lemma), _) => unreachable!("no theory takes part"),
            (None, Some(l)) => {
                self.learnt_lits.push(l);
                learnt |= self.reach_reason(!l);
            }
            (None, None) => self.reach_all(c, None),
        }
        while let Some(&v) = self.analyzed.get(open) {
            open += 1;
            // The literal of the variable that is false.
            let l = Lit::new(v, self.values[v as usize][0] == Value::False);
            if self.vars[v as usize].reason == Reason::NONE {
                self.learnt_lits.push(l);
            } else {
                learnt |= self.reach_reason(l);
            }
        }
        for &v in &self.analyzed {
            self.seen[v as usize] = 0;
        }
        self.ticks += open as u64 / 4;
        learnt
    }

    pub(super) fn reach(&mut self, l: Lit) {
        let v = l.var() as usize;
        if self.seen[v] == 0 && self.vars[v].level > 0 {
            self.seen[v] = 1;
            self.analyzed.push(l.var());
        }
    }

    pub(super) fn reach_all(&mut self, c: Cref, but: Option<Lit>) {
        for k in others(&self.arena.words, c) {
            let q = self.arena.words[k];
            if Some(q) != but {
                self.reach(q);
            }
        }
    }

    /// Goes on from the false literal `l` through the reason of its negation: whether that is
    /// a learned clause.
    pub(super) fn reach_reason(&mut self, l: Lit) -> bool {
        match self.vars[l.var() as usize].reason.why() {
            Because::Decided => false,
            Because::Binary(b) => {
                self.reach(b.lit());
                b.learnt()
            }
            Because::Clause(d) => {
                self.reach_all(d, Some(!l));
                self.arena.is_learnt(d)
            }
        }
    }
}
