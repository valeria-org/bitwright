//! The binary implication graph: duplicate clauses, equal literals, and literals that lead to
//! a conflict by propagation alone.

use super::arena::NO_CLAUSE;
use super::{Conflict, Lit, Reason, Solver, Value};

const UNSEEN: u32 = u32::MAX;

impl Solver {
    /// Leaves one of equal binary clauses (not a learned one, if there is a choice), and
    /// fixes `l` where there are both `l ∨ x` and `l ∨ ¬x`.
    pub(super) fn tidy_binaries(&mut self) {
        // By literal: the last list it was in, and where.
        let mut seen: Vec<(u32, u32)> = vec![(UNSEEN, 0); self.lists.len()];
        let mut units = Vec::new();
        for i in 0..self.lists.len() {
            let mut bins = core::mem::take(&mut self.lists[i].bins);
            self.ticks += 1 + (bins.len() as u64 >> 2);
            let mut out = 0;
            for k in 0..bins.len() {
                let b = bins[k];
                let l = b.lit();
                let (list, at) = seen[l.0 as usize];
                if list == i as u32 {
                    let (kept, gone) = if bins[at as usize].learnt() {
                        (b, bins[at as usize])
                    } else {
                        (bins[at as usize], b)
                    };
                    bins[at as usize] = kept;
                    self.binaries[usize::from(gone.learnt())] -= 1;
                    if (!Lit(i as u32)) < l {
                        self.log_delete(&[!Lit(i as u32), l]);
                    }
                    continue;
                }
                if seen[(!l).0 as usize].0 == i as u32 {
                    units.push(!Lit(i as u32));
                }
                seen[l.0 as usize] = (i as u32, out as u32);
                bins[out] = b;
                out += 1;
            }
            bins.truncate(out);
            self.lists[i].bins = bins;
        }
        for l in units {
            if !self.fix(l) {
                return;
            }
        }
        self.simplify();
    }

    /// Replaces literals that are equal by binary clauses (the strongly connected components
    /// of the implications; Tarjan 1972) by one of them. The others are removed.
    pub(super) fn substitute(&mut self) {
        let n = self.lists.len();
        let Some(repr) = self.representatives() else {
            return;
        };
        if (0..n).all(|i| repr[i].0 as usize == i) {
            return;
        }
        let map = |l: Lit| repr[l.0 as usize];
        // Every new clause is logged before an old one goes: it follows through the binary
        // clauses that made the literals equal.
        let mut gone: Vec<Vec<Lit>> = Vec::new();
        for i in (0..n as u32).step_by(2) {
            let (x, r) = (Lit(i), map(Lit(i)));
            if r != x {
                for (l, other) in [(x, !r), (!x, r)] {
                    // Kept with the removed variable: no deletion of it is logged.
                    self.log_add(&[l, other]);
                }
            }
        }
        self.unwatch_all();
        let from = self.trail.len();
        let old: Vec<([Lit; 2], bool)> = (self.binary_clauses(false).map(|c| (c, false)))
            .chain(self.learnt_binaries().map(|c| (c, true)))
            .collect();
        self.ticks += old.len() as u64;
        for list in &mut self.lists {
            list.bins.clear();
        }
        self.binaries = [0; 2];
        let mut units = Vec::new();
        for (c, learnt) in old {
            let [a, b] = c.map(map);
            if [a, b] != c {
                if a == b {
                    self.log_add(&[a]);
                } else if a != !b {
                    self.log_add(&[a, b]);
                }
                if self.proof.is_some() {
                    gone.push(c.to_vec());
                }
            }
            if a == b {
                units.push(a);
            } else if a != !b {
                self.add_binary(a, b, learnt);
            }
        }
        let mut buffer = core::mem::take(&mut self.clause_buffer);
        for k in 0..2 {
            let mut list = core::mem::take(self.clauses_mut(k));
            self.ticks += list.len() as u64;
            list.retain(|&c| {
                let lits = self.arena.lits(c);
                if lits.iter().all(|&l| map(l) == l) {
                    return true;
                }
                buffer.clear();
                buffer.extend(lits.iter().map(|&l| map(l)));
                buffer.sort_unstable();
                buffer.dedup();
                self.note_lost(c);
                if self.proof.is_some() {
                    gone.push(self.arena.lits(c).to_vec());
                }
                if buffer.windows(2).any(|w| w[0].var() == w[1].var()) {
                    self.arena.delete(c);
                    return false;
                }
                self.log_add(&buffer);
                self.note_new(&buffer);
                let learnt = self.arena.is_learnt(c);
                match buffer[..] {
                    [l] => units.push(l),
                    [a, b] => self.add_binary(a, b, learnt),
                    _ => {
                        let len = buffer.len();
                        self.arena.lits_mut(c)[..len].copy_from_slice(&buffer);
                        self.arena.truncate(c, len);
                        self.arena.set_tried(c, false);
                        return true;
                    }
                }
                self.arena.delete(c);
                false
            });
            *self.clauses_mut(k) = list;
        }
        self.clause_buffer = buffer;
        for c in gone {
            self.log_delete(&c);
        }
        for i in (0..n as u32).step_by(2) {
            let (x, r) = (Lit(i), map(Lit(i)));
            if r != x {
                self.removed.begin(x.var());
                self.removed.push(x, [x, !r].into_iter());
                self.removed.push(!x, [!x, r].into_iter());
                self.order.remove(x.var());
            }
        }
        for l in units {
            match self.value(l) {
                Value::True => {}
                Value::False => return self.contradiction(),
                Value::Unset => self.assign(l, Reason::NONE),
            }
        }
        self.watch_all(from);
        if !self.unsat {
            self.tidy_binaries();
        }
    }

    fn learnt_binaries(&self) -> impl Iterator<Item = [Lit; 2]> {
        self.lists.iter().enumerate().flat_map(move |(i, list)| {
            let a = !Lit(i as u32);
            (list.bins.iter())
                .filter(move |b| a < b.lit() && b.learnt())
                .map(move |b| [a, b.lit()])
        })
    }

    /// For each literal the least variable's among those equal to it. `None` if a literal is
    /// equal to its negation: that is a contradiction, which is recorded.
    fn representatives(&mut self) -> Option<Vec<Lit>> {
        let n = self.lists.len();
        let mut repr: Vec<Lit> = (0..n as u32).map(Lit).collect();
        let mut index = vec![UNSEEN; n];
        let mut low = vec![UNSEEN; n];
        let mut clock = 0;
        let mut component: Vec<u32> = Vec::new();
        let mut path: Vec<(u32, u32)> = Vec::new();
        for root in 0..n as u32 {
            if index[root as usize] != UNSEEN || self.lists[root as usize].bins.is_empty() {
                continue;
            }
            path.push((root, 0));
            while let Some(&mut (l, ref mut at)) = path.last_mut() {
                let i = l as usize;
                if *at == 0 {
                    index[i] = clock;
                    low[i] = clock;
                    clock += 1;
                    component.push(l);
                    self.ticks += 1;
                }
                if let Some(b) = self.lists[i].bins.get(*at as usize) {
                    *at += 1;
                    let next = b.lit().0;
                    if index[next as usize] == UNSEEN {
                        path.push((next, 0));
                    } else {
                        // (A finished component's literals have the highest index.)
                        low[i] = low[i].min(low[next as usize]);
                    }
                    // A literal is entered once: its first implication is counted already.
                    continue;
                }
                path.pop();
                if let Some(&(parent, _)) = path.last() {
                    low[parent as usize] = low[parent as usize].min(low[i]);
                }
                if low[i] == index[i] {
                    let start = (component.iter().rposition(|&x| x == l)).expect("on the stack");
                    let least = component[start..].iter().min().copied().expect("not empty");
                    for &x in &component[start..] {
                        low[x as usize] = UNSEEN;
                        repr[x as usize] = Lit(least);
                        if x == least ^ 1 {
                            // Each of the two implies the other.
                            if self.fix(Lit(least)) {
                                self.contradiction();
                            }
                            return None;
                        }
                    }
                    component.truncate(start);
                }
            }
        }
        // The components of the negations are the negated components: the least variable is
        // the same, and so its literals are each other's negation.
        debug_assert!((0..n).all(|i| repr[i ^ 1] == !repr[i]));
        Some(repr)
    }

    /// Fixes the negations of literals whose propagation meets a conflict, trying those that
    /// imply others and are implied by none (Lynce and Marques-Silva, "Probing-Based
    /// Preprocessing Techniques", 2003), for about `limit` ticks: whether it tried them all.
    pub(super) fn probe_literals(&mut self, limit: u64) -> bool {
        let stop = self.ticks + limit;
        let n = self.lists.len();
        let from = self.upkeep.probe_from as usize;
        for k in 0..n {
            if self.ticks >= stop {
                self.upkeep.probe_from = ((from + k) % n) as u32;
                return false;
            }
            let l = Lit(((from + k) % n) as u32);
            if self.value(l) != Value::Unset
                || self.lists[l.0 as usize].bins.is_empty()
                || !self.lists[(!l).0 as usize].bins.is_empty()
                || self.upkeep.probed[l.0 as usize] == self.trail.len() as u32
            {
                continue;
            }
            self.upkeep.probed[l.0 as usize] = self.trail.len() as u32;
            self.trail_lim.push(self.trail.len());
            self.assign(l, Reason::NONE);
            let unit = self.probe(NO_CLAUSE).map(|c| self.dominator(c));
            self.undo_probe(0);
            if let Some(l) = unit
                && !self.fix(!l)
            {
                break;
            }
        }
        true
    }

    /// The last literal through which the only decision leads to the conflict.
    fn dominator(&mut self, conflict: Conflict) -> Lit {
        self.analyzed.clear();
        match conflict {
            Conflict::Binary(a, b) => {
                self.reach(a);
                self.reach(b.lit());
            }
            Conflict::Clause(c) => self.reach_all(c, None),
            Conflict::Lemma => unreachable!("no theory takes part"),
        }
        let mut done = 0;
        let mut at = self.trail.len();
        let last = loop {
            at -= 1;
            let l = self.trail[at];
            if self.seen[l.var() as usize] == 0 {
                continue;
            }
            done += 1;
            if done == self.analyzed.len() {
                break l;
            }
            self.reach_reason(!l);
        };
        for &v in &self.analyzed {
            self.seen[v as usize] = 0;
        }
        last
    }
}
