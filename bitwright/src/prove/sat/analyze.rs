//! Conflict analysis: the first-UIP clause, minimized, with its glue (literal block distance).

use super::arena::Cref;
use super::propagate::others;
use super::reduce::OPENING_TIER;
use super::{Because, Bin, Conflict, Lit, Reason, Solver, TIER1, TIER2, Var};

/// In the learned clause, or shown to follow from it.
const IMPLIED: u8 = 1;
/// Known not to follow from the learned clause.
const POISON: u8 = 2;
/// In the part of the learned clause being shrunk.
const SHRUNK: u8 = 4;

impl Solver {
    /// Marks the variable of a false literal met in the analysis: the literal is resolved
    /// away later if it was set at the conflict's level, else it is in the learned clause.
    fn meet(&mut self, q: Lit, open: &mut u32) {
        let v = q.var() as usize;
        let level = self.vars[v].level;
        if self.seen[v] == 0 && level > 0 {
            self.seen[v] = IMPLIED;
            self.analyzed.push(q.var());
            if level >= self.decision_level() {
                *open += 1;
            } else {
                self.learnt_lits.push(q);
            }
        }
    }

    /// Notes that a learned clause took part in a conflict: it outlives the next reductions,
    /// and its glue goes down if it spans fewer levels now.
    fn use_clause(&mut self, c: Cref) {
        if !self.arena.is_learnt(c) {
            return;
        }
        let mut keep = TIER1;
        if self.pace.opening.is_some() {
            keep = OPENING_TIER;
            self.bump_clause(c);
        }
        let mut glue = self.arena.glue(c);
        if glue > keep {
            let now = self.glue_of(others(&self.arena.words, c));
            if now < glue {
                glue = now;
                self.arena.set_glue(c, now);
            }
        }
        self.arena.set_used(c, if glue <= TIER2 { 2 } else { 1 });
    }

    /// Makes `l`, implied by the binary clause `l ∨ other`, its first literal, as propagation
    /// does with a longer clause.
    fn implied_first(&mut self, l: Lit, other: Lit) {
        for (at, holds, first) in [(other, l, true), (l, other, false)] {
            let bins = &mut self.lists[(!at).0 as usize].bins;
            if let Some(e) = bins.iter_mut().find(|e| e.lit() == holds) {
                *e = Bin::new(holds, e.learnt(), first);
            }
        }
    }

    fn next_stamp(&mut self) -> u32 {
        let levels = self.decision_level() as usize + 1;
        if self.level_seen.len() < levels {
            self.level_seen.resize(levels, 0);
        }
        self.level_stamp = self.level_stamp.wrapping_add(1);
        if self.level_stamp == 0 {
            self.level_seen.fill(0);
            self.level_stamp = 1;
        }
        self.level_stamp
    }

    /// The decision levels among an assigned clause's literals.
    fn glue_of(&mut self, lits: core::ops::Range<usize>) -> u32 {
        let stamp = self.next_stamp();
        let mut glue = 0;
        for l in &self.arena.words[lits] {
            let level = self.vars[l.var() as usize].level as usize;
            if level > 0 && self.level_seen[level] != stamp {
                self.level_seen[level] = stamp;
                glue += 1;
            }
        }
        glue.max(1)
    }

    /// First-UIP conflict analysis: the learned clause goes to `learnt_lits` (the asserting
    /// literal first, one of the level to go back to second); that level and the glue are
    /// returned. The variables met are bumped.
    pub(super) fn analyze(&mut self, conflict: Conflict) -> (u32, u32) {
        self.learnt_lits.clear();
        self.learnt_lits.push(Lit(0));
        self.analyzed.clear();
        let mut open = 0;
        match conflict {
            Conflict::Binary(a, b) => {
                let (first, second) = if b.first() {
                    (b.lit(), a)
                } else {
                    (a, b.lit())
                };
                self.meet(first, &mut open);
                self.meet(second, &mut open);
            }
            Conflict::Clause(c) => {
                self.use_clause(c);
                for k in others(&self.arena.words, c) {
                    self.meet(self.arena.words[k], &mut open);
                }
            }
            Conflict::Lemma => {
                for k in 0..self.lemma.len() {
                    self.meet(self.lemma[k], &mut open);
                }
            }
        }
        let mut idx = self.trail.len();
        let uip = loop {
            // The next literal of the trail marked seen.
            loop {
                idx -= 1;
                let v = self.trail[idx].var() as usize;
                // (Those of lower levels are in the clause.)
                if self.seen[v] != 0 && self.vars[v].level == self.decision_level() {
                    break;
                }
            }
            let l = self.trail[idx];
            open -= 1;
            if open == 0 {
                break l;
            }
            self.seen[l.var() as usize] = 0;
            match self.vars[l.var() as usize].reason.why() {
                Because::Decided => unreachable!("a reason for every implied literal"),
                Because::Binary(b) => {
                    if b.first() && self.pace.opening.is_some() {
                        self.implied_first(l, b.lit());
                    }
                    self.meet(b.lit(), &mut open);
                }
                Because::Clause(c) => {
                    self.use_clause(c);
                    for k in others(&self.arena.words, c) {
                        let q = self.arena.words[k];
                        if q != l {
                            self.meet(q, &mut open);
                        }
                    }
                }
            }
        };
        self.learnt_lits[0] = !uip;
        self.minimize();
        let stamp = self.next_stamp();
        let mut glue = 0;
        // The backtrack level: the highest level among the rest, that literal second.
        let (mut back, mut second) = (0, 0);
        for (i, l) in self.learnt_lits.iter().enumerate() {
            let level = self.vars[l.var() as usize].level;
            if self.level_seen[level as usize] != stamp {
                self.level_seen[level as usize] = stamp;
                glue += 1;
            }
            if i > 0 && level > back {
                (back, second) = (level, i);
            }
        }
        if second > 1 {
            self.learnt_lits.swap(1, second);
        }
        self.bump();
        (back, glue)
    }

    /// Recursive minimization with poison caching: drops literals implied by the others.
    fn minimize(&mut self) {
        let mut learnt = core::mem::take(&mut self.learnt_lits);
        let levels = learnt[1..].iter().fold(0u32, |acc, l| {
            acc | (1 << (self.vars[l.var() as usize].level & 31))
        });
        self.marked.clear();
        self.marked.extend(learnt.iter().map(|l| l.var()));
        let mut first = true;
        learnt.retain(|&l| core::mem::take(&mut first) || !self.redundant(l, levels));
        if self.pace.opening.is_none() {
            self.shrink(&mut learnt, levels);
        }
        for &v in &self.marked {
            self.seen[v as usize] = 0;
        }
        self.learnt_lits = learnt;
    }

    /// Replaces the literals of a decision level by one, the unique implication point through
    /// which that level leads to all of them, if the rest of what it needs is implied by the
    /// clause (Fleury and Biere, "Efficient All-UIP Learned Clause Minimization", 2021).
    fn shrink(&mut self, learnt: &mut Vec<Lit>, levels: u32) {
        if learnt.len() < 3 {
            return;
        }
        learnt[1..].sort_unstable_by_key(|l| {
            let set = self.vars[l.var() as usize];
            core::cmp::Reverse((set.level, set.at))
        });
        let mut out = 1;
        let mut from = 1;
        while let Some(&l) = learnt.get(from) {
            let level = self.vars[l.var() as usize].level;
            let end = (learnt[from..].iter())
                .position(|l| self.vars[l.var() as usize].level != level)
                .map_or(learnt.len(), |n| from + n);
            if end - from > 1
                && let Some(l) = self.level_uip(&learnt[from..end], level, levels)
            {
                learnt[out] = !l;
                out += 1;
            } else {
                learnt.copy_within(from..end, out);
                out += end - from;
            }
            from = end;
        }
        learnt.truncate(out);
    }

    /// The literal of `level` that implies all of `block`'s negations, which are of that
    /// level, the last one first.
    fn level_uip(&mut self, block: &[Lit], level: u32, levels: u32) -> Option<Lit> {
        self.analyzed_block.clear();
        self.analyzed_block.extend(block.iter().map(|l| l.var()));
        for l in block {
            self.seen[l.var() as usize] |= SHRUNK;
        }
        let mut open = block.len();
        let mut at = self.vars[block[0].var() as usize].at as usize;
        let found = loop {
            let l = self.trail[at];
            if self.seen[l.var() as usize] & SHRUNK == 0 {
                at -= 1;
                continue;
            }
            open -= 1;
            if open == 0 {
                break Some(l);
            }
            let reason = self.vars[l.var() as usize].reason;
            let fits = match reason.why() {
                Because::Decided => unreachable!("a level's decision comes last"),
                Because::Binary(b) => self.joins(b.lit(), level, levels, &mut open),
                Because::Clause(c) => others(&self.arena.words, c).all(|k| {
                    let q = self.arena.words[k];
                    q == l || self.joins(q, level, levels, &mut open)
                }),
            };
            if !fits {
                break None;
            }
            at -= 1;
        };
        for &v in &self.analyzed_block {
            self.seen[v as usize] &= !SHRUNK;
        }
        found
    }

    /// Whether the false literal `q`, met while a block is shrunk, is implied by the clause
    /// or of the block's level: that one is marked.
    fn joins(&mut self, q: Lit, level: u32, levels: u32, open: &mut usize) -> bool {
        let v = q.var() as usize;
        let its = self.vars[v].level;
        if its == level {
            if self.seen[v] & SHRUNK == 0 {
                self.seen[v] |= SHRUNK;
                self.analyzed_block.push(q.var());
                *open += 1;
            }
            return true;
        }
        its == 0
            || match self.seen[v] {
                IMPLIED => true,
                POISON => false,
                _ => {
                    let implied = levels >> (its & 31) & 1 != 0 && self.redundant(q, levels);
                    self.seen[v] = if implied { IMPLIED } else { POISON };
                    self.marked.push(q.var());
                    implied
                }
            }
    }

    /// Whether `l` (in the learned clause) is implied by the clause's other literals, through
    /// the reasons of the literals it depends on.
    fn redundant(&mut self, l: Lit, levels: u32) -> bool {
        let reason = self.vars[l.var() as usize].reason;
        if reason == Reason::NONE {
            return false;
        }
        self.stack.clear();
        self.stack.push((l.var(), reason, 0));
        while let Some(&mut (v, reason, ref mut at)) = self.stack.last_mut() {
            let q = match reason.why() {
                Because::Decided => unreachable!("only implied literals are followed"),
                Because::Binary(b) if *at == 0 => b.lit(),
                Because::Clause(c) if (*at as usize) < self.arena.len(c) => {
                    self.arena.lits(c)[*at as usize]
                }
                _ => {
                    self.stack.pop();
                    continue;
                }
            };
            *at += 1;
            let u = q.var() as usize;
            let set = self.vars[u];
            if q.var() == v || set.level == 0 || self.seen[u] == IMPLIED {
                continue;
            }
            if self.seen[u] == POISON
                || set.reason == Reason::NONE
                || levels >> (set.level & 31) & 1 == 0
            {
                for &(on_path, _, _) in &self.stack[1..] {
                    self.seen[on_path as usize] = POISON;
                }
                return false;
            }
            self.seen[u] = IMPLIED;
            self.marked.push(q.var());
            self.stack.push((q.var(), set.reason, 0));
        }
        true
    }

    /// The variables of the conflict come first from now on.
    fn bump(&mut self) {
        let mut met = core::mem::take(&mut self.analyzed);
        if !self.order.focused() {
            for &v in &met {
                self.order.bump_score(v);
            }
            self.order.decay();
        } else {
            // In the order they have in the queue, which stays stable.
            met.sort_unstable_by_key(|&v: &Var| self.order.stamp(v));
            for &v in &met {
                self.order.move_to_front(v, false);
            }
        }
        self.analyzed = met;
    }

    /// `a`, an assumption found false at its turn, and the assumptions decided before it
    /// that its falsity follows from: walked back along the reasons from `a`'s variable to
    /// the decisions, which under assumptions are assumptions.
    pub(super) fn analyze_final(&mut self, a: Lit) {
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
            let mark = |q: Lit, seen: &mut [u8]| {
                // (Not the implied literal itself: it is done, and a mark left on it would
                // outlive this walk.)
                if q != l && self.vars[q.var() as usize].level > 0 {
                    seen[q.var() as usize] = 1;
                }
            };
            match self.vars[v].reason.why() {
                Because::Decided => {
                    if l != a {
                        self.failed.push(l);
                    }
                }
                Because::Binary(b) => mark(b.lit(), &mut self.seen),
                Because::Clause(c) => {
                    for &q in self.arena.lits(c) {
                        mark(q, &mut self.seen);
                    }
                }
            }
        }
        self.seen[a.var() as usize] = 0;
    }
}
