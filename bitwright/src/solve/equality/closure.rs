//! Congruence closure on the current Boolean trail. Each union joins
//! roots by size. Its reason records the *original* endpoints, either
//! asserted equal by SAT or forced equal by congruent applications.
//! Backtracking restores the class lists and removes new signatures.

use super::{Application, Counter, IdMap, Lit, Meter};

#[derive(Clone, Copy)]
pub(super) struct Fact {
    pub terms: [usize; 2],
    pub equal: bool,
}

/// Most SAT literals imply zero or one equality fact. Keep that
/// case contiguous with the trail lookup. A shared Boolean definition
/// can still imply arbitrarily many facts in either polarity.
#[derive(Clone, Default)]
pub(super) enum Facts {
    #[default]
    Empty,
    One(Fact),
    Many(Vec<Fact>),
}

impl Facts {
    pub(super) fn push(&mut self, fact: Fact) {
        match self {
            Self::Empty => *self = Self::One(fact),
            Self::One(old) => *self = Self::Many(vec![*old, fact]),
            Self::Many(v) => v.push(fact),
        }
    }

    pub(super) fn as_slice(&self) -> &[Fact] {
        match self {
            Self::Empty => &[],
            Self::One(fact) => std::slice::from_ref(fact),
            Self::Many(v) => v,
        }
    }
}

#[derive(Clone, Copy)]
struct Relation {
    terms: [usize; 2],
    literal: Lit,
}

#[derive(Clone, Copy)]
enum Reason {
    Asserted(Lit),
    Congruent(usize, usize),
}

#[derive(Clone, Copy)]
struct Merge {
    terms: [usize; 2],
    reason: Reason,
}

struct Class {
    /// Position of this link in the undo stack, or MAX at a root.
    link: usize,
    size: usize,
    constant: Option<usize>,
    uses: Vec<usize>,
    forbidden: Vec<Relation>,
    watches: Vec<Relation>,
}

enum Undo {
    Apart(usize, usize),
    Join {
        child: usize,
        old_constant: Option<usize>,
        signatures: usize,
        cause: Merge,
    },
}

type Signature = (u32, usize, usize);

pub(super) struct Closure<'a> {
    // Representative lookups are much more common than list updates.
    // Keep parent links together so these walks touch less memory.
    parents: Vec<usize>,
    classes: Vec<Class>,
    applications: &'a [Application],
    table: IdMap<Signature, usize>,
    inserted: Vec<Signature>,
    undo: Vec<Undo>,
    marks: Vec<(usize, Lit)>,
    pending: Vec<Merge>,
    seen: Vec<bool>,
    assigned: Vec<bool>,
    queue: Vec<Relation>,
}

impl<'a> Closure<'a> {
    pub fn new(constants: &[bool], applications: &'a [Application]) -> Self {
        let classes = constants
            .iter()
            .enumerate()
            .map(|(i, &fixed)| Class {
                link: usize::MAX,
                size: 1,
                constant: fixed.then_some(i),
                uses: Vec::new(),
                forbidden: Vec::new(),
                watches: Vec::new(),
            })
            .collect();
        let mut closure = Self {
            parents: (0..constants.len()).collect(),
            classes,
            applications,
            table: IdMap::default(),
            inserted: Vec::new(),
            undo: Vec::new(),
            marks: Vec::new(),
            pending: Vec::new(),
            seen: Vec::new(),
            assigned: Vec::new(),
            queue: Vec::new(),
        };
        for (i, app) in applications.iter().enumerate() {
            let [a, b] = app.args;
            closure.classes[a].uses.push(i);
            if a != b {
                closure.classes[b].uses.push(i);
            }
            // Structurally identical applications already share a node.
            let previous = closure.table.insert((app.op, a, b), i);
            debug_assert!(previous.is_none());
        }
        closure
    }

    /// Each observed equality is equivalent to its literal. For a Boolean
    /// term its two literals equate it with distinct constants, so learning
    /// that it equals either constant also forces that literal.
    pub fn observe(&mut self, facts: &[Facts]) {
        self.assigned.resize(facts.len() / 2, false);
        for (i, events) in facts.iter().enumerate() {
            for f in events.as_slice().iter().filter(|f| f.equal) {
                let watch = Relation {
                    terms: f.terms,
                    literal: Lit(i as u32),
                };
                for &v in &f.terms {
                    self.classes[v].watches.push(watch);
                }
            }
        }
    }

    pub fn root(&self, mut v: usize) -> usize {
        while self.parents[v] != v {
            v = self.parents[v];
        }
        v
    }

    fn rollback(&mut self, keep: usize) {
        self.pending.clear();
        let Some(&(len, _)) = self.marks.get(keep) else {
            return;
        };
        // An older implication might still hold, but it is no longer
        // safe to enqueue the whole list after a backjump.
        self.queue.clear();
        for (_, l) in self.marks.drain(keep..) {
            if let Some(flag) = self.assigned.get_mut(l.var() as usize) {
                *flag = false;
            }
        }
        while self.undo.len() > len {
            match self.undo.pop().unwrap() {
                Undo::Apart(a, b) => {
                    self.classes[a].forbidden.pop();
                    self.classes[b].forbidden.pop();
                }
                Undo::Join {
                    child,
                    old_constant,
                    signatures,
                    ..
                } => {
                    let c = &mut self.classes[child];
                    let parent = self.parents[child];
                    self.parents[child] = child;
                    c.link = usize::MAX;
                    let (size, uses, apart) = (c.size, c.uses.len(), c.forbidden.len());
                    let count = c.watches.len();
                    let p = &mut self.classes[parent];
                    p.watches.truncate(p.watches.len() - count);
                    p.constant = old_constant;
                    p.size -= size;
                    p.uses.truncate(p.uses.len() - uses);
                    p.forbidden.truncate(p.forbidden.len() - apart);
                    for key in self.inserted.drain(signatures..) {
                        self.table.remove(&key);
                    }
                }
            }
        }
    }

    /// Explain an impossible equality. Link numbers strictly increase on
    /// paths to the root, so following the earlier link stops at the common
    /// ancestor. Its own premises used only links *older* than that union.
    fn explain(
        &mut self,
        [x, y]: [usize; 2],
        apart: Option<Lit>,
        meter: &mut Meter<'_>,
    ) -> Result<Vec<Lit>, ()> {
        let mut clause: Vec<_> = apart.map(|l| !l).into_iter().collect();
        let mut todo = vec![(x, y)];
        self.seen.clear();
        self.seen.resize(self.undo.len(), false);
        while let Some((mut a, mut b)) = todo.pop() {
            while a != b {
                meter.charge(Counter::PassWork, 1).map_err(|_| ())?;
                if self.classes[a].link > self.classes[b].link {
                    std::mem::swap(&mut a, &mut b);
                }
                let i = self.classes[a].link;
                let parent = self.parents[a];
                if !std::mem::replace(&mut self.seen[i], true) {
                    let Undo::Join { cause, .. } = self.undo[i] else {
                        unreachable!()
                    };
                    let [u, v] = cause.terms;
                    todo.extend([(a, u), (parent, v)]);
                    match cause.reason {
                        Reason::Asserted(l) => clause.push(!l),
                        Reason::Congruent(i, j) => {
                            let [a, b] = self.applications[i].args;
                            let [c, d] = self.applications[j].args;
                            todo.extend([(a, c), (b, d)]);
                        }
                    }
                }
                a = parent;
            }
        }
        clause.sort_unstable();
        clause.dedup();
        // A reflexive equality can propagate without any premises.
        debug_assert!(x == y || !clause.is_empty());
        Ok(clause)
    }

    fn join(&mut self, mut cause: Merge, meter: &mut Meter<'_>) -> Result<Option<Vec<Lit>>, ()> {
        let [mut child, mut parent] = cause.terms.map(|x| self.root(x));
        if child == parent {
            return Ok(None);
        }
        if self.classes[child].size > self.classes[parent].size {
            std::mem::swap(&mut child, &mut parent);
            cause.terms.swap(0, 1);
        }
        let c = &mut self.classes[child];
        meter
            .charge(
                Counter::PassWork,
                1 + (c.uses.len() + c.forbidden.len() + c.watches.len()) as u64,
            )
            .map_err(|_| ())?;
        self.parents[child] = parent;
        c.link = self.undo.len();
        let (size, constant) = (c.size, c.constant);
        let p = &mut self.classes[parent];
        let old_constant = p.constant;
        p.size += size;
        p.constant = old_constant.or(constant);
        self.undo.push(Undo::Join {
            child,
            old_constant,
            signatures: self.inserted.len(),
            cause,
        });
        // Finish all list appends even on conflict. Undo relies on
        // their exact lengths, including the last, conflicting union.
        let [c, p] = self.classes.get_disjoint_mut([child, parent]).unwrap();
        p.watches.extend_from_slice(&c.watches);
        p.uses.extend_from_slice(&c.uses);
        p.forbidden.extend_from_slice(&c.forbidden);
        if let (Some(x), Some(y)) = (constant, old_constant) {
            return self.explain([x, y], None, meter).map(Some);
        }
        for &d in &self.classes[child].forbidden {
            if self.root(d.terms[0]) == self.root(d.terms[1]) {
                return self.explain(d.terms, Some(d.literal), meter).map(Some);
            }
        }
        for &d in &self.classes[child].watches {
            if !self.assigned[d.literal.var() as usize]
                && self.root(d.terms[0]) == self.root(d.terms[1])
            {
                self.queue.push(d);
            }
        }
        // Old signatures mention a non-root and cannot be queried until
        // rollback. Insert only new keys and log them for deletion.
        for &i in &self.classes[child].uses {
            let app = &self.applications[i];
            let [a, b] = app.args.map(|x| self.root(x));
            let key = (app.op, a, b);
            if let Some(&j) = self.table.get(&key) {
                if i != j {
                    self.pending.push(Merge {
                        terms: [app.result, self.applications[j].result],
                        reason: Reason::Congruent(i, j),
                    });
                }
            } else {
                self.table.insert(key, i);
                self.inserted.push(key);
            }
        }
        Ok(None)
    }

    pub fn check(
        &mut self,
        trail: &[Lit],
        keep: usize,
        facts: &[Facts],
        meter: &mut Meter<'_>,
    ) -> Result<Option<Vec<Lit>>, ()> {
        self.rollback(keep);
        meter
            .charge(Counter::PassWork, (trail.len() - self.marks.len()) as u64)
            .map_err(|_| ())?;
        for &literal in &trail[self.marks.len()..] {
            self.marks.push((self.undo.len(), literal));
            if let Some(flag) = self.assigned.get_mut(literal.var() as usize) {
                *flag = true;
            }
            for &Fact { terms, equal } in facts[literal.0 as usize].as_slice() {
                if equal {
                    self.pending.push(Merge {
                        terms,
                        reason: Reason::Asserted(literal),
                    });
                    while let Some(cause) = self.pending.pop() {
                        if let Some(clause) = self.join(cause, meter)? {
                            return Ok(Some(clause));
                        }
                    }
                } else {
                    let [a, b] = terms.map(|x| self.root(x));
                    if a == b {
                        return self.explain(terms, Some(literal), meter).map(Some);
                    }
                    let d = Relation { terms, literal };
                    self.classes[a].forbidden.push(d);
                    self.classes[b].forbidden.push(d);
                    self.undo.push(Undo::Apart(a, b));
                }
            }
        }
        while let Some(watch) = self.queue.pop() {
            if self.assigned[watch.literal.var() as usize] {
                continue;
            }
            let mut reason = self.explain(watch.terms, None, meter)?;
            reason.insert(0, watch.literal);
            return Ok(Some(reason));
        }
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{engine::Budget, testutil::Rng};

    #[test]
    fn one_literal_can_feed_multiple_relations_in_trail_order() {
        let mut events = Facts::default();
        for n in 0..6 {
            assert_eq!(events.as_slice().len(), n);
            events.push(Fact {
                terms: [n, n + 1],
                equal: true,
            });
        }
        let facts = [events, Facts::default()];
        let mut c = Closure::new(&[false; 7], &[]);
        let mut meter = Meter::new(Budget::default(), None);
        c.observe(&facts);
        assert_eq!(c.check(&[Lit(0)], 0, &facts, &mut meter), Ok(None));
        assert!((1..7).all(|v| c.root(v) == c.root(0)));
        assert_eq!(c.check(&[Lit(1)], 0, &facts, &mut meter), Ok(None));
        assert!((0..7).all(|v| c.root(v) == v));
    }

    // Reference closure by repeatedly scanning every pair of applications
    // and replacing all occurrences of one class label with the other.
    fn oracle(
        n: usize,
        apps: &[Application],
        facts: &[Facts],
        trail: &[Lit],
    ) -> Option<Vec<usize>> {
        let mut class: Vec<_> = (0..n).collect();
        let join = |classes: &mut [usize], i: usize, j: usize| {
            let (a, b) = (classes[i], classes[j]);
            if a == b {
                return false;
            }
            for c in classes {
                if *c == a {
                    *c = b;
                }
            }
            true
        };
        let activity = || trail.iter().flat_map(|l| facts[l.0 as usize].as_slice());
        for f in activity().filter(|f| f.equal) {
            join(&mut class, f.terms[0], f.terms[1]);
        }
        loop {
            let mut changed = false;
            for (i, a) in apps.iter().enumerate() {
                for b in &apps[..i] {
                    if a.op == b.op && a.args.map(|x| class[x]) == b.args.map(|x| class[x]) {
                        changed |= join(&mut class, a.result, b.result);
                    }
                }
            }
            if !changed {
                break;
            }
        }
        if class[0] == class[1]
            || activity().any(|f| !f.equal && class[f.terms[0]] == class[f.terms[1]])
        {
            None
        } else {
            Some(class)
        }
    }

    #[test]
    fn backtracking_congruence_and_explanations_match_fresh_saturation() {
        let mut rng = Rng(229105);
        let mut counts = [0usize; 3];
        for _ in 0..96 {
            let n = 21usize;
            let mut apps = Vec::new();
            for result in 7..n {
                let v = rng.below(result as u64) as usize;
                let w = if rng.chance(1, 2) {
                    v
                } else {
                    rng.below(result as u64) as usize
                };
                let op = rng.below(3) as u32;
                if !apps
                    .iter()
                    .any(|a: &Application| a.op == op && a.args == [v, w])
                {
                    apps.push(Application {
                        op,
                        args: [v, w],
                        result,
                    });
                }
            }
            let mut facts = vec![Facts::default(); 80];
            for pair in facts.as_chunks_mut::<2>().0 {
                for _ in 0..1 + u32::from(rng.chance(1, 10)) {
                    let terms = [rng.below(n as u64) as usize, rng.below(n as u64) as usize];
                    pair[0].push(Fact { terms, equal: true });
                    pair[1].push(Fact {
                        terms,
                        equal: false,
                    });
                }
            }
            let mut constants = vec![false; n];
            constants[..2].fill(true);
            let mut closure = Closure::new(&constants, &apps);
            closure.observe(&facts);
            let mut meter = Meter::new(Budget::default(), None);
            let mut trail = Vec::new();
            let mut good = 0;
            for _ in 0..128 {
                let keep = if rng.chance(1, 3) {
                    rng.below(good + 1)
                } else {
                    good
                };
                trail.truncate(keep as usize);
                for _ in 0..1 + rng.below(4) {
                    let l = Lit(rng.below(facts.len() as u64) as u32);
                    if !trail.contains(&l) && !trail.contains(&!l) {
                        trail.push(l);
                    }
                }
                let actual = closure
                    .check(&trail, keep as usize, &facts, &mut meter)
                    .unwrap();
                let expected = oracle(n, &apps, &facts, &trail);
                if let Some(clause) = actual {
                    let reasons: Vec<_> = clause.into_iter().map(|lit| !lit).collect();
                    assert!(oracle(n, &apps, &facts, &reasons).is_none());
                    if expected.is_none() {
                        counts[0] += 1;
                        assert!(reasons.iter().all(|l| trail.contains(l)));
                        good = keep;
                    } else {
                        counts[2] += 1;
                        assert!(!trail.contains(&reasons[0]) && !trail.contains(&!reasons[0]));
                        assert!(reasons[1..].iter().all(|l| trail.contains(l)));
                    }
                } else {
                    assert!(expected.is_some());
                }
                if let Some(class) = expected {
                    counts[1] += 1;
                    for i in 0..n {
                        for j in 0..i {
                            assert_eq!(closure.root(i) == closure.root(j), class[i] == class[j]);
                        }
                    }
                    good = trail.len() as u64;
                }
            }
        }
        assert!(counts.into_iter().all(|n| n > 100), "{counts:?}");
    }
}
