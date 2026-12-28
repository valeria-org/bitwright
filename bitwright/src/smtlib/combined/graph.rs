//! Congruence closure with explanations and undo. Classes also know the value or
//! the constructor they contain, which decides selectors, testers and most
//! disequalities without search.

use super::terms::Sort;
use crate::hash::IdBuild;
use crate::prove::sat::Lit;
use hashbrown::HashTable;
use std::hash::BuildHasher;

pub(super) const NONE: u32 = u32::MAX;

/// What a node applies to its arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Symbol {
    /// A term whose arguments, if any, mean nothing here.
    Leaf,
    /// A numeral or another constant. Two of them are never equal.
    Value,
    Construct(u32),
    /// Field `1` of constructor `0`.
    Field(u32, u32),
    Test(u32),
    /// The array with one value everywhere, of this sort.
    Fill(Sort),
    /// The real value of a float of this sort.
    FloatValue(Sort),
    /// Rounding to a float of this sort.
    Round(Sort),
    /// Any other function, by a number the caller chose. Functions of several sorts are as
    /// many functions, unless an argument tells them apart.
    Function(u32),
    /// A product of two unknowns, and a quotient by one. Here they are functions like any
    /// other: of equal numbers they are equal.
    Times,
    Over,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Reason {
    Lit(Lit),
    /// Two applications of one symbol to equal arguments.
    Congruent(u32, u32),
    /// Equal applications of one constructor have equal arguments.
    Injective(u32, u32),
    /// A field or test of a term equal to this constructor application.
    Evaluates(u32, u32),
    /// The two are one term written in two ways.
    Always,
}

struct Node {
    symbol: Symbol,
    args: Box<[u32]>,
    root: u32,
    /// The next member of the class, in a ring.
    next: u32,
    size: u32,
    /// Applications with an argument in the class (at a root).
    parents: Vec<u32>,
    /// Equalities with a side in the class (at a root).
    equalities: Vec<u32>,
    /// The value or constructor application in the class (at a root).
    value: u32,
    /// The next node towards the root of its proof tree, and why it is equal.
    edge: Option<(u32, Reason)>,
    /// The literal that says a Boolean node is true.
    truth: Option<Lit>,
}

struct Equality {
    sides: [u32; 2],
    lit: Lit,
}

enum Undo {
    Merge {
        ends: [u32; 2],
        child: u32,
        parent: u32,
        parents: u32,
        equalities: u32,
        value: u32,
    },
    Insert(u32),
    Remove(u32),
}

/// A literal that follows from the pairs of equal nodes with it.
#[derive(Clone, Copy, Debug)]
pub(super) struct Implied {
    pub(super) lit: Lit,
    pub(super) because: [(u32, u32); 2],
}

#[derive(Default)]
pub(super) struct Graph {
    nodes: Vec<Node>,
    table: HashTable<u32>,
    equalities: Vec<Equality>,
    log: Vec<Undo>,
    queue: std::collections::VecDeque<(u32, u32, Reason)>,
    /// Merges that hold before any literal is assigned.
    base: Vec<(u32, u32, Reason)>,
    /// Literals implied so far and not yet taken, each with the log's length then.
    pub(super) implied: std::collections::VecDeque<(usize, Implied)>,
    /// Pairs merged since the caller last looked.
    pub(super) merged: Vec<(u32, u32)>,
    stamp: u32,
    /// Work not yet charged.
    pub(super) work: usize,
    seen: Vec<u32>,
    used: Vec<u32>,
}

pub(super) const TRUE: u32 = 0;
pub(super) const FALSE: u32 = 1;

impl Graph {
    pub(super) fn new() -> Self {
        let mut g = Self::default();
        g.add(Symbol::Value, &[]);
        g.add(Symbol::Value, &[]);
        g
    }

    #[cfg(test)]
    fn len(&self) -> u32 {
        self.nodes.len() as u32
    }

    /// A new node, only while no literal is assigned. The caller never adds the
    /// same application twice.
    pub(super) fn add(&mut self, symbol: Symbol, args: &[u32]) -> u32 {
        debug_assert!(self.log.is_empty());
        let id = self.nodes.len() as u32;
        let value = matches!(symbol, Symbol::Value | Symbol::Construct(_));
        self.nodes.push(Node {
            symbol,
            args: args.into(),
            root: id,
            next: id,
            size: 1,
            parents: Vec::new(),
            equalities: Vec::new(),
            value: if value { id } else { NONE },
            edge: None,
            truth: None,
        });
        self.seen.push(0);
        self.used.push(0);
        if !args.is_empty() && symbol != Symbol::Leaf {
            for (i, &a) in args.iter().enumerate() {
                if !args[..i].contains(&a) {
                    self.nodes[a as usize].parents.push(id);
                }
            }
            let hash = self.hash(id);
            let nodes = &self.nodes;
            self.table
                .insert_unique(hash, id, |&n| Self::hash_of(nodes, n));
            if let Some((node, c)) = self.evaluate(id, args[0]) {
                self.base.push((id, node, Reason::Evaluates(id, c)));
            }
        }
        id
    }

    /// Ties a Boolean node to the literal of its truth.
    pub(super) fn observe(&mut self, node: u32, lit: Lit) {
        self.nodes[node as usize].truth = Some(lit);
    }

    /// Ties a literal to the equality of two nodes.
    pub(super) fn equality(&mut self, a: u32, b: u32, lit: Lit) -> u32 {
        debug_assert!(self.log.is_empty() && a != b);
        let id = self.equalities.len() as u32;
        self.equalities.push(Equality { sides: [a, b], lit });
        self.nodes[a as usize].equalities.push(id);
        self.nodes[b as usize].equalities.push(id);
        id
    }

    pub(super) fn root(&self, n: u32) -> u32 {
        self.nodes[n as usize].root
    }

    pub(super) fn symbol(&self, n: u32) -> Symbol {
        self.nodes[n as usize].symbol
    }

    pub(super) fn args(&self, n: u32) -> &[u32] {
        &self.nodes[n as usize].args
    }

    /// The value or constructor application equal to `n`.
    pub(super) fn value(&self, n: u32) -> Option<u32> {
        let v = self.nodes[self.root(n) as usize].value;
        (v != NONE).then_some(v)
    }

    /// The applications with an argument in the class of `n`.
    pub(super) fn parents(&self, n: u32) -> &[u32] {
        &self.nodes[self.root(n) as usize].parents
    }

    pub(super) fn members(&self, n: u32) -> impl Iterator<Item = u32> + '_ {
        let mut at = Some(n);
        std::iter::from_fn(move || {
            let here = at?;
            let next = self.nodes[here as usize].next;
            at = (next != n).then_some(next);
            Some(here)
        })
    }

    fn hash_of(nodes: &[Node], id: u32) -> u64 {
        use std::hash::{Hash, Hasher};
        let n = &nodes[id as usize];
        let mut h = IdBuild.build_hasher();
        n.symbol.hash(&mut h);
        for &a in &n.args {
            nodes[a as usize].root.hash(&mut h);
        }
        h.finish()
    }

    fn hash(&self, id: u32) -> u64 {
        Self::hash_of(&self.nodes, id)
    }

    fn congruent(&self, a: u32, b: u32) -> bool {
        let (x, y) = (&self.nodes[a as usize], &self.nodes[b as usize]);
        x.symbol == y.symbol
            && x.args.len() == y.args.len()
            && x.args
                .iter()
                .zip(&y.args)
                .all(|(&p, &q)| self.root(p) == self.root(q))
    }

    fn unhash(&mut self, id: u32) -> bool {
        let hash = self.hash(id);
        let entry = self.table.find_entry(hash, |&n| n == id);
        entry.map(|e| e.remove()).is_ok()
    }

    fn rehash(&mut self, id: u32) {
        let hash = self.hash(id);
        let nodes = &self.nodes;
        self.table
            .insert_unique(hash, id, |&n| Self::hash_of(nodes, n));
    }

    /// What `n` is, if it reads a field or tests the constructor of `term` and
    /// the class of `term` has one: the node it equals and that constructor application.
    fn evaluate(&self, n: u32, term: u32) -> Option<(u32, u32)> {
        let c = self.value(term)?;
        let Symbol::Construct(con) = self.symbol(c) else {
            return None;
        };
        match self.symbol(n) {
            Symbol::Field(of, i) if of == con => Some((self.args(c)[i as usize], c)),
            Symbol::Test(of) => Some((if of == con { TRUE } else { FALSE }, c)),
            _ => None,
        }
    }

    pub(super) fn mark(&self) -> usize {
        self.log.len()
    }

    /// Takes back every merge after `mark`. At zero the merges that need no
    /// literal are queued again.
    pub(super) fn backtrack(&mut self, mark: usize) {
        self.queue.clear();
        self.merged.clear();
        while self.implied.back().is_some_and(|&(at, _)| at > mark) {
            self.implied.pop_back();
        }
        while self.log.len() > mark {
            match self.log.pop().expect("longer than the mark") {
                Undo::Insert(p) => {
                    let removed = self.unhash(p);
                    debug_assert!(removed);
                }
                Undo::Remove(p) => self.rehash(p),
                Undo::Merge {
                    ends: [a, b],
                    child,
                    parent,
                    parents,
                    equalities,
                    value,
                } => {
                    let size = self.nodes[child as usize].size;
                    let p = &mut self.nodes[parent as usize];
                    p.parents.truncate(parents as usize);
                    p.equalities.truncate(equalities as usize);
                    p.value = value;
                    p.size -= size;
                    let (x, y) = (
                        self.nodes[child as usize].next,
                        self.nodes[parent as usize].next,
                    );
                    self.nodes[child as usize].next = y;
                    self.nodes[parent as usize].next = x;
                    let mut at = child;
                    loop {
                        self.nodes[at as usize].root = child;
                        at = self.nodes[at as usize].next;
                        if at == child {
                            break;
                        }
                    }
                    // Later merges may have turned the edge around.
                    let from = |g: &Self, x: u32, y: u32| {
                        g.nodes[x as usize].edge.is_some_and(|(to, _)| to == y)
                    };
                    let source = if from(self, a, b) { a } else { b };
                    debug_assert!(from(self, a, b) || from(self, b, a));
                    self.nodes[source as usize].edge = None;
                }
            }
        }
        if mark == 0 {
            self.implied.clear();
            self.queue.extend(self.base.iter().copied());
        }
    }

    pub(super) fn merge(&mut self, a: u32, b: u32, reason: Reason) {
        self.queue.push_back((a, b, reason));
    }

    /// Makes two nodes equal whatever is assigned.
    pub(super) fn unite(&mut self, a: u32, b: u32) {
        self.base.push((a, b, Reason::Always));
    }

    pub(super) fn assert_equality(&mut self, equality: u32) {
        let Equality { sides: [a, b], lit } = self.equalities[equality as usize];
        self.merge(a, b, Reason::Lit(lit));
    }

    /// The literals behind an equality that is asserted not to hold but does.
    pub(super) fn refuted(&mut self, equality: u32) -> Option<Vec<Lit>> {
        let Equality { sides: [a, b], lit } = self.equalities[equality as usize];
        (self.root(a) == self.root(b)).then(|| {
            let mut lits = self.explain(&[(a, b)]);
            lits.push(!lit);
            lits
        })
    }

    /// Performs the queued merges and all they entail. A contradiction gives the
    /// literals it follows from.
    pub(super) fn propagate(&mut self) -> Option<Vec<Lit>> {
        while let Some((a, b, reason)) = self.queue.pop_front() {
            if self.root(a) == self.root(b) {
                continue;
            }
            if let Some((x, y)) = self.join(a, b, reason) {
                self.queue.clear();
                return Some(self.explain(&[(x, y)]));
            }
        }
        None
    }

    /// Unites two classes. Two different values in one are a contradiction.
    fn join(&mut self, mut a: u32, mut b: u32, reason: Reason) -> Option<(u32, u32)> {
        let (mut child, mut parent) = (self.root(a), self.root(b));
        if self.nodes[child as usize].size > self.nodes[parent as usize].size {
            (a, b, child, parent) = (b, a, parent, child);
        }
        // Turn the proof tree of `a` so that `a` is its root.
        let (mut at, mut link) = (a, (b, reason));
        while let Some((next, why)) = self.nodes[at as usize].edge.replace(link) {
            link = (at, why);
            at = next;
        }
        let moved = std::mem::take(&mut self.nodes[child as usize].parents);
        for &p in &moved {
            if self.unhash(p) {
                self.log.push(Undo::Remove(p));
            }
        }
        let equalities = std::mem::take(&mut self.nodes[child as usize].equalities);
        let (vc, vp) = (
            self.nodes[child as usize].value,
            self.nodes[parent as usize].value,
        );
        self.log.push(Undo::Merge {
            ends: [a, b],
            child,
            parent,
            parents: self.nodes[parent as usize].parents.len() as u32,
            equalities: self.nodes[parent as usize].equalities.len() as u32,
            value: vp,
        });
        let mut at = child;
        loop {
            self.nodes[at as usize].root = parent;
            at = self.nodes[at as usize].next;
            if at == child {
                break;
            }
        }
        // The side that had no value learns what it is before the lists join.
        if (vc == NONE) != (vp == NONE) {
            if vp == NONE {
                self.nodes[parent as usize].value = vc;
            }
            let (value, side, readers, eqs) = if vc == NONE {
                (vp, child, &moved[..], &equalities[..])
            } else {
                let p = &self.nodes[parent as usize];
                (vc, parent, &p.parents[..], &p.equalities[..])
            };
            let mut found = Vec::new();
            for &p in readers {
                if matches!(self.symbol(p), Symbol::Field(..) | Symbol::Test(_))
                    && let Some((node, c)) = self.evaluate(p, self.args(p)[0])
                {
                    found.push((p, node, Reason::Evaluates(p, c)));
                }
            }
            let mut implied = Vec::new();
            for &e in eqs {
                let Equality { sides: [x, y], lit } = self.equalities[e as usize];
                if let (Some(v), Some(w)) = (self.value(x), self.value(y))
                    && self.differ(v, w)
                {
                    implied.push(Implied {
                        lit: !lit,
                        because: [(x, v), (y, w)],
                    });
                }
            }
            if value == TRUE || value == FALSE {
                // The rings are still apart.
                for m in self.members(side) {
                    if let Some(l) = self.nodes[m as usize].truth {
                        implied.push(Implied {
                            lit: if value == TRUE { l } else { !l },
                            because: [(m, value), (m, m)],
                        });
                    }
                }
            }
            self.queue.extend(found);
            let at = self.log.len();
            self.implied.extend(implied.into_iter().map(|i| (at, i)));
        }
        let (x, y) = (
            self.nodes[child as usize].next,
            self.nodes[parent as usize].next,
        );
        self.nodes[child as usize].next = y;
        self.nodes[parent as usize].next = x;
        self.nodes[parent as usize].size += self.nodes[child as usize].size;
        for &e in &equalities {
            let Equality { sides: [x, y], lit } = self.equalities[e as usize];
            if self.root(x) == self.root(y) {
                let because = [(x, y), (x, x)];
                self.implied
                    .push_back((self.log.len(), Implied { lit, because }));
            }
        }
        for &p in &moved {
            let hash = self.hash(p);
            match self.table.find(hash, |&q| self.congruent(p, q)) {
                Some(&q) if q != p => self.queue.push_back((p, q, Reason::Congruent(p, q))),
                Some(_) => {}
                None => {
                    self.rehash(p);
                    self.log.push(Undo::Insert(p));
                }
            }
        }
        let p = &mut self.nodes[parent as usize];
        p.parents.extend_from_slice(&moved);
        p.equalities.extend_from_slice(&equalities);
        let c = &mut self.nodes[child as usize];
        (c.parents, c.equalities) = (moved, equalities);
        self.merged.push((a, b));
        if vc != NONE && vp != NONE {
            match (self.symbol(vc), self.symbol(vp)) {
                (Symbol::Construct(x), Symbol::Construct(y)) if x == y => {
                    for i in 0..self.args(vc).len() {
                        let pair = (self.args(vc)[i], self.args(vp)[i]);
                        (self.queue).push_back((pair.0, pair.1, Reason::Injective(vc, vp)));
                    }
                }
                _ => return Some((vc, vp)),
            }
        }
        None
    }

    /// Whether two values or constructor applications can never be equal.
    pub(super) fn differ(&self, v: u32, w: u32) -> bool {
        v != w
            && match (self.symbol(v), self.symbol(w)) {
                (Symbol::Construct(x), Symbol::Construct(y)) => x != y,
                _ => true,
            }
    }

    /// The literals that make each pair equal, without repetition.
    pub(super) fn explain(&mut self, pairs: &[(u32, u32)]) -> Vec<Lit> {
        self.stamp += 1;
        let done = self.stamp;
        let mut todo = pairs.to_vec();
        let mut lits = Vec::new();
        let mut climb = Vec::new();
        while let Some((x, y)) = todo.pop() {
            if x == y {
                continue;
            }
            debug_assert_eq!(self.root(x), self.root(y));
            // Mark the way up from x, then climb from y until it meets.
            let mut at = x;
            climb.clear();
            loop {
                climb.push(at);
                self.seen[at as usize] = done;
                match self.nodes[at as usize].edge {
                    Some((to, _)) => at = to,
                    None => break,
                }
            }
            let mut meet = y;
            while self.seen[meet as usize] != done {
                meet = self.nodes[meet as usize].edge.expect("one proof tree").0;
            }
            self.work += climb.len();
            for &c in &climb {
                self.seen[c as usize] = 0;
            }
            for start in [x, y] {
                let mut at = start;
                while at != meet {
                    self.work += 1;
                    let (to, reason) = self.nodes[at as usize].edge.expect("below the meeting");
                    if self.used[at as usize] != done {
                        self.used[at as usize] = done;
                        match reason {
                            Reason::Lit(l) => lits.push(l),
                            Reason::Always => {}
                            Reason::Congruent(p, q) => {
                                let (p, q) = (self.args(p), self.args(q));
                                todo.extend(p.iter().copied().zip(q.iter().copied()));
                            }
                            Reason::Injective(p, q) => todo.push((p, q)),
                            Reason::Evaluates(p, c) => todo.push((self.args(p)[0], c)),
                        }
                    }
                    at = to;
                }
            }
        }
        lits.sort_unstable();
        lits.dedup();
        lits
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::Rng;

    /// The closure of `pairs` computed naively over the same nodes.
    fn naive(g: &Graph, pairs: &[(u32, u32)]) -> Option<Vec<u32>> {
        let n = g.len();
        let mut root: Vec<u32> = (0..n).collect();
        let mut todo = pairs.to_vec();
        loop {
            while let Some((a, b)) = todo.pop() {
                let (x, y) = (root[a as usize], root[b as usize]);
                root.iter_mut().filter(|r| **r == x).for_each(|r| *r = y);
            }
            for a in 0..n {
                for b in 0..n {
                    let (ra, rb) = (root[a as usize], root[b as usize]);
                    let (p, q) = (g.args(a), g.args(b));
                    let same = p.len() == q.len()
                        && p.iter()
                            .zip(q)
                            .all(|(&x, &y)| root[x as usize] == root[y as usize]);
                    if ra != rb && a < b && !p.is_empty() && g.symbol(a) == g.symbol(b) && same {
                        todo.push((a, b));
                    }
                    if let (Symbol::Construct(x), Symbol::Construct(y)) = (g.symbol(a), g.symbol(b))
                        && ra == rb
                    {
                        if x != y {
                            return None;
                        }
                        for (&s, &t) in p.iter().zip(q) {
                            if root[s as usize] != root[t as usize] {
                                todo.push((s, t));
                            }
                        }
                    }
                    let constant = |x| matches!(g.symbol(x), Symbol::Value | Symbol::Construct(_));
                    let value = g.symbol(a) == Symbol::Value;
                    if a != b && ra == rb && value && constant(b) {
                        return None;
                    }
                    // `a` reads a field or tests the class of the constructor `b`.
                    if let Symbol::Construct(c) = g.symbol(b)
                        && matches!(g.symbol(a), Symbol::Field(..) | Symbol::Test(_))
                        && root[p[0] as usize] == rb
                    {
                        let to = match g.symbol(a) {
                            Symbol::Field(of, i) if of == c => g.args(b)[i as usize],
                            Symbol::Test(of) => u32::from(of != c),
                            _ => continue,
                        };
                        if root[to as usize] != ra {
                            todo.push((a, to));
                        }
                    }
                }
            }
            if todo.is_empty() {
                return Some(root);
            }
        }
    }

    #[test]
    fn closure_undo_and_explanations_agree_with_a_naive_closure() {
        let mut rng = Rng(11);
        let (mut consistent, mut conflicts) = (0, 0);
        for _ in 0..600 {
            let mut g = Graph::new();
            let mut pool: Vec<u32> = (0..5).map(|_| g.add(Symbol::Leaf, &[])).collect();
            pool.push(g.add(Symbol::Value, &[]));
            pool.push(g.add(Symbol::Construct(2), &[]));
            let mut known = std::collections::HashSet::new();
            for _ in 0..12 {
                let mut pick = || pool[rng.below(pool.len() as u64) as usize];
                let (a, b) = (pick(), pick());
                let (symbol, args) = match rng.below(6) {
                    0 | 1 => (Symbol::Function(0), vec![a]),
                    2 => (Symbol::Function(1), vec![a, b]),
                    3 => (Symbol::Construct(1), vec![a, b]),
                    4 => (Symbol::Field(1, rng.below(2) as u32), vec![a]),
                    _ => (Symbol::Test(1), vec![a]),
                };
                if known.insert((symbol, args.clone())) {
                    pool.push(g.add(symbol, &args));
                }
            }
            g.backtrack(0);
            // Literal k asserts pair k. Decisions are undone in random places.
            let mut pairs: Vec<(u32, u32)> = Vec::new();
            let mut marks = Vec::new();
            assert!(g.propagate().is_none() && naive(&g, &[]).is_some());
            for _ in 0..20 {
                if !marks.is_empty() && rng.below(3) == 0 {
                    let k = rng.below(marks.len() as u64) as usize;
                    g.backtrack(marks[k]);
                    let failed = g.propagate();
                    assert!(failed.is_none());
                    marks.truncate(k);
                    pairs.truncate(k);
                }
                let (a, b) = (
                    pool[rng.below(pool.len() as u64) as usize],
                    pool[rng.below(pool.len() as u64) as usize],
                );
                marks.push(g.mark());
                pairs.push((a, b));
                g.merge(a, b, Reason::Lit(Lit(pairs.len() as u32 - 1)));
                let conflict = g.propagate();
                let expected = naive(&g, &pairs);
                assert_eq!(conflict.is_none(), expected.is_some());
                let named = |lits: Vec<Lit>| -> Vec<(u32, u32)> {
                    lits.iter().map(|l| pairs[l.0 as usize]).collect()
                };
                if let Some(lits) = conflict {
                    conflicts += 1;
                    assert!(naive(&g, &named(lits)).is_none());
                    g.backtrack(marks.pop().unwrap());
                    pairs.pop();
                    continue;
                }
                consistent += 1;
                let expected = expected.unwrap();
                for x in 0..g.len() {
                    for y in 0..x {
                        let same = g.root(x) == g.root(y);
                        assert_eq!(same, expected[x as usize] == expected[y as usize]);
                        if same {
                            let because = named(g.explain(&[(x, y)]));
                            let few = naive(&g, &because).unwrap();
                            assert_eq!(few[x as usize], few[y as usize]);
                        }
                    }
                }
            }
        }
        assert!(
            consistent > 3_000 && conflicts > 300,
            "{consistent} {conflicts}"
        );
    }
}
