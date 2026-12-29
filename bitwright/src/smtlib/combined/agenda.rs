//! What a partial assignment still has to settle. The assertions must hold, a
//! disjunction through one of its sides, and only the terms met on the way have to mean
//! anything. The search decides what comes next here, and stops when nothing does,
//! however many atoms it never looked at.

use super::engine::{Engine, Relevant};
use super::terms::{Atom, Id, Leaf, Op, Sort};
use crate::expr::OpCode;
use crate::hash::IdSet;
use crate::prove::sat::Lit;

/// How deep to look for the value of a formula without a variable of its own.
const LOOK: u32 = 8;

#[derive(Clone, Copy, Debug)]
pub(super) enum Duty {
    /// This formula has this value, or any if none is given.
    Formula(u32, Option<bool>),
    /// This term means what its operator says.
    Term(Id),
    /// The arm this conditional term takes does.
    Arm(Id),
    /// One literal of this lemma holds.
    Lemma(u32),
    /// This formula has a value, true if nothing speaks against it.
    Either(u32),
}

/// A formula on the way to the next decision.
struct Place {
    /// The formula, which is no negation, and what it should be.
    of: (u32, bool),
    /// Where all parts are needed: the first open one, and what comes after it.
    at: Option<(u32, bool)>,
    rest: Vec<(u32, bool)>,
    /// How much of the trail this rests on.
    trail: usize,
}

impl Place {
    fn new(of: (u32, bool), trail: usize) -> Self {
        Self {
            of,
            at: None,
            rest: Vec::new(),
            trail,
        }
    }
}

#[derive(Default)]
pub(super) struct Agenda {
    pub(super) duties: Vec<Duty>,
    next: usize,
    seen: IdSet<u64>,
    order: Vec<u64>,
    path: Vec<Place>,
    /// Where things stood before what was done at each length of the trail.
    log: Vec<(usize, usize, usize, usize)>,
}

pub(super) enum Step {
    Decide(Lit),
    /// Nothing is left.
    Enough,
    /// The search has to go on by itself.
    Lost,
}

impl Agenda {
    pub(super) fn restart(&mut self, duties: impl Iterator<Item = Duty>) {
        self.duties.clear();
        self.duties.extend(duties);
        self.next = 0;
        self.seen.clear();
        self.order.clear();
        self.path.clear();
        self.log.clear();
    }

    /// Takes back what relied on more of the trail than its first `keep` literals.
    pub(super) fn backtrack(&mut self, keep: usize) {
        while self.path.pop_if(|p| p.trail > keep).is_some() {}
        while let Some(&(trail, duties, next, seen)) = self.log.last() {
            if trail <= keep {
                break;
            }
            self.duties.truncate(duties);
            self.next = next;
            for k in self.order.drain(seen..) {
                self.seen.remove(&k);
            }
            self.log.pop();
        }
    }

    fn begin(&mut self, trail: usize) {
        if self.log.last().is_none_or(|l| l.0 != trail) {
            let state = (trail, self.duties.len(), self.next, self.order.len());
            self.log.push(state);
        }
    }

    fn add(&mut self, duty: Duty) {
        let key = match duty {
            Duty::Formula(e, None) => u64::from(e) << 3,
            Duty::Formula(e, Some(v)) => u64::from(e) << 3 | 1 | u64::from(v) << 1,
            Duty::Term(t) => u64::from(t) << 3 | 4,
            Duty::Arm(t) => u64::from(t) << 3 | 5,
            Duty::Lemma(_) | Duty::Either(_) => unreachable!("only at the start"),
        };
        if self.seen.insert(key) {
            self.order.push(key);
            self.duties.push(duty);
        }
    }
}

impl Engine<'_, '_> {
    /// Goes through the members of a conjunction, given as a conjunction that holds or a
    /// disjunction that does not. Each is a formula and the value it has to have. Inner
    /// ones the clauses treat as part of the whole are not members themselves. Stops
    /// when `f` says so.
    fn members(&self, e: u32, positive: bool, mut f: impl FnMut(u32, bool) -> bool) {
        let mut rest: Vec<(u32, bool)> = Vec::new();
        let mut next = self.following(&mut rest, (e, positive), true);
        while let Some((e, p)) = next {
            if !f(e, p) {
                return;
            }
            next = (rest.pop()).and_then(|next| self.following(&mut rest, next, false));
        }
    }

    /// The value of a formula as far as the assignment fixes it.
    fn known(&self, e: u32, depth: u32) -> Option<bool> {
        // What the parts of a formula with a variable say of it has been propagated.
        if let Some(l) = self.known_literal(e) {
            return self.value(l);
        }
        let n = self.cx.node(e);
        if n.op == OpCode::Sym {
            // Without a variable it makes no difference to any clause.
            return Some(false);
        }
        if depth == 0 {
            return None;
        }
        match n.op {
            OpCode::Const => self.cx.const_val(e).map(|v| !v.is_zero()),
            OpCode::Not => self.known(n.a, depth - 1).map(|v| !v),
            OpCode::And | OpCode::Or => {
                let and = n.op == OpCode::And;
                let mut all = Some(and);
                self.members(e, and, |x, p| {
                    match self.known(x, depth - 1) {
                        Some(v) if v == p => {}
                        Some(_) => all = Some(!and),
                        None => all = None,
                    }
                    all != Some(!and)
                });
                all
            }
            OpCode::Select => {
                let side = if self.known(n.a, depth - 1)? {
                    n.b
                } else {
                    n.c
                };
                self.known(side, depth - 1)
            }
            OpCode::Eq | OpCode::Ne | OpCode::Xor if self.cx.wid(n.a) == 1 => {
                let same = self.known(n.a, depth - 1)? == self.known(n.b, depth - 1)?;
                Some(same == (n.op == OpCode::Eq))
            }
            _ => None,
        }
    }

    /// The value a formula has if undecided comparisons go by the numbers now. This is a guess,
    /// so nothing is looked at but the formula and its parts.
    fn likely(&self, e: u32) -> bool {
        let of = |x: u32| {
            let l = self.known_literal(x)?;
            self.value(l).or_else(|| self.leaning(l))
        };
        if let Some(v) = of(e) {
            return v;
        }
        let of = |x: u32| of(x).unwrap_or(false);
        let n = self.cx.node(e);
        match n.op {
            OpCode::Const => self.cx.const_val(e).is_some_and(|v| !v.is_zero()),
            OpCode::Not => !of(n.a),
            OpCode::And | OpCode::Or => {
                let and = n.op == OpCode::And;
                let mut all = true;
                self.members(e, and, |x, p| {
                    all = of(x) == p;
                    all
                });
                all == and
            }
            OpCode::Select => of(if of(n.a) { n.b } else { n.c }),
            OpCode::Eq => of(n.a) == of(n.b),
            OpCode::Ne | OpCode::Xor => of(n.a) != of(n.b),
            _ => false,
        }
    }

    pub(super) fn is_settled(&self) -> bool {
        self.agenda.next == self.agenda.duties.len()
    }

    /// The next literal to decide.
    pub(super) fn next_duty(&mut self) -> Step {
        let trail = self.trail_length();
        self.agenda.begin(trail);
        while let Some(&duty) = self.agenda.duties.get(self.agenda.next) {
            match self.perform(duty) {
                None => self.agenda.next += 1,
                Some(step) => return step,
            }
        }
        Step::Enough
    }

    /// Settles a duty, perhaps by adding others, or says what is missing.
    fn perform(&mut self, duty: Duty) -> Option<Step> {
        match duty {
            Duty::Formula(e, want) => return self.justify(e, want),
            Duty::Term(t) => {
                if let Some(d) = self.definitions.get(&t) {
                    for e in d {
                        self.agenda.add(Duty::Formula(e.index(), Some(true)));
                    }
                }
                let term = self.store.get(t);
                // As an argument a truth value has to be one.
                if term.sort == Sort::Bool
                    && let Some(e) = self.store.known_expr(t)
                {
                    self.agenda.add(Duty::Formula(e.index(), None));
                }
                match term.op {
                    Op::Word(_) | Op::Forall(_) => {}
                    Op::If(c) => {
                        self.agenda.add(Duty::Formula(c.index(), None));
                        self.agenda.add(Duty::Arm(t));
                    }
                    _ => {
                        for &a in &term.args {
                            self.agenda.add(Duty::Term(a));
                        }
                    }
                }
            }
            Duty::Arm(t) => {
                let term = self.store.get(t);
                let Op::If(c) = term.op else {
                    unreachable!("a conditional term")
                };
                let Some(v) = self.known(c.index(), LOOK) else {
                    return Some(Step::Lost);
                };
                self.agenda.add(Duty::Term(term.args[usize::from(!v)]));
            }
            Duty::Lemma(i) => {
                let mut held = None;
                let mut open = None;
                for &(l, e) in &self.lemmas[i as usize] {
                    match self.value(l) {
                        Some(true) if e.is_none() => return None,
                        Some(true) => held = held.or(e),
                        Some(false) => {}
                        None if e.is_some_and(|e| self.likely(e)) => open = Some((l, e)),
                        None => open = open.or(Some((l, e))),
                    }
                }
                match (held, open) {
                    (Some(e), _) => self.agenda.add(Duty::Formula(e, Some(true))),
                    (None, Some((_, Some(e)))) => return Some(self.towards(e, true)),
                    (None, Some((l, None))) => return Some(Step::Decide(l)),
                    (None, None) => return Some(Step::Lost),
                }
            }
            Duty::Either(e) => {
                if self.known(e, LOOK).is_none() {
                    return Some(self.towards(e, true));
                }
                self.agenda.add(Duty::Formula(e, None));
            }
        }
        None
    }

    /// Goes from a formula to the parts that give it its value. Only parts whose value is
    /// known are followed, so nothing followed has to be reconsidered before a conflict.
    fn justify(&mut self, e: u32, want: Option<bool>) -> Option<Step> {
        let Some(v) = self.known(e, LOOK) else {
            let want = want.unwrap_or_else(|| self.likely(e));
            return Some(self.towards(e, want));
        };
        if want.is_some_and(|w| w != v) {
            return Some(Step::Lost);
        }
        if let Some(&leaf) = self.store.leaves.get(&e) {
            match leaf {
                Leaf::Term(t) => self.agenda.add(Duty::Term(t)),
                Leaf::Atom(a) => match self.store.atoms[a as usize].0 {
                    Atom::Below { row, .. } => {
                        for (t, _) in &self.store.rows[row as usize].terms {
                            self.agenda.add(Duty::Term(*t));
                        }
                    }
                    Atom::Same(x, y) => {
                        self.agenda.add(Duty::Term(x));
                        self.agenda.add(Duty::Term(y));
                    }
                    Atom::Test(_, x) | Atom::Truth(x) => self.agenda.add(Duty::Term(x)),
                },
            }
            return None;
        }
        let n = self.cx.node(e);
        match n.op {
            OpCode::Const | OpCode::Sym => {}
            OpCode::Not => self.agenda.add(Duty::Formula(n.a, Some(!v))),
            OpCode::And | OpCode::Or => {
                let and = n.op == OpCode::And;
                let mut found = Vec::new();
                if v == and {
                    self.members(e, and, |x, p| {
                        found.push((x, p));
                        true
                    });
                } else {
                    // One member with the value will do.
                    self.members(e, and, |x, p| {
                        if self.known(x, LOOK) == Some(!p) {
                            found.push((x, !p));
                        }
                        found.is_empty()
                    });
                    if found.is_empty() {
                        return Some(self.towards(e, v));
                    }
                }
                for (x, p) in found {
                    self.agenda.add(Duty::Formula(x, Some(p)));
                }
            }
            OpCode::Select => {
                let Some(c) = self.known(n.a, LOOK) else {
                    return Some(self.towards(e, v));
                };
                self.agenda.add(Duty::Formula(n.a, Some(c)));
                self.agenda
                    .add(Duty::Formula(if c { n.b } else { n.c }, Some(v)));
            }
            OpCode::Eq | OpCode::Ne | OpCode::Xor => {
                let Some(x) = self.known(n.a, LOOK) else {
                    return Some(self.towards(e, v));
                };
                let same = (n.op == OpCode::Eq) == v;
                self.agenda.add(Duty::Formula(n.a, Some(x)));
                self.agenda.add(Duty::Formula(n.b, Some(x == same)));
            }
            _ => return Some(Step::Lost),
        }
        None
    }

    /// Finds an open literal below a formula, and the side of it that brings the formula
    /// closer to a value. Many a conjunction on the way has thousands of parts, most of them
    /// settled, so the way of the last time is kept with where it was in these.
    fn towards(&mut self, e: u32, want: bool) -> Step {
        let trail = self.trail_length();
        let mut path = std::mem::take(&mut self.agenda.path);
        let mut next = (e, want);
        let mut depth = 0;
        let step = loop {
            while self.cx.node(next.0).op == OpCode::Not {
                next = (self.cx.node(next.0).a, !next.1);
            }
            if path.get(depth).is_none_or(|p| p.of != next) {
                path.truncate(depth);
                path.push(Place::new(next, trail));
            }
            let p = &mut path[depth];
            depth += 1;
            let (e, want) = p.of;
            let n = self.cx.node(e);
            if n.op == OpCode::Sym {
                let l = self.known_literal(e).expect("a symbol has a variable");
                if self.value(l).is_some() {
                    break Step::Lost;
                }
                break Step::Decide(if want { l } else { !l });
            }
            let of = |x| self.known(x, LOOK);
            next = match n.op {
                OpCode::And | OpCode::Or if want == (n.op == OpCode::And) => {
                    // All of them are needed, so those before the first open one are done with.
                    if p.at.is_none() {
                        p.at = self.following(&mut p.rest, p.of, true);
                    }
                    while let Some((x, _)) = p.at
                        && of(x).is_some()
                    {
                        p.trail = trail;
                        p.at = (p.rest.pop())
                            .and_then(|next| self.following(&mut p.rest, next, false));
                    }
                    match p.at {
                        Some(next) => next,
                        None => break Step::Lost,
                    }
                }
                OpCode::And | OpCode::Or => {
                    let mut open = None;
                    self.members(e, !want, |x, p| {
                        if of(x).is_some() {
                            return true;
                        }
                        // One is enough: one that does for the numbers now, if there is one.
                        let good = self.likely(x) != p;
                        if good || open.is_none() {
                            open = Some((x, !p));
                        }
                        !good
                    });
                    match open {
                        Some(next) => next,
                        None => break Step::Lost,
                    }
                }
                OpCode::Select => match of(n.a) {
                    None => (n.a, self.likely(n.a)),
                    Some(c) => (if c { n.b } else { n.c }, want),
                },
                OpCode::Eq | OpCode::Ne | OpCode::Xor => {
                    let same = (n.op == OpCode::Eq) == want;
                    match (of(n.a), of(n.b)) {
                        (None, Some(y)) => (n.a, y == same),
                        (Some(x), None) => (n.b, x == same),
                        (None, None) => (n.a, self.likely(n.a)),
                        _ => break Step::Lost,
                    }
                }
                _ => break Step::Lost,
            };
        };
        self.agenda.path = path;
        step
    }

    /// The first member of a conjunction or denied disjunction below a formula, or the formula
    /// if it is none. What comes after it goes to `rest`.
    fn following(
        &self,
        rest: &mut Vec<(u32, bool)>,
        (mut e, mut p): (u32, bool),
        mut whole: bool,
    ) -> Option<(u32, bool)> {
        loop {
            let n = self.cx.node(e);
            let inner = match n.op {
                OpCode::Not => {
                    (e, p) = (n.a, !p);
                    whole = false;
                    continue;
                }
                OpCode::And => p,
                OpCode::Or => !p,
                _ => false,
            };
            if !inner || !whole && self.known_literal(e).is_some() {
                return Some((e, p));
            }
            whole = false;
            rest.push((n.b, p));
            e = n.a;
        }
    }

    /// The terms and atoms the finished agenda went through.
    pub(super) fn settled(&self) -> Relevant {
        let mut out = Relevant::default();
        for duty in &self.agenda.duties {
            match *duty {
                Duty::Term(t) => out.terms.push(t),
                Duty::Formula(e, _) => {
                    if let Some(&Leaf::Atom(a)) = self.store.leaves.get(&e)
                        && let Some(l) = self.known_literal(e)
                    {
                        out.atoms.push((a, self.value(l) == Some(true)));
                    }
                }
                _ => {}
            }
        }
        out
    }

    /// Whether every formula here is about atoms alone. Circuits of words need all their bits.
    pub(super) fn is_logical(&self, e: u32) -> bool {
        let n = self.cx.node(e);
        let leaf = match self.store.leaves.get(&e) {
            Some(&Leaf::Term(_)) => false,
            Some(&Leaf::Atom(_)) => true,
            None => false,
        };
        leaf || self.cx.wid(e) == 1
            && matches!(
                n.op,
                OpCode::Const
                    | OpCode::Sym
                    | OpCode::Not
                    | OpCode::And
                    | OpCode::Or
                    | OpCode::Select
            )
            || matches!(n.op, OpCode::Eq | OpCode::Ne | OpCode::Xor) && self.cx.wid(n.a) == 1
    }
}
