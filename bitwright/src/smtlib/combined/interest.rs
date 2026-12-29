//! Which values of a variable are of interest. A clause that has `f(x)` in it may fail at any
//! argument that `f` is given somewhere, and where another clause has `f(y)` and `g(y)`, also
//! at those of `g`. Numbers next to the bounds of a variable matter too. If a clause fails in a
//! model it often does for some of these, which is found by trying them, and their terms make
//! better instances than any value another search would come up with.

use super::Stop;
use super::big::Rat;
use super::engine::{Engine, Relevant};
use super::model::{Evaluator, Model, Value};
use super::quantifier::Part;
use super::simplify::Item;
use super::terms::{Atom, Id, Leaf, Op, Sort};
use crate::hash::IdSet;
use std::collections::{HashMap, HashSet};

/// Values tried for the variables of a clause.
const TUPLES: usize = 1 << 11;
/// Of these, for one variable.
const VALUES: usize = 1 << 8;
/// How many that a clause fails for are kept.
const KEPT: usize = 4;
/// So many instances may have led to a term. Those of instances for terms of interest are of
/// interest again, and that need not end.
const OLD: u32 = 2;

/// A place in a function application, or a variable of a clause.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Slot {
    /// An argument of a function, or of what looks into an array.
    Argument(Option<u32>, u32),
    Variable(Id, u32, u32),
}

/// Slots that share their values.
#[derive(Default)]
pub(super) struct Interest {
    index: HashMap<Slot, u32>,
    above: Vec<u32>,
    /// Terms without variables that a variable is compared to, by its slot.
    ends: Vec<(u32, Id)>,
    /// Formulas whose clauses are in here.
    known: IdSet<Id>,
    /// Some variable is an argument.
    applied: bool,
    /// They were tried the last time.
    tried: bool,
}

/// Values with a term each, by the slot that stands for all that share them, and their sort:
/// arrays of any sort share a slot, and integers are compared to reals.
pub(super) type Values = HashMap<(u32, Sort), Vec<(Value, Id)>>;

impl Interest {
    fn slot(&mut self, s: Slot) -> u32 {
        let next = self.above.len() as u32;
        let at = *self.index.entry(s).or_insert(next);
        if at == next {
            self.above.push(next);
        }
        at
    }

    /// Whether it is their turn. Terms make better instances than values, but only every other
    /// time: a clause can go on failing for terms of the instances before. Without functions
    /// there is little to know them by.
    pub(super) fn take_turn(&mut self) -> bool {
        self.tried = self.applied && !self.tried;
        self.tried
    }

    fn root(&self, mut i: u32) -> u32 {
        while self.above[i as usize] != i {
            i = self.above[i as usize];
        }
        i
    }

    fn join(&mut self, a: u32, b: u32) {
        let (a, b) = (self.root(a), self.root(b));
        self.above[a.max(b) as usize] = a.min(b);
    }
}

/// The function an operator is here, if it is one.
fn applied(op: &Op) -> Option<Option<u32>> {
    match op {
        Op::Apply(f) => Some(Some(*f)),
        Op::Select => Some(None),
        _ => None,
    }
}

impl Engine<'_, '_> {
    /// Adds what the clauses of these formulas say of their variables.
    pub(super) fn note_interest(&mut self, held: &[Id]) -> Result<(), Stop> {
        for &t in held {
            if !self.interest.known.insert(t) {
                continue;
            }
            let c = self.closure(t)?;
            for (k, part) in (0..).zip(&c.parts) {
                self.budget.charge(part.nodes.len())?;
                let place = |v: Id| part.vars.iter().position(|&x| x == v);
                for n in &part.nodes {
                    match n.item {
                        Item::Term(u) => {
                            let term = self.store.get(u);
                            let Some(f) = applied(&term.op) else { continue };
                            for (i, &a) in (0..).zip(&term.args) {
                                if let Some(v) = place(a) {
                                    let v = self.interest.slot(Slot::Variable(t, k, v as u32));
                                    let at = self.interest.slot(Slot::Argument(f, i));
                                    self.interest.join(v, at);
                                    self.interest.applied = true;
                                }
                            }
                        }
                        Item::Expr(e) => {
                            let Some(&Leaf::Atom(a)) = self.store.leaves.get(&e) else {
                                continue;
                            };
                            self.note_comparison(t, k, part, a)?;
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// A variable compared to others shares their values. What else it is compared to is one.
    fn note_comparison(&mut self, t: Id, k: u32, part: &Part, atom: u32) -> Result<(), Stop> {
        let row = match self.store.atoms[atom as usize].0 {
            Atom::Below { row, ref bound, .. } => {
                let terms = self.store.rows[row as usize].terms.to_vec();
                (terms, bound.clone())
            }
            Atom::Same(x, y) => {
                for (x, y) in [(x, y), (y, x)] {
                    let Some(v) = part.vars.iter().position(|&w| w == x) else {
                        continue;
                    };
                    let v = self.interest.slot(Slot::Variable(t, k, v as u32));
                    if let Some(w) = part.vars.iter().position(|&w| w == y) {
                        let w = self.interest.slot(Slot::Variable(t, k, w as u32));
                        self.interest.join(v, w);
                    } else if !part.items.contains(&super::simplify::code(Item::Term(y))) {
                        self.interest.ends.push((v, y));
                    }
                }
                return Ok(());
            }
            _ => return Ok(()),
        };
        let (terms, bound) = row;
        let mut vars = Vec::new();
        let mut rest = Vec::new();
        for (x, f) in terms {
            match part.vars.iter().position(|&v| v == x) {
                Some(v) if f.abs().is_one() => vars.push((v as u32, f)),
                _ if part.items.contains(&super::simplify::code(Item::Term(x))) => return Ok(()),
                _ => rest.push((x, f)),
            }
        }
        match &vars[..] {
            [(v, f)] => {
                // f * v + rest = bound
                for r in &mut rest {
                    r.1 = r.1.mul(f).neg();
                }
                let x = part.vars[*v as usize];
                let sort = self.store.sort(x);
                let whole = rest
                    .iter()
                    .all(|(t, k)| k.is_int() && self.store.sort(*t) == Sort::Int);
                if sort == Sort::Int && !(whole && bound.is_int()) {
                    return Ok(());
                }
                let v = self.interest.slot(Slot::Variable(t, k, *v));
                let steps: &[i64] = if sort == Sort::Int { &[0, 1, -1] } else { &[0] };
                for &step in steps {
                    let end = bound.mul(f).add(&Rat::from(step));
                    let end = self.store.sum(&rest, end, sort);
                    self.interest.ends.push((v, end));
                }
            }
            [(v, _), (w, _)] if rest.is_empty() => {
                let v = self.interest.slot(Slot::Variable(t, k, *v));
                let w = self.interest.slot(Slot::Variable(t, k, *w));
                self.interest.join(v, w);
            }
            _ => {}
        }
        Ok(())
    }

    /// The values of interest in a model, each with a term for it.
    pub(super) fn interesting(
        &mut self,
        relevant: &Relevant,
        model: &Model,
    ) -> Result<Values, Stop> {
        let mut out = Values::default();
        let mut seen: HashSet<((u32, Sort), Value)> = HashSet::new();
        self.budget.charge(relevant.terms.len())?;
        let store = &*self.store;
        let mut eval = Evaluator::new(self.cx, store, self.sorts, model);
        let mut add = |i: u32, t: Id| {
            let at = (self.interest.root(i), store.sort(t));
            if let Ok(v) = eval.term(t)
                && !matches!(v, Value::Real(_))
                && seen.insert((at, v.clone()))
            {
                out.entry(at).or_default().push((v, t));
            }
        };
        let mut terms: Vec<(u32, Id)> = (relevant.terms.iter())
            .filter(|&&t| applied(&self.store.get(t).op).is_some())
            .map(|&t| (self.age(t), t))
            .filter(|t| t.0 <= OLD)
            .collect();
        terms.sort_by_key(|t| t.0);
        for (_, t) in terms {
            let term = self.store.get(t);
            let Some(f) = applied(&term.op) else { continue };
            for (i, &a) in (0..).zip(&term.args) {
                if let Some(&at) = self.interest.index.get(&Slot::Argument(f, i)) {
                    add(at, a);
                }
            }
        }
        for &(v, t) in &self.interest.ends {
            add(v, t);
        }
        Ok(out)
    }

    /// Terms of interest for the variables of a clause that it fails for in the model.
    pub(super) fn failing(
        &mut self,
        (t, k): (Id, u32),
        part: &Part,
        values: &Values,
        model: &Model,
    ) -> Result<Vec<Vec<Id>>, Stop> {
        let mut lists: Vec<&[(Value, Id)]> = Vec::with_capacity(part.vars.len());
        let mut whole = 1usize;
        for v in 0..part.vars.len() as u32 {
            let slot = self.interest.index.get(&Slot::Variable(t, k, v));
            let sort = self.store.sort(part.vars[v as usize]);
            let list = slot.and_then(|&s| values.get(&(self.interest.root(s), sort)));
            let Some(list) = list else {
                return Ok(Vec::new());
            };
            let list = &list[..list.len().min(VALUES)];
            whole = whole.saturating_mul(list.len());
            lists.push(list);
        }
        let mut out = Vec::new();
        for mut i in 0..whole.min(TUPLES) {
            let (mut now, mut terms) = (Vec::new(), Vec::new());
            for list in &lists {
                let (v, t) = &list[i % list.len()];
                i /= list.len();
                now.push(v.clone());
                terms.push(*t);
            }
            self.budget.charge(part.nodes.len())?;
            let mut eval = Evaluator::new(self.cx, self.store, self.sorts, model);
            eval.assume(&part.vars, &now);
            if (part.any.iter()).all(|&e| eval.expr(e).is_ok_and(|v| v.is_zero())) {
                out.push(terms);
                if out.len() == KEPT {
                    break;
                }
            }
        }
        Ok(out)
    }
}
