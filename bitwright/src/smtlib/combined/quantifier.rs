//! Quantified formulas, prepared for being instantiated.
//!
//! To the search one is a Boolean term of its own. What it means comes from lemmas: if it
//! holds, so does its body for any terms, and if not, the body fails for some witnesses.
//! Here a body is split into clauses, each of them rid of variables an equation determines
//! and joined with quantifiers inside it, and the terms to look for are chosen that tell
//! which values are of interest ([`Trigger`]).

use super::big::Rat;
use super::engine::{FIRST, SELECT, symbol_of};
use super::graph::Symbol;
use super::model::Model;
use super::read::Parts;
use super::simplify::{Definitions, Item, Rewriter, code, parts_of};
use super::terms::{Atom, Id, Leaf, Op, Quantifier, Sort};
use crate::expr::OpCode;
use crate::hash::{IdMap, IdSet};
use crate::{BinOp, Error, Expr, UnOp};

/// Clauses one body is split into.
const PARTS: usize = 256;
/// Elements of a sort listed one by one.
const ELEMENTS: u32 = 1 << 12;
/// Patterns chosen for a clause, each of which finds values for all variables.
const TRIGGERS: usize = 6;

/// A step of looking for terms. Registers hold values found so far.
#[derive(Clone, Debug)]
pub(super) enum Look {
    /// Any application of the symbol to a first argument of the sort. The arguments go to the
    /// registers from `out`.
    Any { symbol: Symbol, on: Sort, out: u16 },
    /// One with the value in a register.
    With {
        symbol: Symbol,
        on: Sort,
        value: u16,
        out: u16,
    },
    /// The variable has the value in a register.
    Bind { var: u16, value: u16 },
    /// A register has the value the variable has already.
    Same { var: u16, value: u16 },
    /// A register has the value of a term without variables.
    Fixed { term: Id, value: u16 },
    /// The variable is what makes a sum the value in a register: `value - sum` over `factor`.
    Solve {
        var: u16,
        value: u16,
        factor: Rat,
        sum: Box<[(Known, Rat)]>,
        constant: Rat,
    },
}

/// A term of a sum whose value is known when it is needed.
#[derive(Clone, Copy, Debug)]
pub(super) enum Known {
    Var(u16),
    Term(Id),
}

/// Terms to look for that determine every variable of a clause.
#[derive(Clone, Debug)]
pub(super) struct Trigger {
    pub(super) steps: Vec<Look>,
    pub(super) registers: u16,
}

/// A term or expression of a clause, with where its parts are among the others.
#[derive(Clone, Copy, Debug)]
pub(super) struct Node {
    pub(super) item: Item,
    pub(super) symbol: Symbol,
    pub(super) first: u32,
    pub(super) count: u32,
}

/// A clause that holds for all values of its variables.
pub(super) struct Part {
    pub(super) vars: Box<[Id]>,
    /// One of these holds.
    pub(super) any: Vec<Expr>,
    pub(super) triggers: Vec<Trigger>,
    /// The variables, then what has none in it, then the rest, parts first.
    pub(super) nodes: Vec<Node>,
    pub(super) parts: Vec<u32>,
    /// Where the rest starts.
    pub(super) open: u32,
    /// The nodes of `any`.
    pub(super) roots: Vec<u32>,
    /// Everything with a variable in it.
    pub(super) items: IdSet<u64>,
}

/// A quantified formula with its arguments put in.
pub(super) struct Closure {
    pub(super) vars: Box<[Id]>,
    pub(super) body: Expr,
    pub(super) parts: Vec<Part>,
}

/// A clause on its way to be one.
pub(super) struct Draft {
    pub(super) vars: Vec<Id>,
    pub(super) body: Expr,
    pub(super) patterns: Vec<Box<[Id]>>,
}

/// Everything below the roots, parts first.
pub(super) fn reach(p: &Parts<'_>, roots: impl IntoIterator<Item = Item>) -> Vec<Item> {
    let mut out = Vec::new();
    let mut seen: IdSet<u64> = IdSet::default();
    let mut stack: Vec<(Item, bool)> = roots.into_iter().map(|i| (i, false)).collect();
    stack.reverse();
    let mut parts = Vec::new();
    while let Some((i, ready)) = stack.pop() {
        if ready {
            out.push(i);
            continue;
        }
        if !seen.insert(code(i)) {
            continue;
        }
        stack.push((i, true));
        parts.clear();
        parts_of(p.cx, p.t.store, i, &mut parts);
        stack.extend(parts.iter().rev().map(|&i| (i, false)));
    }
    out
}

impl Parts<'_> {
    /// The formula that `body` holds for all values of the variables.
    pub(super) fn forall(
        &mut self,
        vars: &[Id],
        body: Expr,
        patterns: Vec<Box<[Id]>>,
    ) -> Result<Expr, Error> {
        let mut used = Vec::new();
        let mut mentions = Vec::new();
        let in_body = Some(Item::Expr(body.index()));
        let in_patterns = patterns.iter().flatten().map(|&t| Item::Term(t));
        let (mut functions, mut depth): (IdSet<u32>, u32) = (IdSet::default(), 0);
        for i in reach(self, in_body.into_iter().chain(in_patterns)) {
            match i {
                Item::Term(t) => match self.t.store.get(t).op {
                    Op::Bound(_) if vars.contains(&t) => used.push(t),
                    Op::Bound(_) | Op::Variable(_) | Op::Witness(_) => mentions.push(t),
                    Op::Apply(f) => {
                        functions.insert(f);
                    }
                    Op::Forall(q) => {
                        let q = &self.t.store.quantifiers[q as usize];
                        functions.extend(&q.functions);
                        depth = depth.max(q.depth);
                    }
                    _ => {}
                },
                Item::Expr(e) => {
                    let symbol = self.cx.node(e).op == OpCode::Sym;
                    if symbol && !self.t.store.leaves.contains_key(&e) {
                        let e = self.cx.handle(e);
                        let w = self.cx.width(e)?;
                        let one = w == crate::Width::W1;
                        let sort = if one { Sort::Bool } else { Sort::Word(w) };
                        mentions.push(self.t.store.word(e, sort));
                    }
                }
            }
        }
        if used.is_empty() || self.cx.as_const(body)?.is_some() {
            // (Every sort has a value.)
            return Ok(body);
        }
        // In the order the script binds them.
        let vars = vars.iter().copied().filter(|v| used.contains(v)).collect();
        let store = &mut *self.t.store;
        let q = store.quantifiers.len() as u32;
        let term = store.add(Op::Forall(q), &mentions, Sort::Bool);
        store.quantifiers.push(Quantifier {
            vars,
            body,
            mentions: mentions.into(),
            patterns,
            functions: functions.into_iter().collect(),
            depth: depth + 1,
        });
        store.expr(self.cx, term)
    }

    /// The variables and body of a quantified term with its arguments put in.
    pub(super) fn body_of(&mut self, t: Id) -> Result<(Vec<Id>, Expr), Error> {
        let draft = self.opened(t, &[])?;
        Ok((draft.vars, draft.body))
    }

    /// That a term is one of the elements its sort has in a model, if that needs saying.
    pub(super) fn among(&mut self, t: Id, model: &Model) -> Result<Option<Expr>, Error> {
        let sort = self.t.store.sort(t);
        if !matches!(sort, Sort::Free(_)) {
            if self.t.sorts.has_free(sort) {
                return Err(Error::Unsupported("values made of unknown elements".into()));
            }
            return Ok(None);
        }
        // Arrays with such an index are taken to have cells no element names, so there are more
        // than those of the model. What it says of functions and arrays elsewhere holds for them.
        let mut indices = self.t.sorts.arrays.iter().map(|a| a.0);
        if indices.any(|i| self.t.sorts.has_free(i)) {
            return Ok(None);
        }
        let count = model.elements(sort);
        if count > ELEMENTS {
            return Err(Error::Unsupported("a sort of this many elements".into()));
        }
        let mut any = self.cx.bool(false)?;
        for k in 0..count {
            let k = self.t.store.add(Op::Abstract(k), &[], sort);
            let e = self.t.store.same(self.cx, t, k)?;
            any = self.cx.bin(BinOp::Or, any, e)?;
        }
        Ok(Some(any))
    }

    pub(super) fn again(&mut self) -> Parts<'_> {
        Parts {
            cx: self.cx,
            t: super::read::Terms {
                store: self.t.store,
                sorts: self.t.sorts,
            },
        }
    }

    /// The body and patterns of a quantified term with its arguments put in, and variables
    /// none of `taken` is among.
    pub(super) fn opened(&mut self, t: Id, taken: &[Id]) -> Result<Draft, Error> {
        let term = self.t.store.get(t);
        let Op::Forall(q) = term.op else {
            unreachable!("a quantified formula")
        };
        let args = term.args.clone();
        let quantifier = &self.t.store.quantifiers[q as usize];
        let (body, patterns) = (quantifier.body, quantifier.patterns.clone());
        let mut vars = quantifier.vars.to_vec();
        let mut pairs: Vec<(Id, Id)> = (quantifier.mentions.iter().copied())
            .zip(args.iter().copied())
            .filter(|(x, new)| x != new)
            .collect();
        for v in &mut vars {
            if taken.contains(v) {
                let new = self.t.store.bound(self.t.store.sort(*v));
                pairs.push((*v, new));
                *v = new;
            }
        }
        let mut draft = Draft {
            vars,
            body,
            patterns,
        };
        if !pairs.is_empty() {
            self.replace(&mut draft, &pairs)?;
        }
        Ok(draft)
    }

    fn replace(&mut self, draft: &mut Draft, pairs: &[(Id, Id)]) -> Result<(), Error> {
        let none = Definitions::default();
        let mut r = Rewriter::substitution(self.again(), &none, None, pairs)?;
        draft.body = r.expr(draft.body)?;
        for t in draft.patterns.iter_mut().flat_map(|p| p.iter_mut()) {
            *t = r.term(*t)?;
        }
        Ok(())
    }

    /// Prepares a quantified term.
    pub(super) fn closure(&mut self, t: Id) -> Result<Closure, Error> {
        let whole = self.opened(t, &[])?;
        let (vars, body) = (whole.vars.clone().into(), whole.body);
        let mut parts = Vec::new();
        let mut todo = vec![whole];
        while let Some(mut draft) = todo.pop() {
            let crowded = parts.len() + todo.len() >= PARTS;
            if !crowded && let Some((a, b)) = self.conjunction(draft.body)? {
                for body in [b, a] {
                    todo.push(Draft {
                        vars: draft.vars.clone(),
                        body,
                        patterns: draft.patterns.clone(),
                    });
                }
                continue;
            }
            if let Some(v) = self.cx.as_const(draft.body)?
                && !v.is_zero()
            {
                continue;
            }
            let any = self.disjuncts(draft.body)?;
            if let Some((x, value)) = self.determined(&any, &draft.vars)? {
                draft.vars.retain(|&v| v != x);
                self.replace(&mut draft, &[(x, value)])?;
                todo.push(draft);
                continue;
            }
            if draft.patterns.is_empty()
                && let Some((k, t)) = self.inner(&any)
            {
                let inner = self.opened(t, &draft.vars)?;
                let mut body = inner.body;
                for (i, &e) in any.iter().enumerate() {
                    if i != k {
                        body = self.cx.bin(BinOp::Or, body, e)?;
                    }
                }
                draft.vars.extend(inner.vars);
                draft.body = body;
                // Patterns of the inner one count if they know of the outer variables too.
                let all = |p: &Parts<'_>, pattern: &[Id]| {
                    let found = reach(p, pattern.iter().map(|&t| Item::Term(t)));
                    draft.vars.iter().all(|&v| found.contains(&Item::Term(v)))
                };
                draft.patterns = inner.patterns;
                let good = draft.patterns.iter().all(|pattern| all(self, pattern));
                if !good {
                    draft.patterns.clear();
                }
                todo.push(draft);
                continue;
            }
            parts.push(self.part(draft, any));
        }
        Ok(Closure { vars, body, parts })
    }

    /// The two formulas this one says hold.
    pub(super) fn conjunction(&mut self, e: Expr) -> Result<Option<(Expr, Expr)>, Error> {
        let (atom, positive) = self.literal(e);
        let n = self.cx.node(atom.index());
        let (a, b) = (self.cx.handle(n.a), self.cx.handle(n.b));
        Ok(match n.op {
            OpCode::And if positive && !self.t.store.sides.contains_key(&atom.index()) => {
                Some((a, b))
            }
            OpCode::Or if !positive => Some((self.cx.un(UnOp::Not, a)?, self.cx.un(UnOp::Not, b)?)),
            _ => None,
        })
    }

    fn disjuncts(&mut self, e: Expr) -> Result<Vec<Expr>, Error> {
        let mut out = Vec::new();
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            let (atom, positive) = self.literal(e);
            let n = self.cx.node(atom.index());
            let (a, b) = (self.cx.handle(n.a), self.cx.handle(n.b));
            match n.op {
                OpCode::Or if positive => stack.extend([b, a]),
                OpCode::And if !positive && !self.t.store.sides.contains_key(&atom.index()) => {
                    let (a, b) = (self.cx.un(UnOp::Not, a)?, self.cx.un(UnOp::Not, b)?);
                    stack.extend([b, a]);
                }
                _ if self.cx.as_const(e)?.is_some_and(|v| v.is_zero()) => {}
                _ => out.push(e),
            }
        }
        Ok(out)
    }

    /// A variable that one of the disjuncts leaves a single value of interest: elsewhere the
    /// disjunct holds.
    fn determined(&mut self, any: &[Expr], vars: &[Id]) -> Result<Option<(Id, Id)>, Error> {
        for &e in any {
            let (atom, positive) = self.literal(e);
            // A Boolean variable by itself.
            if let Some(&Leaf::Atom(a)) = self.t.store.leaves.get(&atom.index())
                && let Atom::Truth(t) = self.t.store.atoms[a as usize].0
                && vars.contains(&t)
            {
                let other = self.cx.bool(!positive)?;
                return Ok(Some((t, self.t.store.word(other, Sort::Bool))));
            }
            if positive {
                continue;
            }
            let i = atom.index();
            let sides = match self.t.store.leaves.get(&i) {
                Some(&Leaf::Atom(a)) => match self.t.store.atoms[a as usize].0 {
                    Atom::Same(x, y) => Some((x, y)),
                    _ => None,
                },
                _ => self.t.store.sides.get(&i).copied(),
            };
            let found = match sides {
                Some((x, y)) if self.t.store.sort(x).is_number() => {
                    self.solutions(x, y, |_, t| vars.contains(&t))
                }
                Some((x, y)) => vec![(x, y), (y, x)],
                None => self.words(i)?,
            };
            for (x, value) in found {
                if vars.contains(&x)
                    && !reach(self, [Item::Term(value)]).contains(&Item::Term(x))
                    && self.t.store.sort(x) == self.t.store.sort(value)
                {
                    return Ok(Some((x, value)));
                }
            }
        }
        Ok(None)
    }

    /// The sides of an equality of words that stand for terms, with the others.
    pub(super) fn words(&mut self, e: u32) -> Result<Vec<(Id, Id)>, Error> {
        let n = self.cx.node(e);
        let mut out = Vec::new();
        if n.op == OpCode::Eq {
            for (x, y) in [(n.a, n.b), (n.b, n.a)] {
                if let Some(&Leaf::Term(t)) = self.t.store.leaves.get(&x) {
                    let sort = self.t.store.sort(t);
                    // (Floats are equal here if their bits are, which NaNs need not have.)
                    if !matches!(sort, Sort::Float(_)) {
                        out.push((t, self.t.store.word(self.cx.handle(y), sort)));
                    }
                }
            }
        }
        Ok(out)
    }

    /// A disjunct that is a quantified formula itself.
    fn inner(&self, any: &[Expr]) -> Option<(usize, Id)> {
        any.iter().enumerate().find_map(|(i, e)| {
            let Some(&Leaf::Atom(a)) = self.t.store.leaves.get(&e.index()) else {
                return None;
            };
            match self.t.store.atoms[a as usize].0 {
                Atom::Truth(t) if matches!(self.t.store.get(t).op, Op::Forall(_)) => Some((i, t)),
                _ => None,
            }
        })
    }

    fn part(&mut self, draft: Draft, any: Vec<Expr>) -> Part {
        let all = reach(self, any.iter().map(|e| Item::Expr(e.index())));
        let mut open: IdSet<u64> = IdSet::default();
        let mut vars = Vec::new();
        let mut parts = Vec::new();
        for &i in &all {
            parts.clear();
            parts_of(self.cx, self.t.store, i, &mut parts);
            if let Item::Term(t) = i
                && draft.vars.contains(&t)
            {
                vars.push(t);
                open.insert(code(i));
            } else if parts.iter().any(|&p| open.contains(&code(p))) {
                open.insert(code(i));
            }
        }
        // Variables only a pattern mentions are found by it, and make no difference.
        vars.sort_by_key(|v| draft.vars.iter().position(|x| x == v));
        let mut place: IdMap<u64, u32> = IdMap::default();
        let mut nodes = Vec::new();
        let mut operands = Vec::new();
        let leaf = |item| Node {
            item,
            symbol: Symbol::Leaf,
            first: 0,
            count: 0,
        };
        for &v in &vars {
            place.insert(code(Item::Term(v)), nodes.len() as u32);
            nodes.push(leaf(Item::Term(v)));
        }
        let rest: Vec<Item> = (all.iter().copied())
            .filter(|&i| open.contains(&code(i)) && !place.contains_key(&code(i)))
            .collect();
        let roots = any.iter().map(|e| Item::Expr(e.index()));
        for i in rest.iter().copied().chain(roots.clone()) {
            parts.clear();
            if open.contains(&code(i)) {
                parts_of(self.cx, self.t.store, i, &mut parts);
            } else {
                parts.push(i);
            }
            for &p in &parts {
                if !open.contains(&code(p)) && !place.contains_key(&code(p)) {
                    place.insert(code(p), nodes.len() as u32);
                    nodes.push(leaf(p));
                }
            }
        }
        let start = nodes.len() as u32;
        for i in rest {
            parts.clear();
            parts_of(self.cx, self.t.store, i, &mut parts);
            let first = operands.len() as u32;
            operands.extend(parts.iter().map(|p| place[&code(*p)]));
            let symbol = match i {
                Item::Term(t) => symbol_of(self.t.store, t).unwrap_or(Symbol::Leaf),
                Item::Expr(_) => Symbol::Leaf,
            };
            place.insert(code(i), nodes.len() as u32);
            nodes.push(Node {
                item: i,
                symbol,
                first,
                count: parts.len() as u32,
            });
        }
        let roots = roots.map(|i| place[&code(i)]).collect();
        let mut triggers: Vec<Trigger> = (draft.patterns.iter())
            .filter_map(|p| self.trigger(p, &vars, &draft.vars))
            .filter(|(_, found)| found.iter().all(|&f| f))
            .map(|(t, _)| t)
            .collect();
        if triggers.is_empty() {
            // What an operator gives where it is partial is a function too, but one that few
            // terms are about.
            let partial: Vec<Symbol> = (0..)
                .zip(&self.t.store.functions)
                .filter(|(_, f)| !f.declared)
                .map(|(i, _)| Symbol::Function(FIRST + i))
                .collect();
            triggers = self.chosen(&vars, &nodes, |s| good(s) && !partial.contains(&s));
        }
        // Arithmetic is everywhere, and tells less than functions do.
        if triggers.is_empty() {
            triggers = self.chosen(&vars, &nodes, |s| {
                good(s) || matches!(s, Symbol::Times | Symbol::Over)
            });
        }
        Part {
            vars: vars.into(),
            any,
            triggers,
            nodes,
            parts: operands,
            open: start,
            roots,
            items: open,
        }
    }

    /// Terms of a clause to look for, among those with a `good` symbol.
    fn chosen(
        &mut self,
        vars: &[Id],
        nodes: &[Node],
        good: impl Fn(Symbol) -> bool,
    ) -> Vec<Trigger> {
        // Terms a quantifier inside has of its own variables are of no use here.
        let mut all: Vec<Id> = Vec::new();
        for n in nodes {
            let Item::Term(t) = n.item else { continue };
            if symbol_of(self.t.store, t).is_some_and(&good) {
                all.push(t);
            }
            if let Op::Forall(q) = self.t.store.get(t).op
                && self.t.store.get(t).args == self.t.store.quantifiers[q as usize].mentions
            {
                let body = self.t.store.quantifiers[q as usize].body;
                let mut outside: IdSet<u64> = IdSet::default();
                let mut parts = Vec::new();
                for i in reach(self, [Item::Expr(body.index())]) {
                    parts.clear();
                    parts_of(self.cx, self.t.store, i, &mut parts);
                    let foreign = |p: &Item| match *p {
                        Item::Term(v) if matches!(self.t.store.get(v).op, Op::Bound(_)) => {
                            !vars.contains(&v)
                        }
                        p => outside.contains(&code(p)),
                    };
                    if parts.iter().any(foreign) || foreign(&i) {
                        outside.insert(code(i));
                    } else if let Item::Term(t) = i
                        && symbol_of(self.t.store, t).is_some_and(&good)
                        && !all.contains(&t)
                    {
                        all.push(t);
                    }
                }
            }
        }
        let mut found: Vec<(Id, Trigger, Vec<bool>)> = Vec::new();
        for t in all {
            if let Some((trigger, covers)) = self.trigger(&[t], vars, vars)
                && covers.contains(&true)
            {
                found.push((t, trigger, covers));
            }
        }
        let whole: Vec<&(Id, Trigger, Vec<bool>)> =
            found.iter().filter(|f| f.2.iter().all(|&c| c)).collect();
        if !whole.is_empty() {
            // A term says no more than one inside it that finds the same variables.
            let inner = |f: &&&(Id, Trigger, Vec<bool>)| {
                let below = reach(self, [Item::Term(f.0)]);
                !(whole.iter()).any(|g| g.0 != f.0 && below.contains(&Item::Term(g.0)))
            };
            return (whole.iter().filter(inner))
                .take(TRIGGERS)
                .map(|f| f.1.clone())
                .collect();
        }
        // Several terms together, first those that find the most.
        let mut left: Vec<bool> = vec![true; vars.len()];
        let mut list = Vec::new();
        while left.contains(&true) {
            let gain = |f: &&(Id, Trigger, Vec<bool>)| {
                (f.2.iter().zip(&left).filter(|&(&c, &l)| c && l)).count()
            };
            let best = found.iter().rev().max_by_key(gain);
            let Some(best) = best.filter(|f| gain(f) > 0) else {
                return Vec::new();
            };
            for (l, c) in left.iter_mut().zip(&best.2) {
                *l &= !c;
            }
            list.push(best.0);
        }
        let trigger = self.trigger(&list, vars, vars);
        trigger.map(|(t, _)| t).into_iter().collect()
    }

    /// How to look for terms like these, all at once, and which of `vars` that determines.
    /// `bound` has all variables that may occur.
    fn trigger(&self, list: &[Id], vars: &[Id], bound: &[Id]) -> Option<(Trigger, Vec<bool>)> {
        let store = &*self.t.store;
        // Variables the clause itself does not mention get places after the others.
        let mut names = vars.to_vec();
        names.extend(bound.iter().filter(|v| !vars.contains(v)));
        let mut known = vec![false; names.len()];
        let mut steps = Vec::new();
        let mut registers = 0u16;
        let mut sums: Vec<(Id, u16)> = Vec::new();
        for &t in list {
            let symbol = symbol_of(store, t)?;
            if matches!(symbol, Symbol::Leaf | Symbol::Value) {
                return None;
            }
            let mut stack = vec![(t, symbol, None)];
            while let Some((t, symbol, value)) = stack.pop() {
                let args = &store.get(t).args;
                let out = registers;
                registers = registers.checked_add(args.len().try_into().ok()?)?;
                let on = store.sort(*args.first()?).as_argument();
                steps.push(match value {
                    None => Look::Any { symbol, on, out },
                    Some(value) => Look::With {
                        symbol,
                        on,
                        value,
                        out,
                    },
                });
                for (value, &a) in (out..).zip(args.iter()) {
                    if let Some(var) = names.iter().position(|&v| v == a) {
                        let bind = !std::mem::replace(&mut known[var], true);
                        let var = var as u16;
                        steps.push(if bind {
                            Look::Bind { var, value }
                        } else {
                            Look::Same { var, value }
                        });
                        continue;
                    }
                    let has = |p: &[Item]| {
                        p.iter()
                            .any(|i| matches!(i, Item::Term(v) if names.contains(v)))
                    };
                    if !has(&reach(self, [Item::Term(a)])) {
                        steps.push(Look::Fixed { term: a, value });
                    } else if let Some(s) = symbol_of(store, a) {
                        stack.push((a, s, Some(value)));
                    } else {
                        sums.push((a, value));
                    }
                }
            }
        }
        // What else is in there is a sum that gives its last unknown, or no help.
        while let Some(k) = sums.iter().position(|&(t, _)| {
            let (parts, _) = store.parts(t);
            let unknown = |v: &Id| names.iter().position(|n| n == v).is_none_or(|i| !known[i]);
            let open: Vec<&(Id, Rat)> = (parts.iter())
                .filter(|(v, _)| unknown(v) && !self.closed(*v, &names))
                .collect();
            matches!(*open, [(v, k)] if names.contains(v)
                && (store.sort(*v) == Sort::Real || k.is_one() || k.neg().is_one()))
        }) {
            let (t, value) = sums.swap_remove(k);
            let (parts, constant) = store.parts(t);
            let mut target = None;
            let mut sum = Vec::with_capacity(parts.len() - 1);
            for (v, k) in parts {
                match names.iter().position(|&n| n == v) {
                    Some(i) if !known[i] => target = Some((i, k)),
                    Some(i) => sum.push((Known::Var(i as u16), k)),
                    None => sum.push((Known::Term(v), k)),
                }
            }
            let (var, factor) = target.expect("one unknown");
            known[var] = true;
            steps.push(Look::Solve {
                var: var as u16,
                value,
                factor,
                sum: sum.into(),
                constant,
            });
        }
        known.truncate(vars.len());
        Some((Trigger { steps, registers }, known))
    }

    fn closed(&self, t: Id, names: &[Id]) -> bool {
        !(reach(self, [Item::Term(t)]).iter())
            .any(|i| matches!(i, Item::Term(v) if names.contains(v)))
    }

    /// The disjuncts of a clause for these values of its variables.
    pub(super) fn instance(&mut self, part: &Part, values: &[Id]) -> Result<Vec<Expr>, Error> {
        let none = Definitions::default();
        let pairs: Vec<(Id, Id)> = (part.vars.iter().copied())
            .zip(values.iter().copied())
            .collect();
        let mut r = Rewriter::substitution(self.again(), &none, Some(&part.items), &pairs)?;
        let new: Vec<Expr> = part
            .any
            .iter()
            .map(|&e| r.expr(e))
            .collect::<Result<_, _>>()?;
        #[cfg(debug_assertions)]
        for i in reach(self, new.iter().map(|e| Item::Expr(e.index()))) {
            let Item::Term(t) = i else { continue };
            let left = part.vars.contains(&t) && values.iter().all(|&v| self.closed(v, &[t]));
            assert!(!left, "a variable left in an instance");
        }
        Ok(new)
    }

    /// The whole body for these values of all variables.
    pub(super) fn body_at(&mut self, closure: &Closure, values: &[Id]) -> Result<Expr, Error> {
        let none = Definitions::default();
        let pairs: Vec<(Id, Id)> = (closure.vars.iter().copied())
            .zip(values.iter().copied())
            .collect();
        Rewriter::substitution(self.again(), &none, None, &pairs)?.expr(closure.body)
    }
}

/// Symbols worth looking for by themselves.
fn good(s: Symbol) -> bool {
    match s {
        Symbol::Function(_) => s == SELECT || s != super::engine::STORE,
        Symbol::Field(..) => true,
        _ => false,
    }
}
