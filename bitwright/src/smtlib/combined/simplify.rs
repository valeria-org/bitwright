//! Before a search: constants the assertions define are replaced by what they equal, and
//! everything is built again by the constructors that simplify. A model gives the
//! constants back.

use super::big::{Int, Rat};
use super::define::{Body, Functions};
use super::model::{Evaluator, Model};
use super::read::{Parts, number_of};
use super::rules::Rule;
use super::sorts::Sorts;
use super::terms::{Atom, Id, Leaf, Op, Sort, Store};
use crate::expr::OpCode;
use crate::fp::exact::Rational;
use crate::hash::{IdMap, IdSet};
use crate::{Context, Error, Expr, UnOp};

/// Rounds of substitution: what is known simplifies the rest, which can define more.
const PASSES: usize = 24;
/// Steps that looking for cyclic definitions may take in one pass.
const STEPS: usize = 1 << 24;
/// Terms that replacing functions may add in any case.
const ROOM: usize = 1 << 16;
/// Quantifiers inside one another that a model is put into.
const DEEP: u32 = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Item {
    Term(Id),
    Expr(u32),
}

/// What was replaced, in the order of the passes.
#[derive(Default)]
pub(super) struct Solved {
    passes: Vec<Pass>,
}

/// Constants and the values that replaced them, or functions.
#[derive(Default)]
struct Pass {
    terms: Vec<(Id, Id)>,
    words: Vec<(Expr, Expr)>,
    functions: IdMap<u32, Body>,
    /// Quantified terms that mention such functions, with what they became.
    quantified: Vec<(Id, Id)>,
}

impl Solved {
    pub(super) fn is_empty(&self) -> bool {
        self.passes.is_empty()
    }

    /// Adds what was replaced after this.
    pub(super) fn append(&mut self, more: Self) {
        self.passes.extend(more.passes);
    }

    /// Adds the replaced constants to a model of the rest.
    pub(super) fn complete(
        &self,
        cx: &Context,
        store: &Store,
        sorts: &Sorts,
        m: &mut Model,
    ) -> Result<(), Error> {
        for pass in self.passes.iter().rev() {
            let Pass { terms, words, .. } = pass;
            let mut constants = Vec::with_capacity(terms.len());
            let mut symbols = Vec::with_capacity(words.len());
            {
                let mut eval = Evaluator::new(cx, store, sorts, m);
                for &(x, value) in terms {
                    constants.push((x, eval.term(value)?));
                }
                for &(x, value) in words {
                    symbols.push((x, eval.expr(value)?));
                }
            }
            constants.into_iter().for_each(|(x, v)| m.set(x, v));
            symbols.into_iter().for_each(|(x, v)| m.set_word(x, v));
            m.define(&pass.functions);
            let mut known = Vec::with_capacity(pass.quantified.len());
            let mut eval = Evaluator::new(cx, store, sorts, m);
            for &(old, new) in &pass.quantified {
                match eval.formula(old, new) {
                    // (Of formulas that made no difference a model does not say everything.)
                    Err(Error::Unsupported(_)) => {}
                    truth => known.push(truth?),
                }
            }
            m.set_formulas(known);
        }
        Ok(())
    }
}

/// Definitions found in one pass.
#[derive(Default)]
pub(super) struct Definitions {
    terms: IdMap<Id, Id>,
    words: IdMap<u32, Expr>,
    /// Atoms with one truth value throughout.
    facts: IdMap<u32, bool>,
    functions: IdMap<u32, Body>,
    /// Terms there may be once all applications of functions are replaced.
    room: usize,
    /// Everything the accepted definitions mention.
    used: IdSet<u64>,
    steps: usize,
}

pub(super) fn code(i: Item) -> u64 {
    match i {
        Item::Term(t) => u64::from(t) << 1,
        Item::Expr(e) => u64::from(e) << 1 | 1,
    }
}

/// What a term or expression is made of directly.
pub(super) fn parts_of(cx: &Context, store: &Store, i: Item, out: &mut Vec<Item>) {
    match i {
        Item::Term(t) => {
            let term = store.get(t);
            out.extend(term.args.iter().map(|&a| Item::Term(a)));
            if let Op::Word(e) | Op::If(e) = term.op {
                out.push(Item::Expr(e.index()));
            }
        }
        Item::Expr(e) => match store.leaves.get(&e) {
            Some(&Leaf::Term(t)) => out.push(Item::Term(t)),
            Some(&Leaf::Atom(a)) => match &store.atoms[a as usize].0 {
                Atom::Below { row, .. } => {
                    let row = &store.rows[*row as usize];
                    out.extend(row.terms.iter().map(|t| Item::Term(t.0)));
                }
                Atom::Same(x, y) => out.extend([Item::Term(*x), Item::Term(*y)]),
                Atom::Test(_, x) | Atom::Truth(x) => out.push(Item::Term(*x)),
            },
            None => out.extend(cx.node(e).children().map(Item::Expr)),
        },
    }
}

impl Definitions {
    /// Accepts `x := value` unless a chain of definitions leads back to `x`.
    fn accept(&mut self, p: &Parts<'_>, x: Item, value: Item) -> bool {
        let known = self.used.contains(&code(x));
        let mut seen: IdSet<u64> = IdSet::default();
        let mut stack = vec![value];
        while let Some(i) = stack.pop() {
            // (What a quantifier says is known of assertions only, not of a definition.)
            if i == x || matches!(i, Item::Term(t) if matches!(p.t.store.get(t).op, Op::Forall(_)))
            {
                return false;
            }
            // What accepted definitions mention cannot lead to `x` if none mentions it.
            if !known && self.used.contains(&code(i)) || !seen.insert(code(i)) {
                continue;
            }
            self.steps += 1;
            if self.steps > STEPS {
                return false;
            }
            match i {
                Item::Term(t) if known && self.terms.contains_key(&t) => {
                    stack.push(Item::Term(self.terms[&t]));
                }
                Item::Expr(e) if known && self.words.contains_key(&e) => {
                    stack.push(Item::Expr(self.words[&e].index()));
                }
                _ => parts_of(p.cx, p.t.store, i, &mut stack),
            }
        }
        self.used.extend(seen);
        true
    }

    fn defined(&self, x: Item) -> bool {
        match x {
            Item::Term(t) => self.terms.contains_key(&t),
            Item::Expr(e) => self.words.contains_key(&e),
        }
    }
}

impl Parts<'_> {
    /// Replaces defined constants in the assertions and assumptions. Only assertions no
    /// core has to name may define any. Functions that other quantifiers speak of are replaced
    /// if `all` are.
    pub(super) fn solve_definitions(
        &mut self,
        compared: &mut Vec<(Expr, Expr, Expr)>,
        hard: &mut Vec<Expr>,
        soft: &mut [Expr],
        all: bool,
    ) -> Result<Solved, Error> {
        let mut solved = Solved::default();
        let mut facts = 0;
        for _ in 0..PASSES {
            *hard = self.conjuncts(hard)?;
            let d = self.definitions(compared, hard)?;
            if d.terms.is_empty() && d.words.is_empty() && d.facts.len() <= facts {
                match self.replace_functions(compared, hard, soft, all)? {
                    Some(pass) => solved.passes.push(pass),
                    None => break,
                }
                continue;
            }
            facts = d.facts.len();
            let mut r = Rewriter::new(self.again(), &d);
            for e in hard.iter_mut() {
                // A fact stays asserted, and is known everywhere else.
                let (atom, positive) = r.p.literal(*e);
                *e = if d.facts.contains_key(&atom.index()) {
                    let e = r.atom(atom)?;
                    if positive {
                        e
                    } else {
                        r.p.cx.un(UnOp::Not, e)?
                    }
                } else {
                    r.expr(*e)?
                };
            }
            for e in soft.iter_mut() {
                *e = r.expr(*e)?;
            }
            let mut terms = Vec::with_capacity(d.terms.len());
            for (&x, &value) in &d.terms {
                terms.push((x, r.term(value)?));
            }
            let mut words = Vec::with_capacity(d.words.len());
            for (&x, &value) in &d.words {
                words.push((r.p.cx.handle(x), r.expr(value)?));
            }
            r.comparisons(compared)?;
            solved.passes.push(Pass {
                terms,
                words,
                ..Pass::default()
            });
        }
        Ok(solved)
    }

    /// Replaces the functions the assertions define, if any.
    fn replace_functions(
        &mut self,
        compared: &mut Vec<(Expr, Expr, Expr)>,
        hard: &mut [Expr],
        soft: &mut [Expr],
        all: bool,
    ) -> Result<Option<Pass>, Error> {
        let Functions { bodies, by } = self.functions(hard, soft, all)?;
        if bodies.is_empty() {
            return Ok(None);
        }
        let yes = self.t.store.truths[0];
        let holds = self.t.store.expr(self.cx, yes)?;
        let d = Definitions {
            functions: bodies,
            room: 4 * self.t.store.terms.len() + ROOM,
            ..Definitions::default()
        };
        let mut r = Rewriter::new(self.again(), &d);
        let mut new = Vec::with_capacity(hard.len() + soft.len());
        for &e in hard.iter().chain(&*soft) {
            let t = r.p.t.store.word(e, Sort::Bool);
            new.push(if by.contains(&t) {
                Ok(holds)
            } else {
                r.expr(e)
            });
        }
        let new: Vec<Expr> = match new.into_iter().collect() {
            // The definitions multiply.
            Err(Error::Unsupported(_)) => return Ok(None),
            new => new?,
        };
        hard.copy_from_slice(&new[..hard.len()]);
        soft.copy_from_slice(&new[hard.len()..]);
        r.comparisons(compared)?;
        let mut quantified = r.quantified;
        quantified.extend(by.iter().map(|&t| (t, yes)));
        Ok(Some(Pass {
            functions: d.functions,
            quantified,
            ..Pass::default()
        }))
    }

    /// A term with every constant and function replaced by what it is in a model.
    pub(super) fn in_model(&mut self, t: Id, model: &Model) -> Result<Id, Error> {
        let d = Definitions {
            functions: model.definitions().clone(),
            room: 4 * self.t.store.terms.len() + ROOM,
            ..Definitions::default()
        };
        let t = Rewriter::new(self.again(), &d).term(t)?;
        let none = Definitions::default();
        let reading = Reading {
            model,
            keep: &[],
            depth: DEEP,
        };
        Rewriter::reading(self.again(), &none, reading).term(t)
    }

    /// The expression without a negation around it, and whether there was none.
    pub(super) fn literal(&self, e: Expr) -> (Expr, bool) {
        let n = self.cx.node(e.index());
        if n.op == OpCode::Not {
            (self.cx.handle(n.a), false)
        } else {
            (e, true)
        }
    }

    /// The assertions split at every conjunction, without repetition and without those that
    /// always hold.
    pub(super) fn conjuncts(&mut self, hard: &[Expr]) -> Result<Vec<Expr>, Error> {
        let mut out = Vec::with_capacity(hard.len());
        let mut seen: IdSet<u64> = IdSet::default();
        let mut stack: Vec<(u32, bool)> = hard.iter().rev().map(|e| (e.index(), true)).collect();
        while let Some((e, positive)) = stack.pop() {
            if !seen.insert(u64::from(e) << 1 | u64::from(positive)) {
                continue;
            }
            let n = self.cx.node(e);
            match n.op {
                OpCode::Not => stack.push((n.a, !positive)),
                // (An equality of numbers is two comparisons, and worth more in one piece.)
                OpCode::And if positive && !self.t.store.sides.contains_key(&e) => {
                    stack.extend([(n.b, true), (n.a, true)]);
                }
                OpCode::Or if !positive => stack.extend([(n.b, false), (n.a, false)]),
                _ => {
                    let mut l = self.cx.handle(e);
                    if !positive {
                        l = self.cx.un(UnOp::Not, l)?;
                    }
                    if self.cx.as_const(l)?.is_none_or(|v| v.is_zero()) {
                        out.push(l);
                    }
                }
            }
        }
        Ok(out)
    }

    fn definitions(
        &mut self,
        compared: &[(Expr, Expr, Expr)],
        hard: &[Expr],
    ) -> Result<Definitions, Error> {
        let words: IdMap<u32, (Expr, Expr)> = (compared.iter())
            .map(|&(a, b, e)| (e.index(), (a, b)))
            .collect();
        let mut d = Definitions::default();
        for &e in hard {
            let (atom, positive) = self.literal(e);
            let i = atom.index();
            if positive && let Some(&(a, b)) = self.t.store.sides.get(&i) {
                self.define_number(&mut d, a, b);
                continue;
            }
            if positive && let Some(&(a, b)) = words.get(&i) {
                let _ = self.define_word(&mut d, a, b) || self.define_word(&mut d, b, a);
                continue;
            }
            if let Some(&Leaf::Atom(a)) = self.t.store.leaves.get(&i) {
                if let Atom::Same(a, b) = self.t.store.atoms[a as usize].0
                    && positive
                {
                    self.define_term(&mut d, a, b);
                }
                d.facts.insert(i, positive);
                continue;
            }
            let n = self.cx.node(i);
            match n.op {
                OpCode::Sym if self.cx.wid(i) == 1 => {
                    let value = self.cx.bool(positive)?;
                    self.define_word(&mut d, atom, value);
                }
                OpCode::Eq if positive && self.cx.wid(n.a) > 1 => {
                    let (x, y) = (self.cx.handle(n.a), self.cx.handle(n.b));
                    let _ = self.define_word(&mut d, x, y) || self.define_word(&mut d, y, x);
                }
                // Truth values that are equal, or different.
                OpCode::Eq | OpCode::Ne | OpCode::Xor if self.cx.wid(n.a) == 1 => {
                    let same = (n.op == OpCode::Eq) == positive;
                    for (x, y) in [(n.a, n.b), (n.b, n.a)] {
                        let (x, mut y) = (self.cx.handle(x), self.cx.handle(y));
                        if self.cx.node(x.index()).op != OpCode::Sym {
                            continue;
                        }
                        if !same {
                            y = self.cx.un(UnOp::Not, y)?;
                        }
                        if self.define_word(&mut d, x, y) {
                            break;
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(d)
    }

    /// Defines a symbol of the script by another expression, if `x` is one.
    fn define_word(&self, d: &mut Definitions, x: Expr, y: Expr) -> bool {
        let symbol = self.cx.node(x.index()).op == OpCode::Sym
            && !self.t.store.leaves.contains_key(&x.index());
        let (i, j) = (Item::Expr(x.index()), Item::Expr(y.index()));
        let good = symbol && !d.defined(i) && d.accept(self, i, j);
        if good {
            d.words.insert(x.index(), y);
        }
        good
    }

    fn is_constant(&self, t: Id) -> bool {
        matches!(self.t.store.get(t).op, Op::Variable(_) | Op::Witness(_))
    }

    fn define_term(&self, d: &mut Definitions, a: Id, b: Id) {
        for (x, y) in [(a, b), (b, a)] {
            let (i, j) = (Item::Term(x), Item::Term(y));
            if self.is_constant(x) && !d.defined(i) && d.accept(self, i, j) {
                d.terms.insert(x, y);
                return;
            }
        }
    }

    /// Solves an equation for a constant with a factor of one, or any factor over the reals.
    fn define_number(&mut self, d: &mut Definitions, a: Id, b: Id) {
        if !self.t.store.sort(a).is_number() {
            return self.define_term(d, a, b);
        }
        let open = |p: &Self, x| p.is_constant(x) && !d.defined(Item::Term(x));
        for (x, value) in self.solutions(a, b, open) {
            if d.accept(self, Item::Term(x), Item::Term(value)) {
                d.terms.insert(x, value);
                return;
            }
        }
    }

    /// The equation `a = b` of numbers solved for each term `wanted` says yes to, where the
    /// value has the sort of that term.
    pub(super) fn solutions(
        &mut self,
        a: Id,
        b: Id,
        wanted: impl Fn(&Self, Id) -> bool,
    ) -> Vec<(Id, Id)> {
        let mut out = Vec::new();
        let items = [(a, Rat::ONE), (b, Rat::MINUS_ONE)];
        let sum = self.t.store.sum(&items, Rat::ZERO, Sort::Real);
        let (terms, c) = self.t.store.parts(sum);
        for (i, (x, k)) in terms.iter().enumerate() {
            let sort = self.t.store.sort(*x);
            if !wanted(self, *x) {
                continue;
            }
            let factor = k.neg().recip();
            let rest: Vec<(Id, Rat)> = (terms.iter().enumerate())
                .filter(|&(j, _)| j != i)
                .map(|(_, (t, f))| (*t, f.mul(&factor)))
                .collect();
            let constant = c.mul(&factor);
            let whole = constant.is_int()
                && (rest.iter()).all(|(t, f)| f.is_int() && self.t.store.sort(*t) == Sort::Int);
            if sort == Sort::Int && !whole {
                continue;
            }
            let value = self.t.store.sum(&rest, constant, sort);
            out.push((*x, value));
        }
        out
    }
}

/// Puts in for constants and functions what they are in a model.
#[derive(Clone, Copy)]
pub(super) struct Reading<'d> {
    pub(super) model: &'d Model,
    /// Constants that stay.
    pub(super) keep: &'d [Id],
    /// How many quantifiers inside one another are read.
    pub(super) depth: u32,
}

/// Builds terms and expressions again with some constants or variables replaced.
pub(super) struct Rewriter<'a, 'd> {
    pub(super) p: Parts<'a>,
    d: &'d Definitions,
    /// What the others contain needs no look.
    open: Option<&'d IdSet<u64>>,
    reading: Option<Reading<'d>>,
    terms: IdMap<Id, Id>,
    exprs: IdMap<u32, u32>,
    /// Quantified terms built again from inside, with what they became.
    quantified: Vec<(Id, Id)>,
}

impl<'a, 'd> Rewriter<'a, 'd> {
    fn new(p: Parts<'a>, d: &'d Definitions) -> Self {
        Self {
            p,
            d,
            open: None,
            reading: None,
            terms: IdMap::default(),
            exprs: IdMap::default(),
            quantified: Vec::new(),
        }
    }

    /// The terms of a comparison stay known under its new form.
    fn comparisons(&mut self, compared: &mut Vec<(Expr, Expr, Expr)>) -> Result<(), Error> {
        for (a, b, e) in compared.clone() {
            if self.done(Item::Expr(e.index())) {
                let (x, y, new) = (self.expr(a)?, self.expr(b)?, self.expr(e)?);
                if new != e && self.p.cx.as_const(new)?.is_none() {
                    compared.push((x, y, new));
                }
            }
        }
        Ok(())
    }

    /// Replaces the first of each pair by the second, which stays as it is. `none` is empty.
    pub(super) fn substitution(
        p: Parts<'a>,
        none: &'d Definitions,
        open: Option<&'d IdSet<u64>>,
        pairs: &[(Id, Id)],
    ) -> Result<Self, Error> {
        let mut r = Self {
            open,
            ..Self::new(p, none)
        };
        for &(x, new) in pairs {
            r.terms.insert(x, new);
            // The symbol of a word the script declares has no term of its own.
            if let Op::Word(e) = r.p.t.store.get(x).op {
                let new = r.p.t.store.expr(r.p.cx, new)?;
                r.exprs.insert(e.index(), new.index());
            }
        }
        Ok(r)
    }

    pub(super) fn reading(p: Parts<'a>, none: &'d Definitions, reading: Reading<'d>) -> Self {
        Self {
            reading: Some(reading),
            ..Self::new(p, none)
        }
    }

    /// What a rule that is not recursive says of a function in a model.
    fn ruled(&mut self, rule: &Rule, args: &[Id], r: Reading<'d>) -> Result<Id, Error> {
        let none = Definitions::default();
        let pairs: Vec<(Id, Id)> = rule
            .vars
            .iter()
            .copied()
            .zip(args.iter().copied())
            .collect();
        let depth = r.depth - 1;
        let inner = Reading { depth, ..r };
        let mut here = self.p.cx.bool(true)?;
        for &e in &rule.when {
            let e = Rewriter::substitution(self.p.again(), &none, None, &pairs)?.expr(e)?;
            let e = Rewriter::reading(self.p.again(), self.d, inner).expr(e)?;
            here = self.p.cx.bin(crate::BinOp::And, here, e)?;
            if self.p.cx.as_const(here)?.is_some_and(|v| v.is_zero()) {
                return self.listed(rule.function, args, r);
            }
        }
        let value =
            Rewriter::substitution(self.p.again(), &none, None, &pairs)?.term(rule.value)?;
        let value = Rewriter::reading(self.p.again(), self.d, inner).term(value)?;
        if self.p.cx.as_const(here)?.is_some() {
            return Ok(value);
        }
        let rest = self.listed(rule.function, args, r)?;
        self.p.t.store.choose(self.p.cx, here, value, rest)
    }

    /// What the table of a function in a model says.
    fn listed(&mut self, f: u32, args: &[Id], r: Reading<'d>) -> Result<Id, Error> {
        let element = &mut |s: &mut Store, sort, k| Ok(s.add(Op::Abstract(k), &[], sort));
        let function = &self.p.t.store.functions[f as usize];
        let (params, sort) = (function.params.clone(), function.result);
        let rest = r.model.otherwise(self.p.t.sorts, f, sort)?;
        let mut out = self.p.written(&rest, sort, element)?;
        let mut rows: Vec<_> = r.model.function(f).filter(|(_, v)| **v != rest).collect();
        rows.sort_unstable();
        for (key, v) in rows {
            let mut here = self.p.cx.bool(true)?;
            for ((k, &s), &a) in key.iter().zip(&params).zip(args) {
                let k = self.p.written(k, s, element)?;
                let e = self.p.t.store.same(self.p.cx, a, k)?;
                here = self.p.cx.bin(crate::BinOp::And, here, e)?;
                if self.p.cx.as_const(here)?.is_some_and(|v| v.is_zero()) {
                    break;
                }
            }
            if self.p.cx.as_const(here)?.is_some_and(|v| v.is_zero()) {
                continue;
            }
            let v = self.p.written(v, sort, element)?;
            out = self.p.t.store.choose(self.p.cx, here, v, out)?;
        }
        Ok(out)
    }

    /// The term for what a constant, a function at these arguments or a quantified formula is
    /// in the model.
    fn read(&mut self, t: Id, args: &[Id], r: Reading<'d>) -> Result<Option<Id>, Error> {
        let term = self.p.t.store.get(t);
        let sort = term.sort;
        let element = &mut |s: &mut Store, sort, k| Ok(s.add(Op::Abstract(k), &[], sort));
        match term.op {
            Op::Variable(_) | Op::Witness(_) | Op::Part(_) if !r.keep.contains(&t) => {
                let v = r.model.constant(self.p.t.sorts, t, sort)?;
                self.p.written(&v, sort, element).map(Some)
            }
            Op::Apply(f) if let Some(rule) = r.model.rule(f) => {
                // At values it has a value. Elsewhere the rule takes its place, unless that is
                // recursive: then it is what is known.
                let new = self.p.t.store.add(Op::Apply(f), args, sort);
                let p = &self.p;
                let plain = args.iter().all(|&a| {
                    let word = |e: Expr| p.cx.const_val(e.index()).is_some();
                    p.t.store.as_number(a).is_some() || p.t.store.known_expr(a).is_some_and(word)
                });
                if plain {
                    let v = Evaluator::new(p.cx, p.t.store, p.t.sorts, r.model).term(new)?;
                    return self.p.written(&v, sort, element).map(Some);
                }
                if rule.returns || r.depth == 0 {
                    return Ok(Some(new));
                }
                self.ruled(rule, args, r).map(Some)
            }
            Op::Apply(f) => self.listed(f, args, r).map(Some),
            ref op @ Op::Forall(_) => {
                if r.depth == 0 {
                    return Err(Error::Unsupported("quantifiers nested this deeply".into()));
                }
                let op = op.clone();
                let whole = self.p.t.store.add(op, args, sort);
                let (vars, body) = self.p.body_of(whole)?;
                let depth = r.depth - 1;
                let inner = Reading { depth, ..r };
                let mut body = Rewriter::reading(self.p.again(), self.d, inner).expr(body)?;
                for &v in &vars {
                    if let Some(e) = self.p.among(v, r.model)? {
                        let not = self.p.cx.un(UnOp::Not, e)?;
                        body = self.p.cx.bin(crate::BinOp::Or, not, body)?;
                    }
                }
                let e = self.p.forall(&vars, body, Vec::new())?;
                Ok(Some(self.p.t.store.word(e, Sort::Bool)))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn term(&mut self, t: Id) -> Result<Id, Error> {
        self.run(Item::Term(t))?;
        Ok(self.terms[&t])
    }

    pub(super) fn expr(&mut self, e: Expr) -> Result<Expr, Error> {
        self.run(Item::Expr(e.index()))?;
        Ok(self.p.cx.handle(self.exprs[&e.index()]))
    }

    /// An atom rebuilt, whatever is known of its truth.
    fn atom(&mut self, e: Expr) -> Result<Expr, Error> {
        let mut parts = Vec::new();
        parts_of(self.p.cx, self.p.t.store, Item::Expr(e.index()), &mut parts);
        for i in parts {
            self.run(i)?;
        }
        let new = self.reform(e.index())?;
        Ok(self.p.cx.handle(new))
    }

    fn done(&self, i: Item) -> bool {
        match i {
            Item::Term(t) => self.terms.contains_key(&t),
            Item::Expr(e) => self.exprs.contains_key(&e),
        }
    }

    fn run(&mut self, goal: Item) -> Result<(), Error> {
        let mut stack = vec![(goal, false)];
        let mut parts = Vec::new();
        while let Some((i, ready)) = stack.pop() {
            if self.done(i) {
                continue;
            }
            if let Item::Expr(e) = i
                && let Some(&v) = self.d.facts.get(&e)
            {
                let v = self.p.cx.bool(v)?;
                self.exprs.insert(e, v.index());
                continue;
            }
            if self.open.is_some_and(|open| !open.contains(&code(i))) {
                match i {
                    Item::Term(t) => self.terms.insert(t, t),
                    Item::Expr(e) => self.exprs.insert(e, e),
                };
                continue;
            }
            if !ready {
                stack.push((i, true));
                parts.clear();
                match i {
                    Item::Term(t) if self.d.terms.contains_key(&t) => {
                        parts.push(Item::Term(self.d.terms[&t]));
                    }
                    Item::Expr(e) if self.d.words.contains_key(&e) => {
                        parts.push(Item::Expr(self.d.words[&e].index()));
                    }
                    _ => {
                        if let Item::Term(t) = i
                            && let Op::Apply(f) = self.p.t.store.get(t).op
                            && let Some(body) = self.d.functions.get(&f)
                        {
                            parts.push(Item::Term(body.value));
                        }
                        parts_of(self.p.cx, self.p.t.store, i, &mut parts);
                    }
                }
                stack.extend(parts.iter().map(|&i| (i, false)));
                continue;
            }
            match i {
                Item::Term(t) => {
                    let new = match self.d.terms.get(&t) {
                        Some(value) => self.terms[value],
                        None => self.remake(t)?,
                    };
                    self.terms.insert(t, new);
                }
                Item::Expr(e) => {
                    let new = match self.d.words.get(&e) {
                        Some(value) => self.exprs[&value.index()],
                        None => self.reform(e)?,
                    };
                    self.exprs.insert(e, new);
                }
            }
        }
        Ok(())
    }

    /// A number of the same terms as they are now, if all have been built again.
    fn sum_again(&mut self, a: Id) -> Option<Id> {
        let (terms, constant) = self.p.t.store.parts(a);
        let items: Option<Vec<_>> = (terms.into_iter())
            .map(|(t, k)| Some((*self.terms.get(&t)?, k)))
            .collect();
        let sort = self.p.t.store.sort(a);
        Some(self.p.t.store.sum(&items?, constant, sort))
    }

    fn reform(&mut self, e: u32) -> Result<u32, Error> {
        let p = &mut self.p;
        let Some(&leaf) = p.t.store.leaves.get(&e) else {
            let n = p.cx.node(e);
            if let (OpCode::Sym, Some(r)) = (n.op, self.reading) {
                let w = p.cx.width(p.cx.handle(e))?;
                return Ok(p.cx.constant(&r.model.symbol(e, w))?.index());
            }
            let mut kids = [n.a, n.b, n.c];
            let mut changed = false;
            for (k, c) in n.children().enumerate() {
                let new = self.exprs[&c];
                changed |= new != c;
                kids[k] = new;
            }
            if !changed {
                return Ok(e);
            }
            // An equality of numbers stays one, unless something is known of its halves.
            let whole = kids[..2].iter().all(|&k| p.cx.const_val(k).is_none());
            if let Some(&(a, b)) = p.t.store.sides.get(&e)
                && whole
                && p.t.store.sort(a).is_number()
                && let (Some(a), Some(b)) = (self.sum_again(a), self.sum_again(b))
            {
                let p = &mut self.p;
                return Ok(p.t.store.same(p.cx, a, b)?.index());
            }
            return self.p.cx.rebuild(e, kids);
        };
        let new = |t: Id| self.terms[&t];
        let e = match leaf {
            Leaf::Term(t) => p.t.store.expr(p.cx, new(t))?,
            Leaf::Atom(a) => {
                let (atom, old) = p.t.store.atoms[a as usize].clone();
                match atom {
                    Atom::Below { row, bound, strict } => {
                        let row = &p.t.store.rows[row as usize].terms;
                        if row.iter().all(|&(t, _)| new(t) == t) {
                            old
                        } else {
                            let items: Vec<_> =
                                row.iter().map(|(t, k)| (new(*t), k.clone())).collect();
                            let sum = p.t.store.sum(&items, bound.neg(), Sort::Real);
                            p.t.store.negative(p.cx, sum, strict)?
                        }
                    }
                    Atom::Same(x, y) => p.t.store.same(p.cx, new(x), new(y))?,
                    Atom::Test(c, x) => p.test(c, new(x))?,
                    Atom::Truth(x) => p.t.store.expr(p.cx, new(x))?,
                }
            }
        };
        Ok(e.index())
    }

    /// A defined function at arguments that are built again already.
    fn applied(&mut self, f: u32, args: &[Id]) -> Result<Id, Error> {
        if self.p.t.store.terms.len() > self.d.room {
            return Err(Error::Unsupported("definitions that multiply".into()));
        }
        let body = &self.d.functions[&f];
        let value = self.terms[&body.value];
        let pairs: Vec<(Id, Id)> = (body.vars.iter().copied())
            .zip(args.iter().copied())
            .collect();
        let none = Definitions::default();
        Rewriter::substitution(self.p.again(), &none, None, &pairs)?.term(value)
    }

    /// A quantified formula whose body mentions defined functions. (How deep these are nested
    /// is limited.)
    fn inside(&mut self, q: u32, args: &[Id]) -> Result<Id, Error> {
        let whole = self.p.t.store.add(Op::Forall(q), args, Sort::Bool);
        let draft = self.p.opened(whole, &[])?;
        let mut r = Rewriter::new(self.p.again(), self.d);
        let body = r.expr(draft.body)?;
        // A pattern whose function is gone says nothing.
        let mut patterns = Vec::with_capacity(draft.patterns.len());
        for old in draft.patterns {
            let new: Result<Box<[Id]>, _> = old.iter().map(|&t| r.term(t)).collect();
            let new = new?;
            if new == old {
                patterns.push(new);
            }
        }
        let e = self.p.forall(&draft.vars, body, patterns)?;
        Ok(self.p.t.store.word(e, Sort::Bool))
    }

    fn remake(&mut self, t: Id) -> Result<Id, Error> {
        let term = self.p.t.store.get(t).clone();
        let args: Vec<Id> = term.args.iter().map(|a| self.terms[a]).collect();
        let sort = term.sort;
        if let Some(r) = self.reading
            && let Some(new) = self.read(t, &args, r)?
        {
            return Ok(new);
        }
        match term.op {
            Op::Apply(f) if self.d.functions.contains_key(&f) => return self.applied(f, &args),
            Op::Forall(q) => {
                let speaks = &self.p.t.store.quantifiers[q as usize].functions;
                if speaks.iter().any(|f| self.d.functions.contains_key(f)) {
                    let new = self.inside(q, &args)?;
                    self.quantified.push((t, new));
                    return Ok(new);
                }
            }
            _ => {}
        }
        let p = &mut self.p;
        let old = args[..] == *term.args;
        Ok(match term.op {
            Op::Word(e) => {
                let e = p.cx.handle(self.exprs[&e.index()]);
                p.word(e, sort)?
            }
            Op::If(c) => {
                let c = p.cx.handle(self.exprs[&c.index()]);
                p.t.store.choose(p.cx, c, args[0], args[1])?
            }
            _ if old => t,
            Op::Sum(factors, constant) => {
                let items: Vec<_> = args.into_iter().zip(factors).collect();
                p.t.store.sum(&items, constant, sort)
            }
            Op::Product => {
                let first = args[0];
                (args[1..].iter()).fold(first, |a, &b| p.t.store.product(a, b, sort))
            }
            // Around these the reader decides what a divisor of zero gives, so any value will do.
            Op::Quotient => match p.t.store.as_number(args[1]).cloned() {
                Some(k) if k.is_zero() => p.t.store.number(Rat::ZERO, sort),
                Some(k) => p.euclid(args[0], k.num()).0,
                None => p.quotient_by(args[0], args[1]),
            },
            Op::Divide => match p.t.store.as_number(args[1]).cloned() {
                Some(k) if k.is_zero() => p.t.store.number(Rat::ZERO, sort),
                Some(k) => p.t.store.scale(args[0], k.recip()),
                None => p.t.store.add(Op::Divide, &args, sort),
            },
            Op::Floor => p.floor(args[0]),
            Op::Select => p.select(args[0], args[1])?,
            Op::Field(c, i) => p.field(c, i, args[0]),
            Op::FromWord(signed) => {
                let e = p.t.store.expr(p.cx, args[0])?;
                p.word_to_int(e, signed)?
            }
            Op::Round => {
                let Sort::Float(f) = sort else {
                    unreachable!("a float")
                };
                p.round(args[0], args[1], f)?
            }
            Op::ToWord => p.int_to_word(args[0], sort.width().expect("a word sort"))?,
            Op::FloatValue => {
                let e = p.t.store.expr(p.cx, args[0])?;
                let Sort::Float(f) = p.t.store.sort(args[0]) else {
                    unreachable!("a float")
                };
                match p.cx.as_const(e)? {
                    // An infinity or a NaN has another function around it.
                    Some(v) => {
                        let r = Rational::finite(f, &v);
                        let x = r.map_or(Rat::from(Int::ZERO), |r| number_of(&r));
                        p.t.store.number(x, sort)
                    }
                    None => p.t.store.add(Op::FloatValue, &args, sort),
                }
            }
            Op::Text(op) => p.t.store.text(op, &args, sort),
            op => p.t.store.add(op, &args, sort),
        })
    }
}
