//! Models: built from what the theories agreed on, and checked by evaluating the
//! assertions from scratch. Only a model that passes is an answer.

use super::big::{Int, Rat};
use super::define::Body;
use super::engine::{Engine, Relevant, Round, incomplete};
use super::graph::Symbol;
use super::read::{integer, number_of, residue};
use super::rules::Rule;
use super::simplify::{Item, code, parts_of};
use super::sorts::Sorts;
use super::terms::{Atom, Id, Leaf, Op, Sort, Store};
use super::{Stop, reals, text};
use crate::expr::OpCode;
use crate::fp::exact::Rational;
use crate::hash::{IdMap, IdSet};
use crate::prove::Unknown;
use crate::prove::sat::Lit;
use crate::{BitVec, Context, Error, Expr, RoundingMode, SymbolId, UnOp};
use std::cell::{Cell, RefCell};
use std::cmp::Ordering;
use std::collections::hash_map::DefaultHasher;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) enum Value {
    Word(Vec<u64>, u16),
    Number(Rat),
    /// A number that may be no fraction. Only operations on numbers know it.
    Real(reals::Real),
    Text(Rc<[u32]>),
    /// An element of an uninterpreted sort.
    Element(u32),
    Data(Rc<Data>),
    Array(Rc<Cells>),
}

/// A constructor with its arguments. Values of datatypes can be deep, so each knows its hash.
#[derive(Debug)]
pub(super) struct Data {
    pub(super) constructor: u32,
    pub(super) args: Box<[Value]>,
    hash: u64,
}

impl PartialEq for Data {
    fn eq(&self, other: &Self) -> bool {
        self.hash == other.hash && self.cmp(other).is_eq()
    }
}

impl Eq for Data {}

impl Hash for Data {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.hash);
    }
}

impl PartialOrd for Data {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Data {
    /// By the first part that differs. Values can share parts, so two of these are compared
    /// once, however often they meet.
    fn cmp(&self, other: &Self) -> Ordering {
        const FEW: usize = 64;
        let mut seen: HashSet<(*const Self, *const Self)> = HashSet::new();
        let mut steps = 0;
        let mut stack: Vec<(&Value, &Value)> = Vec::new();
        let mut next = Some((self, other));
        loop {
            if let Some((a, b)) = next.take()
                && !std::ptr::eq(a, b)
            {
                steps += 1;
                if steps <= FEW || seen.insert((a, b)) {
                    let o = a.constructor.cmp(&b.constructor);
                    if o.is_ne() {
                        return o;
                    }
                    stack.extend(a.args.iter().zip(&b.args).rev());
                }
            }
            match stack.pop() {
                None => return Ordering::Equal,
                Some((Value::Data(a), Value::Data(b))) => next = Some((a, b)),
                Some((a, b)) => {
                    let o = a.cmp(b);
                    if o.is_ne() {
                        return o;
                    }
                }
            }
        }
    }
}

/// An array: one value almost everywhere. No cell repeats it.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) struct Cells {
    pub(super) rest: Value,
    pub(super) cells: BTreeMap<Value, Value>,
}

impl Value {
    pub(super) fn word(v: &BitVec) -> Self {
        Self::Word(v.limbs().to_vec(), v.width().bits())
    }

    pub(super) fn data(constructor: u32, args: Vec<Value>) -> Self {
        let mut state = DefaultHasher::new();
        (constructor, &args).hash(&mut state);
        Self::Data(Rc::new(Data {
            constructor,
            args: args.into(),
            hash: state.finish(),
        }))
    }

    pub(super) fn bits(&self) -> Option<BitVec> {
        let Self::Word(limbs, w) = self else {
            return None;
        };
        Some(BitVec::wrapping_from_limbs(
            crate::Width::new(*w).ok()?,
            limbs,
        ))
    }

    pub(super) fn number(&self) -> Option<&Rat> {
        match self {
            Self::Number(x) => Some(x),
            _ => None,
        }
    }

    pub(super) fn int(&self) -> Option<&Int> {
        self.number().filter(|x| x.is_int()).map(Rat::num)
    }

    pub(super) fn text(&self) -> Option<&[u32]> {
        match self {
            Self::Text(x) => Some(x),
            _ => None,
        }
    }

    pub(super) fn truth(v: bool) -> Self {
        Self::Word(vec![v.into()], 1)
    }
}

/// A quantified formula with the values of what it mentions, and whether it is true.
pub(super) type Formula = ((u32, Vec<Value>), bool);

/// What tells two nodes apart in a candidate model: their value where the search has
/// one, or their class.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum Key {
    Number(Rat),
    Word(BitVec),
    Class(u32),
}

#[derive(Default)]
pub(super) struct Model {
    /// Declared constants and witnesses.
    constants: IdMap<Id, Value>,
    functions: HashMap<u32, HashMap<Vec<Value>, Value>>,
    /// What functions give elsewhere, if not the least value of the sort.
    others: HashMap<u32, Value>,
    /// How many elements each uninterpreted sort has, if quantifiers ask. They are numbered.
    universe: HashMap<Sort, u32>,
    /// Fields read from another constructor than theirs.
    fields: HashMap<(u32, u32, Value), Value>,
    /// Symbols of the context that stand for themselves.
    words: IdMap<u32, BitVec>,
    /// Which quantified formulas are true, for the values of what else they mention.
    quantifiers: HashMap<(u32, Vec<Value>), bool>,
    /// Functions given by a term.
    definitions: IdMap<u32, Body>,
    /// Functions given by a rule where that applies. The table has them elsewhere.
    rules: IdMap<u32, Rc<Rule>>,
    /// Values by rules, with what each rests on, and where there is none.
    unrolled: RefCell<HashMap<Use, Unrolled>>,
    /// Steps made for these.
    steps: Cell<usize>,
    /// The most there may be before they are asked for, if that is limited.
    pub(super) most: Option<usize>,
}

/// A function with its arguments.
pub(super) type Use = (u32, Vec<Value>);

/// A value with what it rests on, unless there is none.
type Unrolled = Option<(Value, Vec<Use>)>;

/// Arguments and the value for them.
pub(super) type Row = (Vec<Value>, Value);

/// How many rounds with integers alone go by until curves come first in one.
const CURVES: u32 = 4;
/// How many rounds in a row instances wait for products in a hasty search.
const PATIENCE: u32 = 2;
/// The work of a step to the value a rule gives.
const STEP: usize = 64;
/// How many rules one after the other a value may rest on.
const DEEP: usize = 1 << 12;

pub(super) enum Refined {
    Model(Box<Model>),
    Round(Round),
    /// Nothing more to say about this assignment, though the model gets these literals wrong.
    Stuck(Vec<Lit>),
}

/// The `k`-th value of a sort in some order without repetition, if there is one.
/// Arrays leave gaps.
pub(super) fn nth(sorts: &Sorts, sort: Sort, k: u64) -> Option<Value> {
    if sorts.count(sort).is_some_and(|n| k >= n) {
        return None;
    }
    Some(match sort {
        Sort::Bool | Sort::Word(_) | Sort::Rounding => {
            Value::word(&BitVec::wrapping_from_u64(sort.width()?, k))
        }
        Sort::Float(f) => {
            let positive = super::sorts::numbers_of_sign(f);
            Value::word(&match k.checked_sub(positive) {
                None => BitVec::wrapping_from_u64(f.width(), k),
                Some(0) => f.nan(),
                Some(k) => {
                    let v = BitVec::wrapping_from_u64(f.width(), k - 1);
                    BitVec::bin_unchecked(crate::BinOp::Or, &v, &f.zero(true))
                }
            })
        }
        Sort::Int | Sort::Real => Value::Number(Rat::from(i64::try_from(k).ok()?)),
        Sort::Text => Value::Text(vec![97; usize::try_from(k).ok()?].into()),
        Sort::Free(_) => Value::Element(u32::try_from(k).ok()?),
        Sort::Language => return None,
        Sort::Array(_) => {
            let (_, element) = sorts.cells(sort)?;
            Value::Array(Rc::new(Cells {
                rest: nth(sorts, element, k)?,
                cells: BTreeMap::new(),
            }))
        }
        Sort::Data(d) => {
            let all = sorts.data[d as usize].constructors.clone();
            if sorts.count(sort).is_some() {
                // Finite: count through the constructors and their fields.
                let mut k = k;
                for c in all {
                    let fields = &sorts.constructors[c as usize].fields;
                    let sizes: Vec<_> = (fields.iter())
                        .map(|f| sorts.count(f.1).expect("finite"))
                        .collect();
                    let n = sizes.iter().fold(1u64, |n, &m| n.saturating_mul(m));
                    if k >= n {
                        k -= n;
                        continue;
                    }
                    let mut args = Vec::with_capacity(fields.len());
                    for ((_, s), m) in fields.iter().zip(sizes) {
                        args.push(nth(sorts, *s, k % m)?);
                        k /= m;
                    }
                    return Some(Value::data(c, args));
                }
                return None;
            }
            if k == 0 {
                return base(sorts, sort, &mut Vec::new());
            }
            // Vary one field that has no end of values.
            for c in all {
                let fields = &sorts.constructors[c as usize].fields;
                let Some(i) = fields.iter().position(|f| sorts.count(f.1).is_none()) else {
                    continue;
                };
                let mut args = Vec::with_capacity(fields.len());
                for (j, (_, s)) in fields.iter().enumerate() {
                    args.push(if i == j {
                        let deeper = matches!(s, Sort::Data(_));
                        nth(sorts, *s, k - u64::from(deeper))?
                    } else {
                        base(sorts, *s, &mut Vec::new())?
                    });
                }
                return Some(Value::data(c, args));
            }
            return None;
        }
    })
}

/// A least value, through the constructors that end soonest.
fn base(sorts: &Sorts, sort: Sort, open: &mut Vec<u32>) -> Option<Value> {
    let Sort::Data(d) = sort else {
        return match sorts.cells(sort) {
            Some((_, element)) => Some(Value::Array(Rc::new(Cells {
                rest: base(sorts, element, open)?,
                cells: BTreeMap::new(),
            }))),
            None => nth(sorts, sort, 0),
        };
    };
    if open.contains(&d) {
        return None;
    }
    open.push(d);
    let found = sorts.data[d as usize].constructors.clone().find_map(|c| {
        let fields = &sorts.constructors[c as usize].fields;
        let args: Option<Vec<_>> = fields.iter().map(|f| base(sorts, f.1, open)).collect();
        Some(Value::data(c, args?))
    });
    open.pop();
    found
}

pub(super) fn default(sorts: &Sorts, sort: Sort) -> Result<Value, Error> {
    base(sorts, sort, &mut Vec::new())
        .ok_or_else(|| Error::Unsupported("a value of this sort".into()))
}

/// An array in its only form: with few enough cells, the first one decides which value
/// counts as the one everywhere else.
fn array(sorts: &Sorts, index: Sort, rest: Value, mut cells: BTreeMap<Value, Value>) -> Value {
    const SMALL: u64 = 256;
    let mut rest = rest;
    if let Some(n) = sorts.count(index).filter(|&n| n <= SMALL) {
        let all: Vec<Value> = (0..n).filter_map(|k| nth(sorts, index, k)).collect();
        let get = |i: &Value| cells.get(i).unwrap_or(&rest).clone();
        let first = get(&all[0]);
        cells = all.iter().map(|i| (i.clone(), get(i))).collect();
        rest = first;
    }
    cells.retain(|_, v| *v != rest);
    Value::Array(Rc::new(Cells { rest, cells }))
}

/// What an evaluator has found out. That stays right as long as the model does not change.
#[derive(Default)]
pub(super) struct Evaluated {
    terms: IdMap<Id, Value>,
    exprs: IdMap<u32, BitVec>,
    open: IdSet<u64>,
}

/// Evaluates terms and expressions in a model by what SMT-LIB says they mean.
pub(super) struct Evaluator<'a> {
    pub(super) cx: &'a Context,
    pub(super) store: &'a Store,
    pub(super) sorts: &'a Sorts,
    pub(super) model: &'a Model,
    terms: IdMap<Id, Value>,
    exprs: IdMap<u32, BitVec>,
    /// Values of the variables of a definition.
    locals: IdMap<Id, Value>,
    /// What the model does not say the value of. It may still know that of what has them in it.
    open: IdSet<u64>,
    /// If this finds a value by a rule, the values of functions with one that it used or lacks.
    used: Option<RefCell<Vec<Use>>>,
    /// What stands for a value that has to exist has none here.
    #[cfg(test)]
    pub(super) declared_only: bool,
}

fn unknown() -> Error {
    Error::Unsupported("a term without a value in a model".into())
}

impl<'a> Evaluator<'a> {
    pub(super) fn new(
        cx: &'a Context,
        store: &'a Store,
        sorts: &'a Sorts,
        model: &'a Model,
    ) -> Self {
        Self {
            cx,
            store,
            sorts,
            model,
            terms: IdMap::default(),
            exprs: IdMap::default(),
            locals: IdMap::default(),
            open: IdSet::default(),
            used: None,
            #[cfg(test)]
            declared_only: false,
        }
    }

    /// Goes on with what is known, without values of variables.
    pub(super) fn with(self, known: Evaluated) -> Self {
        let Evaluated { terms, exprs, open } = known;
        Self {
            terms,
            exprs,
            open,
            ..self
        }
    }

    pub(super) fn known(self) -> Evaluated {
        Evaluated {
            terms: self.terms,
            exprs: self.exprs,
            open: self.open,
        }
    }

    /// How many values were found.
    pub(super) fn size(&self) -> usize {
        self.terms.len() + self.exprs.len()
    }

    pub(super) fn term(&mut self, t: Id) -> Result<Value, Error> {
        self.run(Item::Term(t))?;
        self.terms.get(&t).cloned().ok_or_else(unknown)
    }

    pub(super) fn expr(&mut self, e: Expr) -> Result<BitVec, Error> {
        self.run(Item::Expr(e.index()))?;
        self.exprs.get(&e.index()).copied().ok_or_else(unknown)
    }

    /// The value of a function given by a term. (That one mentions no function before it, so
    /// this ends.)
    fn defined(&self, body: &Body, args: &[&Value]) -> Result<Value, Error> {
        let mut inner = Evaluator::new(self.cx, self.store, self.sorts, self.model);
        let args = args.iter().map(|&v| v.clone());
        inner.locals = body.vars.iter().copied().zip(args).collect();
        inner.term(body.value)
    }

    /// The value of a function with a rule.
    pub(super) fn by_rule(&self, f: u32, args: Vec<Value>) -> Result<Value, Error> {
        let goal = (f, args);
        let known = |u: &Use| {
            let all = self.model.unrolled.borrow();
            all.get(u).map(|v| v.as_ref().map(|v| v.0.clone()))
        };
        if let Some(used) = &self.used {
            used.borrow_mut().push(goal.clone());
            return known(&goal).flatten().ok_or_else(unknown);
        }
        // (No rule leads back to where it began.)
        let mut stack = vec![goal.clone()];
        while let Some(last) = stack.pop() {
            if known(&last).is_some() {
                continue;
            }
            let steps = self.model.steps.get() + 1;
            if self.model.most.is_some_and(|most| steps > most) {
                return Err(unknown());
            }
            self.model.steps.set(steps);
            let (f, args) = &last;
            let rule = &self.model.rules[f];
            let mut inner = Evaluator::new(self.cx, self.store, self.sorts, self.model);
            inner.used = Some(RefCell::default());
            inner.assume(&rule.vars, args);
            let mut goal = Item::Term(rule.value);
            let found = match inner.applies(rule) {
                Ok(true) => match &rule.beyond {
                    Some((inside, value)) if inner.expr(*inside).is_ok_and(|v| v.is_zero()) => {
                        inner.term(*value)
                    }
                    _ => inner.term(rule.value),
                },
                Ok(false) => self.listed(*f, args),
                Err((e, why)) => {
                    goal = Item::Expr(e.index());
                    Err(why)
                }
            };
            let open = (found.is_err())
                .then(|| inner.missing(goal))
                .flatten()
                .filter(|u| known(u).is_none());
            let used = inner.used.take().expect("a list").into_inner();
            match (found, open) {
                (Err(_), Some(u)) if stack.len() < DEEP => stack.extend([last, u]),
                (found, _) => {
                    let value = found.ok().map(|v| (v, used));
                    if value.is_none() {
                        // Nothing that rests on this has a value either.
                        for u in stack.drain(..) {
                            self.model.unrolled.borrow_mut().insert(u, None);
                        }
                    }
                    self.model.unrolled.borrow_mut().insert(last, value);
                }
            }
        }
        known(&goal).flatten().ok_or_else(unknown)
    }

    /// Gives variables a value.
    pub(super) fn assume(&mut self, vars: &[Id], values: &[Value]) {
        let pairs = vars.iter().copied().zip(values.iter().cloned());
        self.locals.extend(pairs);
    }

    /// Whether the conditions of a rule hold, or the first that this cannot tell.
    fn applies(&mut self, rule: &Rule) -> Result<bool, (Expr, Error)> {
        for &e in &rule.when {
            if self.expr(e).map_err(|why| (e, why))?.is_zero() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The application of a function with a rule that something has no value for want of:
    /// the first one that no condition makes needless.
    fn missing(&self, goal: Item) -> Option<Use> {
        let mut at = goal;
        let mut parts = Vec::new();
        let open = |i: &Item| self.open.contains(&code(*i));
        loop {
            if let Some((c, arms)) = self.conditional(at) {
                at = match self.condition(c) {
                    Some(holds) => arms[usize::from(!holds)],
                    None => Item::Expr(c),
                };
                continue;
            }
            parts.clear();
            parts_of(self.cx, self.store, at, &mut parts);
            if let Some(&next) = parts.iter().find(|i| open(i)) {
                at = next;
                continue;
            }
            let Item::Term(t) = at else { return None };
            let term = self.store.get(t);
            let Op::Apply(f) = term.op else { return None };
            let args = term.args.iter().map(|a| self.terms.get(a).cloned());
            return Some((f, args.collect::<Option<_>>()?))
                .filter(|u| self.model.rule(u.0).is_some());
        }
    }

    /// The condition and arms of a conditional.
    fn conditional(&self, i: Item) -> Option<(u32, [Item; 2])> {
        match i {
            Item::Term(t) => {
                let term = self.store.get(t);
                let Op::If(c) = term.op else { return None };
                Some((c.index(), [term.args[0], term.args[1]].map(Item::Term)))
            }
            Item::Expr(e) if self.store.leaves.contains_key(&e) => None,
            Item::Expr(e) => {
                let n = self.cx.node(e);
                (n.op == OpCode::Select).then(|| (n.a, [n.b, n.c].map(Item::Expr)))
            }
        }
    }

    /// The truth of a condition, once it was asked for and if there is one.
    fn condition(&self, c: u32) -> Option<bool> {
        self.exprs.get(&c).map(|v| !v.is_zero())
    }

    /// The applications of functions with rules that had to have a value.
    pub(super) fn by_rules(&self) -> Vec<Id> {
        let mut out: Vec<Id> = (self.terms.keys().copied())
            .filter(
                |&t| matches!(self.store.get(t).op, Op::Apply(f) if self.model.rule(f).is_some()),
            )
            .collect();
        out.sort_unstable();
        out
    }

    /// The value of a function by the table of the model.
    fn listed(&self, f: u32, args: &Vec<Value>) -> Result<Value, Error> {
        let known = self.model.functions.get(&f);
        match known
            .and_then(|m| m.get(args))
            .or(self.model.others.get(&f))
        {
            Some(v) => Ok(v.clone()),
            None => default(self.sorts, self.store.functions[f as usize].result),
        }
    }

    /// Whether a formula holds for all values that the variables have in a test: integers this
    /// close to zero, and words that are few.
    #[cfg(test)]
    fn tried(&self, q: u32, args: &[&Value]) -> Result<Value, Error> {
        const NEAR: i64 = 4;
        let q = &self.store.quantifiers[q as usize];
        let mut pools: Vec<Vec<Value>> = Vec::new();
        for &v in &q.vars {
            let sort = self.store.sort(v);
            pools.push(match (sort, self.sorts.count(sort)) {
                (Sort::Int, _) => (-NEAR..=NEAR).map(|k| Value::Number(k.into())).collect(),
                (Sort::Bool | Sort::Word(_), Some(n @ ..=8)) => {
                    (0..n).filter_map(|k| nth(self.sorts, sort, k)).collect()
                }
                _ => return Err(unknown()),
            });
        }
        let mut sure = true;
        for k in 0..pools.iter().map(Vec::len).product() {
            let mut inner = Evaluator::new(self.cx, self.store, self.sorts, self.model);
            inner.declared_only = true;
            for (&t, &v) in q.mentions.iter().zip(args) {
                if let Op::Word(e) = self.store.get(t).op {
                    inner.exprs.insert(e.index(), v.bits().expect("a word"));
                }
                inner.locals.insert(t, v.clone());
            }
            let mut k = k;
            for (&t, pool) in q.vars.iter().zip(&pools) {
                inner.locals.insert(t, pool[k % pool.len()].clone());
                k /= pool.len();
            }
            match inner.expr(q.body) {
                Ok(v) if v.is_zero() => return Ok(Value::truth(false)),
                Ok(_) => {}
                Err(Error::Unsupported(_)) => sure = false,
                Err(e) => return Err(e),
            }
        }
        sure.then(|| Value::truth(true)).ok_or_else(unknown)
    }

    /// What a quantified term says of the model, given one that is as true.
    pub(super) fn formula(&mut self, old: Id, new: Id) -> Result<Formula, Error> {
        let term = self.store.get(old);
        let Op::Forall(q) = term.op else {
            unreachable!("a quantified formula")
        };
        let args: Result<Vec<_>, _> = term.args.iter().map(|&a| self.term(a)).collect();
        Ok(((q, args?), self.term(new)? == Value::truth(true)))
    }

    /// The truth of a quantified formula, if the model tells it.
    fn said(&self, q: u32, args: &[&Value]) -> Option<Value> {
        if self.model.quantifiers.is_empty() {
            return None;
        }
        let key = (q, args.iter().map(|&v| v.clone()).collect());
        self.model.quantifiers.get(&key).copied().map(Value::truth)
    }

    fn done(&self, i: Item) -> bool {
        let known = match i {
            Item::Term(t) => self.terms.contains_key(&t),
            Item::Expr(e) => self.exprs.contains_key(&e),
        };
        known || self.open.contains(&code(i))
    }

    fn run(&mut self, goal: Item) -> Result<(), Error> {
        let mut stack = vec![(goal, false)];
        let mut parts = Vec::new();
        while let Some((item, ready)) = stack.pop() {
            if self.done(item) {
                continue;
            }
            let mut whole = true;
            if let Some((c, arms)) = self.conditional(item) {
                // Only one arm counts, and the other may have no value.
                let c = Item::Expr(c);
                if !self.done(c) {
                    stack.extend([(item, false), (c, false)]);
                    continue;
                }
                let Item::Expr(e) = c else { unreachable!() };
                if let Some(holds) = self.condition(e) {
                    let arm = arms[usize::from(!holds)];
                    if !self.done(arm) {
                        stack.extend([(item, false), (arm, false)]);
                        continue;
                    }
                }
                whole = false;
            } else {
                parts.clear();
                parts_of(self.cx, self.store, item, &mut parts);
                if !ready {
                    stack.push((item, true));
                    stack.extend(parts.iter().map(|&p| (p, false)));
                    continue;
                }
                whole &= !parts.iter().any(|&p| self.open.contains(&code(p)));
            }
            let found = match item {
                Item::Term(t) => {
                    let v = if whole { self.apply(t) } else { self.arm(t) };
                    v.map(|v| {
                        self.terms.insert(t, v);
                    })
                }
                Item::Expr(e) => {
                    let v = if whole { self.node(e) } else { self.decided(e) };
                    v.map(|v| {
                        self.exprs.insert(e, v);
                    })
                }
            };
            match found {
                Err(Error::Unsupported(_)) => {
                    self.open.insert(code(item));
                }
                found => found?,
            }
        }
        Ok(())
    }

    /// The arm of a conditional term that counts.
    fn arm(&self, t: Id) -> Result<Value, Error> {
        let term = self.store.get(t);
        let Op::If(c) = term.op else {
            return Err(unknown());
        };
        let c = self.exprs.get(&c.index()).ok_or_else(unknown)?;
        let arm = term.args[usize::from(c.is_zero())];
        self.terms.get(&arm).cloned().ok_or_else(unknown)
    }

    /// The value of an operation that one part decides, whatever the others are.
    fn decided(&self, e: u32) -> Result<BitVec, Error> {
        if self.store.leaves.contains_key(&e) {
            return Err(unknown());
        }
        let n = self.cx.node(e);
        let of = |x: u32| self.exprs.get(&x);
        match n.op {
            OpCode::And | OpCode::Or if self.cx.wid(e) == 1 => {
                let end = BitVec::from_bool(n.op == OpCode::Or);
                let decides = |x| of(x) == Some(&end);
                (decides(n.a) || decides(n.b)).then_some(end)
            }
            OpCode::Select => {
                let holds = self.condition(n.a);
                holds.and_then(|h| of(if h { n.b } else { n.c }).copied())
            }
            _ => None,
        }
        .ok_or_else(unknown)
    }

    fn node(&self, e: u32) -> Result<BitVec, Error> {
        let truth = |v| Ok(BitVec::from_bool(v));
        match self.store.leaves.get(&e) {
            Some(Leaf::Term(t)) => return self.terms[t].bits().ok_or_else(unknown),
            Some(&Leaf::Atom(a)) => {
                return match &self.store.atoms[a as usize].0 {
                    Atom::Below { row, bound, strict } => {
                        let row = &self.store.rows[*row as usize];
                        let items = row.terms.iter().map(|(t, k)| (&self.terms[t], k));
                        let o = match self.total(items, &bound.neg())? {
                            Value::Number(x) => x.sign(),
                            x => reals::sign(&x).ok_or_else(unknown)?,
                        };
                        truth(o.is_lt() || !strict && o.is_eq())
                    }
                    Atom::Same(x, y) => truth(self.terms[x] == self.terms[y]),
                    Atom::Test(c, x) => match &self.terms[x] {
                        Value::Data(d) => truth(*c == d.constructor),
                        _ => Err(unknown()),
                    },
                    Atom::Truth(x) => self.terms[x].bits().ok_or_else(unknown),
                };
            }
            None => {}
        }
        if self.cx.node(e).op == OpCode::Sym {
            let w = crate::Width::new(self.cx.wid(e))?;
            #[cfg(test)]
            if self.declared_only && !self.model.words.contains_key(&e) {
                return Err(unknown());
            }
            return Ok(self.model.words.get(&e).copied().unwrap_or(BitVec::zero(w)));
        }
        self.cx.eval_node(e, |c| self.exprs[&c], |_, _| None)
    }

    /// The sum of multiples of numbers and a constant.
    fn total<'v>(
        &self,
        items: impl Iterator<Item = (&'v Value, &'v Rat)> + Clone,
        constant: &Rat,
    ) -> Result<Value, Error> {
        let mut sum = constant.clone();
        for (v, k) in items.clone() {
            match v {
                Value::Number(x) => sum = sum.add(&x.mul(k)),
                Value::Real(_) => return reals::sum(items, constant).ok_or_else(unknown),
                _ => return Err(unknown()),
            }
        }
        Ok(Value::Number(sum))
    }

    fn apply(&self, t: Id) -> Result<Value, Error> {
        #[cfg(test)]
        if let Some(v) = self.locals.get(&t) {
            return Ok(v.clone());
        }
        let term = self.store.get(t);
        let args: Vec<&Value> = term.args.iter().map(|a| &self.terms[a]).collect();
        let number = |i: usize| args[i].number().ok_or_else(unknown);
        let int = |i: usize| args[i].int().ok_or_else(unknown);
        let default = || default(self.sorts, term.sort);
        let real = args.iter().any(|v| matches!(v, Value::Real(_)));
        if real {
            // Two of these can be equal and not look so: they are no arguments of functions.
            let v = match &term.op {
                Op::Sum(factors, constant) => reals::sum(args.into_iter().zip(factors), constant),
                Op::Product => reals::product(&args),
                Op::Divide => reals::quotient(args[0], args[1]),
                Op::Floor => reals::floor(args[0]).map(|k| Value::Number(k.into())),
                // (What is not found is not known.)
                Op::Forall(q) => self.said(*q, &args),
                _ => None,
            };
            return v.ok_or_else(unknown);
        }
        Ok(match &term.op {
            Op::Word(e) => Value::word(&self.exprs[&e.index()]),
            #[cfg(test)]
            Op::Witness(_) | Op::Part(_) if self.declared_only => return Err(unknown()),
            Op::Variable(_) | Op::Witness(_) | Op::Part(_) => match self.model.constants.get(&t) {
                Some(v) => v.clone(),
                None => default()?,
            },
            Op::Apply(f) => {
                if let Some(body) = self.model.definitions.get(f) {
                    return self.defined(body, &args);
                }
                let key: Vec<Value> = args.iter().map(|&v| v.clone()).collect();
                if self.model.rules.contains_key(f) {
                    return self.by_rule(*f, key);
                }
                self.listed(*f, &key)?
            }
            Op::If(_) => unreachable!("an arm of it"),
            Op::Number(x) => Value::Number(x.clone()),
            Op::Sum(factors, constant) => self.total(args.into_iter().zip(factors), constant)?,
            Op::Product => {
                let factors: Result<Vec<&Rat>, _> = (0..args.len()).map(number).collect();
                Value::Number(Rat::product(factors?).ok_or_else(unknown)?)
            }
            Op::Quotient => {
                let (x, y) = (int(0)?, int(1)?);
                // The reader never lets a zero divisor decide anything.
                Value::Number(if y.is_zero() {
                    Rat::ZERO
                } else {
                    x.euclid(y).0.into()
                })
            }
            Op::Divide => {
                let (x, y) = (number(0)?, number(1)?);
                Value::Number(if y.is_zero() { Rat::ZERO } else { x.div(y) })
            }
            Op::Floor => Value::Number(number(0)?.floor().into()),
            Op::Select => match args[0] {
                Value::Array(a) => a.cells.get(args[1]).unwrap_or(&a.rest).clone(),
                _ => return Err(unknown()),
            },
            Op::Store => {
                let Value::Array(a) = args[0] else {
                    return Err(unknown());
                };
                let (index, _) = self.sorts.cells(term.sort).ok_or_else(unknown)?;
                let mut cells = a.cells.clone();
                cells.insert(args[1].clone(), args[2].clone());
                array(self.sorts, index, a.rest.clone(), cells)
            }
            Op::Fill => Value::Array(Rc::new(Cells {
                rest: args[0].clone(),
                cells: BTreeMap::new(),
            })),
            Op::Construct(c) => Value::data(*c, args.into_iter().cloned().collect()),
            Op::Field(c, i) => match args[0] {
                Value::Data(d) if d.constructor == *c => d.args[*i as usize].clone(),
                x => match self.model.fields.get(&(*c, *i, x.clone())) {
                    Some(v) => v.clone(),
                    None => default()?,
                },
            },
            Op::FromWord(signed) => {
                let v = args[0].bits().ok_or_else(unknown)?;
                Value::Number(integer(&v, *signed).into())
            }
            Op::ToWord => {
                let w = term.sort.width().ok_or_else(unknown)?;
                Value::word(&residue(int(0)?, w))
            }
            Op::Round => {
                let Sort::Float(f) = term.sort else {
                    return Err(unknown());
                };
                let mode = args[0].bits().ok_or_else(unknown)?.limbs()[0] as usize;
                let mode = *RoundingMode::ALL.get(mode).ok_or_else(unknown)?;
                let x = args[1].number().ok_or_else(unknown)?;
                Value::word(&super::floats::rounded(f, mode, x).ok_or_else(unknown)?)
            }
            Op::FloatValue => {
                let (v, sort) = (
                    args[0].bits().ok_or_else(unknown)?,
                    self.store.sort(term.args[0]),
                );
                let Sort::Float(f) = sort else {
                    return Err(unknown());
                };
                // An infinity or a NaN has another function around it.
                let special = f.test(crate::fp::FpTest::Nan, &v)?
                    || f.test(crate::fp::FpTest::Infinite, &v)?;
                if special {
                    Value::Number(Rat::ZERO)
                } else {
                    Value::Number(number_of(&Rational::finite(f, &v).ok_or_else(unknown)?))
                }
            }
            Op::Letters(x) => Value::Text(x.to_vec().into()),
            Op::Abstract(k) => Value::Element(*k),
            Op::Text(op) => {
                text::evaluate(self.store, *op, &term.args, &args).ok_or_else(unknown)?
            }
            #[cfg(test)]
            Op::Forall(q) if self.declared_only => self.tried(*q, &args)?,
            Op::Forall(q) => self.said(*q, &args).ok_or_else(unknown)?,
            Op::Bound(_) => (self.locals.get(&t))
                .or_else(|| self.model.constants.get(&t))
                .ok_or_else(unknown)?
                .clone(),
        })
    }
}

impl Model {
    /// The truth of every atom and the words of other terms, as the solver around this
    /// one keeps them.
    pub(super) fn symbols(
        &self,
        cx: &mut Context,
        store: &Store,
        sorts: &Sorts,
        roots: &[Expr],
    ) -> Result<crate::prove::Model, Error> {
        let mut out = Vec::new();
        let all: Vec<SymbolId> = cx.symbols_in(roots)?;
        let expr = |&s: &SymbolId| cx.symbol_key(s).and_then(|k| cx.find_symbol(k));
        let exprs: Vec<_> = all.iter().filter_map(expr).collect();
        let mut eval = Evaluator::new(cx, store, sorts, self);
        let mut values = Vec::with_capacity(exprs.len());
        for &e in &exprs {
            values.push(match eval.expr(e) {
                // Whether an undecided formula holds makes no difference.
                Err(Error::Unsupported(_)) => BitVec::zero(cx.width(e)?),
                v => v?,
            });
        }
        for (e, v) in exprs.into_iter().zip(values) {
            // The others may occur only inside terms, and are added below.
            if store.leaves.contains_key(&e.index()) {
                let s = cx.symbol_id(e)?.expect("a symbol");
                out.push((cx.symbol_key(s).expect("a symbol").clone(), v));
            }
        }
        for (&e, &v) in &self.words {
            let s = cx.symbol_id(cx.handle(e))?.expect("a symbol");
            out.push((cx.symbol_key(s).expect("a symbol").clone(), v));
        }
        Ok(out)
    }

    pub(super) fn set(&mut self, constant: Id, v: Value) {
        self.constants.insert(constant, v);
        self.unrolled.get_mut().clear();
    }

    /// Gives a constant a value, in place of the one it had.
    pub(super) fn suppose(&mut self, t: Id, v: Value) {
        self.constants.insert(t, v);
    }

    pub(super) fn set_rules(&mut self, rules: &[Rc<Rule>]) {
        self.rules = (rules.iter()).map(|r| (r.function, Rc::clone(r))).collect();
        self.unrolled.get_mut().clear();
    }

    /// The work done for values by rules since this was asked last.
    pub(super) fn steps(&self) -> usize {
        self.steps.take() * STEP
    }

    pub(super) fn rule(&self, f: u32) -> Option<&Rc<Rule>> {
        self.rules.get(&f)
    }

    /// In the order of their formulas.
    pub(super) fn rules(&self) -> impl Iterator<Item = &Rc<Rule>> {
        let mut all: Vec<&Rc<Rule>> = self.rules.values().collect();
        all.sort_unstable_by_key(|r| r.by);
        all.into_iter()
    }

    /// The arguments whose values that of a function with a rule rests on, itself first.
    pub(super) fn unrolled(&self, f: u32, args: &[Value], most: usize) -> Vec<Use> {
        let known = self.unrolled.borrow();
        let mut out = vec![(f, args.to_vec())];
        let mut i = 0;
        while let Some(u) = out.get(i) {
            i += 1;
            let rests = known.get(u).and_then(Option::as_ref);
            for next in rests.map_or(&[][..], |v| &v.1) {
                if out.len() < most && !out.contains(next) {
                    out.push(next.clone());
                }
            }
        }
        out
    }

    /// What the table of a function has for some arguments.
    pub(super) fn tabled(&self, f: u32, args: &[Value]) -> Option<&Value> {
        self.functions.get(&f)?.get(args)
    }

    /// Whether the rule of a function says what it is for some arguments.
    pub(super) fn applies(
        &self,
        f: u32,
        args: &[Value],
        cx: &Context,
        store: &Store,
        sorts: &Sorts,
    ) -> bool {
        let rule = &self.rules[&f];
        let mut eval = Evaluator::new(cx, store, sorts, self);
        eval.assume(&rule.vars, args);
        matches!(eval.applies(rule), Ok(true))
    }

    /// The table of a function where its rule does not apply.
    pub(super) fn beside(&self, f: u32, cx: &Context, store: &Store, sorts: &Sorts) -> Vec<Row> {
        let rule = &self.rules[&f];
        let mut out: Vec<Row> = Vec::new();
        for (args, v) in self.function(f) {
            let mut eval = Evaluator::new(cx, store, sorts, self);
            eval.assume(&rule.vars, args);
            if matches!(eval.applies(rule), Ok(false)) {
                out.push((args.clone(), v.clone()));
            }
        }
        out.sort_unstable();
        out
    }

    pub(super) fn set_function(&mut self, f: u32, args: Vec<Value>, v: Value) {
        self.functions.entry(f).or_default().insert(args, v);
        self.unrolled.get_mut().clear();
    }

    pub(super) fn define(&mut self, bodies: &IdMap<u32, Body>) {
        let bodies = bodies.iter().map(|(&f, body)| (f, body.clone()));
        self.definitions.extend(bodies);
    }

    /// The term that gives a function its values, if there is one.
    pub(super) fn definition(&self, f: u32) -> Option<&Body> {
        self.definitions.get(&f)
    }

    pub(super) fn definitions(&self) -> &IdMap<u32, Body> {
        &self.definitions
    }

    pub(super) fn set_formulas(&mut self, known: Vec<Formula>) {
        self.quantifiers.extend(known);
    }

    pub(super) fn constant(&self, sorts: &Sorts, t: Id, sort: Sort) -> Result<Value, Error> {
        match self.constants.get(&t) {
            Some(v) => Ok(v.clone()),
            None => default(sorts, sort),
        }
    }

    /// The value of a symbol the script itself declared.
    pub(super) fn symbol(&self, e: u32, w: crate::Width) -> BitVec {
        self.words.get(&e).copied().unwrap_or(BitVec::zero(w))
    }

    /// What a function gives where nothing else is said.
    pub(super) fn otherwise(&self, sorts: &Sorts, f: u32, result: Sort) -> Result<Value, Error> {
        match self.others.get(&f) {
            Some(v) => Ok(v.clone()),
            None => default(sorts, result),
        }
    }

    pub(super) fn universe(&self) -> &HashMap<Sort, u32> {
        &self.universe
    }

    /// The number of elements of an uninterpreted sort.
    pub(super) fn elements(&self, sort: Sort) -> u32 {
        self.universe.get(&sort).copied().unwrap_or(0).max(1)
    }

    /// The most common value of each function is what it gives elsewhere.
    fn generalize(&mut self) {
        for (&f, rows) in &self.functions {
            let mut count: HashMap<&Value, usize> = HashMap::new();
            for v in rows.values() {
                *count.entry(v).or_default() += 1;
            }
            let best = (count.into_iter()).max_by(|(v, n), (w, m)| n.cmp(m).then(w.cmp(v)));
            if let Some((v, _)) = best {
                self.others.insert(f, v.clone());
            }
        }
    }

    pub(super) fn set_word(&mut self, symbol: Expr, v: BitVec) {
        self.words.insert(symbol.index(), v);
    }

    pub(super) fn function(&self, f: u32) -> impl Iterator<Item = (&Vec<Value>, &Value)> {
        self.functions.get(&f).into_iter().flatten()
    }
}

/// How a value is written as a term.
pub(super) fn write(sorts: &Sorts, sort: Sort, v: &Value, out: &mut String) {
    use std::fmt::Write;
    // Pending pieces: a value, or text to add between values.
    enum Piece<'a> {
        Value(Sort, &'a Value),
        Text(String),
    }
    let mut stack = vec![Piece::Value(sort, v)];
    while let Some(p) = stack.pop() {
        let (sort, v) = match p {
            Piece::Text(t) => {
                out.push_str(&t);
                continue;
            }
            Piece::Value(s, v) => (s, v),
        };
        match v {
            Value::Word(..) => {
                let v = v.bits().expect("a word");
                out.push_str(&super::word_text(sort, &v));
            }
            Value::Number(x) => out.push_str(&x.text(sort == Sort::Real)),
            Value::Real(x) => out.push_str(&x.text()),
            Value::Text(x) => out.push_str(&text::quote(x)),
            Value::Element(k) => {
                let _ = write!(out, "(as @v{k} {})", sorts.text(sort));
            }
            Value::Data(d) => {
                let args = &d.args;
                let made = &sorts.constructors[d.constructor as usize];
                let mut name = super::quoted(&made.name);
                // A constructor of a datatype with parameters needs its sort.
                if sorts.data[made.data as usize].name.starts_with('(') {
                    name = format!("(as {name} {})", sorts.text(sort));
                }
                if args.is_empty() {
                    out.push_str(&name);
                    continue;
                }
                let _ = write!(out, "({name}");
                stack.push(Piece::Text(")".into()));
                for (a, f) in args.iter().zip(&made.fields).rev() {
                    stack.push(Piece::Value(f.1, a));
                    stack.push(Piece::Text(" ".into()));
                }
            }
            Value::Array(a) => {
                let (index, element) = sorts.cells(sort).expect("an array sort");
                out.push_str(&"(store ".repeat(a.cells.len()));
                let _ = write!(out, "((as const {}) ", sorts.text(sort));
                for (i, v) in a.cells.iter().rev() {
                    stack.push(Piece::Text(")".into()));
                    stack.push(Piece::Value(element, v));
                    stack.push(Piece::Text(" ".into()));
                    stack.push(Piece::Value(index, i));
                    stack.push(Piece::Text(" ".into()));
                }
                stack.push(Piece::Text(")".into()));
                stack.push(Piece::Value(element, &a.rest));
            }
        }
    }
}

/// An operator, the sort of its application, and that of the first argument.
type Kind = (Symbol, Sort, Option<Sort>);

impl Engine<'_, '_> {
    pub(super) fn number_value(&self, t: Id) -> Rat {
        let (parts, constant) = self.store.parts(t);
        parts.iter().fold(constant, |sum, (t, k)| {
            let v = self.column_value(*t);
            sum.add(&v.mul(k))
        })
    }

    pub(super) fn key(&self, n: u32) -> Key {
        let t = self.term(n);
        let sort = self.store.sort(t);
        if sort.is_number() {
            Key::Number(self.number_value(t))
        } else if let (true, Some(e)) = (sort != Sort::Bool, self.store.known_expr(t)) {
            Key::Word(self.word_value(e))
        } else {
            Key::Class(self.graph.root(n))
        }
    }

    /// Gives unrelated numbers under other operators different values.
    fn spread(&mut self, relevant: &Relevant) -> Result<(), Stop> {
        let mut wanted = Vec::new();
        let mut seen = IdSet::default();
        for &t in &relevant.terms {
            let (true, Some(n)) = (self.store.sort(t).is_number(), self.node(t)) else {
                continue;
            };
            let used = |&p: &u32| !matches!(self.graph.symbol(p), Symbol::Times | Symbol::Over);
            if !self.graph.parents(n).iter().any(used) || !seen.insert(self.graph.root(n)) {
                continue;
            }
            for (u, _) in self.store.parts(t).0 {
                wanted.extend(self.column_of(u));
            }
        }
        wanted.sort_unstable();
        wanted.dedup();
        self.simplex.spread(&wanted, &mut self.budget)?;
        self.settle_numbers();
        Ok(())
    }

    /// What an application is of, and the sorts that says it for: arrays of all sorts have the
    /// same operators.
    fn kind(&self, n: u32) -> Kind {
        let sort = |n: u32| self.store.sort(self.terms[n as usize]);
        (
            self.graph.symbol(n),
            sort(n),
            self.graph.args(n).first().map(|&a| sort(a)),
        )
    }

    /// Two applications whose arguments have the same values must be equal. Where only
    /// the values agree, not the classes, the search decides whether they are the same.
    fn combine(&mut self, relevant: &Relevant, round: &mut Round) -> Result<(), Stop> {
        let mut table: HashMap<(Kind, Vec<Key>), u32> = HashMap::new();
        let mut words: IdMap<u32, (u32, BitVec)> = IdMap::default();
        for &t in &relevant.terms {
            let Some(n) = self.node(t) else { continue };
            self.budget.charge(1)?;
            if self.store.sort(t) != Sort::Bool
                && let Key::Word(v) = self.key(n)
            {
                // Equal nodes need equal words.
                let &mut (m, w) = words.entry(self.graph.root(n)).or_insert((n, v));
                if v != w {
                    let unless = self.graph.explain(&[(m, n)]);
                    let e = self.store.same(self.cx, self.terms[m as usize], t)?;
                    round.lemmas.push(super::engine::Lemma {
                        any: vec![e],
                        unless,
                    });
                }
            }
            let symbol = self.graph.symbol(n);
            let args = self.graph.args(n);
            // (What products are of factors with these values is for others to say.)
            if args.is_empty()
                || matches!(
                    symbol,
                    Symbol::Leaf | Symbol::Value | Symbol::Times | Symbol::Over
                )
            {
                continue;
            }
            let keys = args.iter().map(|&a| self.key(a)).collect();
            let m = *table.entry((self.kind(n), keys)).or_insert(n);
            if self.graph.root(m) != self.graph.root(n) {
                self.distinguish(m, n, round)?;
            }
        }
        Ok(())
    }

    /// Asks whether the arguments of two applications that look alike are equal.
    fn distinguish(&mut self, m: u32, n: u32, round: &mut Round) -> Result<bool, Stop> {
        let pairs: Vec<_> = (self.graph.args(m).iter().copied())
            .zip(self.graph.args(n).iter().copied())
            .filter(|&(a, b)| self.graph.root(a) != self.graph.root(b))
            .collect();
        let mut any = false;
        for (a, b) in pairs {
            let e = (self.store).same(self.cx, self.terms[a as usize], self.terms[b as usize])?;
            // Not where the search has already decided that they differ.
            if self.cx.as_const(e)?.is_none() && !self.denied_already(e) {
                round.prefer.push(e);
                any = true;
                self.compare_numbers(a, b, e, round)?;
            }
        }
        Ok(any)
    }

    /// Words that differ stand for different integers. Said of two words, that spares the
    /// search their bits.
    fn compare_numbers(&mut self, a: u32, b: u32, e: Expr, round: &mut Round) -> Result<(), Stop> {
        let of = |n: u32| self.store.find(&Op::FromWord(false), &[self.term(n)]);
        let (Some(x), Some(y)) = (of(a), of(b)) else {
            return Ok(());
        };
        let same = self.store.same(self.cx, x, y)?;
        let (not, differ) = (self.cx.un(UnOp::Not, e)?, self.cx.un(UnOp::Not, same)?);
        round.lemma(vec![e, differ]);
        round.lemma(vec![not, same]);
        Ok(())
    }

    /// Checks a complete assignment against the remaining theories.
    pub(super) fn refine(&mut self) -> Result<Refined, Stop> {
        let mut round = Round::default();
        self.settle_numbers();
        let relevant = self.relevant()?;
        if self.way.ruled && !self.rules(&relevant)?.iter().any(|r| r.returns) {
            return Err(incomplete());
        }
        self.integers(&relevant, &mut round)?;
        if !round.is_empty() {
            return Ok(Refined::Round(round));
        }
        self.floats(&relevant, &mut round)?;
        if !round.is_empty() {
            return Ok(Refined::Round(round));
        }
        self.spread(&relevant)?;
        self.combine(&relevant, &mut round)?;
        self.data(&relevant, &mut round)?;
        let shapes = self.arrays(&relevant, &mut round)?;
        if !round.is_empty() {
            if self.way.eager && round.lemmas.is_empty() {
                let mut more = Round::default();
                self.quantify(&relevant, &shapes, false, &mut more)?;
                round.lemmas = more.lemmas;
            }
            return Ok(Refined::Round(round));
        }
        if !self.store.quantifiers.is_empty() && (!self.way.hasty || self.waited < PATIENCE) {
            // Of instances there may be no end, so what is known of products comes first.
            self.products(&relevant, false, &mut round)?;
            if !round.is_empty() {
                self.waited += 1;
                return Ok(Refined::Round(round));
            }
        }
        self.waited = 0;
        self.quantify(&relevant, &shapes, true, &mut round)?;
        if !round.is_empty() {
            return Ok(Refined::Round(round));
        }
        let texts = self.texts(&relevant, &mut round)?;
        if !round.is_empty() {
            return Ok(Refined::Round(round));
        }
        let mut model = self.build(&relevant, &shapes, &texts, &mut round)?;
        if !round.is_empty() {
            return Ok(Refined::Round(round));
        }
        if self.way.ruled {
            let rules = self.rules(&relevant)?;
            if !rules.is_empty() {
                model.set_rules(&rules);
                self.unroll(&relevant, &model, &mut round)?;
                self.budget.charge(model.steps())?;
                if !round.is_empty() {
                    return Ok(Refined::Round(round));
                }
            }
        }
        // Integers alone are found sooner by trying factors, so curves are asked now and then
        // before that. But instances rest on what is known by now, and that should be as much
        // as there is.
        let late = self.store.quantifiers.is_empty()
            && !self.rounds.is_multiple_of(CURVES)
            && (relevant.terms.iter()).all(|&t| self.store.sort(t) != Sort::Real);
        if self.satisfies(&model)?
            || !late && self.curves(&relevant, Some(&mut model), &mut round)?
        {
            debug_assert!(
                model.constants.iter().all(|(&t, v)| {
                    self.store.sort(t) != Sort::Int || v.number().is_some_and(Rat::is_int)
                }),
                "an integer in parts"
            );
            if self.confirm(&relevant, &shapes, &mut model, &mut round)? {
                return Ok(Refined::Model(Box::new(model)));
            }
            return Ok(Refined::Round(round));
        }
        if !round.is_empty() {
            return Ok(Refined::Round(round));
        }
        self.products(&relevant, true, &mut round)?;
        if !round.is_empty() {
            return Ok(Refined::Round(round));
        }
        if late && self.curves(&relevant, Some(&mut model), &mut round)? {
            return Ok(Refined::Model(Box::new(model)));
        }
        if !round.is_empty() {
            return Ok(Refined::Round(round));
        }
        let mut eval = Evaluator::new(self.cx, self.store, self.sorts, &model);
        let mut wrong = Vec::new();
        for &(a, value) in &relevant.atoms {
            let e = self.store.atoms[a as usize].1;
            if eval.expr(e).is_ok_and(|v| v.is_zero() == value)
                && let Some(l) = self.known_literal(e.index())
            {
                wrong.push(if value { l } else { !l });
            }
        }
        Ok(Refined::Stuck(wrong))
    }

    pub(super) fn satisfies(&mut self, model: &Model) -> Result<bool, Stop> {
        let mut eval = Evaluator::new(self.cx, self.store, self.sorts, model);
        for &e in &self.roots {
            match eval.expr(e) {
                Ok(v) if !v.is_zero() => {}
                Ok(_) | Err(Error::Unsupported(_)) => return Ok(false),
                Err(e) => return Err(e.into()),
            }
        }
        // An instance can fail through a product, which the search only takes for a number.
        if !self.instances.is_empty() {
            for lemma in &self.lemmas {
                let premise = |l: &&(Lit, Option<u32>)| l.1.is_none();
                if (lemma.iter().filter(premise)).any(|l| self.value(l.0) != Some(false)) {
                    continue;
                }
                let mut fails = true;
                for e in lemma.iter().filter_map(|l| l.1) {
                    fails &= (eval.expr(self.cx.handle(e))).is_ok_and(|v| v.is_zero());
                }
                if fails {
                    return Ok(false);
                }
            }
        }
        self.budget.charge(eval.size() + model.steps())?;
        Ok(true)
    }

    fn build(
        &mut self,
        relevant: &Relevant,
        shapes: &super::arrays::Shapes,
        texts: &IdMap<u32, Rc<[u32]>>,
        round: &mut Round,
    ) -> Result<Model, Stop> {
        let mut b = Builder {
            values: IdMap::default(),
            used: HashMap::new(),
            next: HashMap::new(),
            rests: IdMap::default(),
        };
        // Elements that have a name keep it.
        b.next
            .extend(self.elements.iter().map(|(&s, &n)| (s, n.into())));
        // Values the search or a theory has settled come first, so new ones avoid them.
        let mut late = Vec::new();
        let mut order: Vec<u32> = Vec::new();
        let mut seen = IdSet::default();
        for &t in &relevant.terms {
            let Some(n) = self.node(t) else { continue };
            let root = self.graph.root(n);
            if !seen.insert(root) {
                continue;
            }
            order.push(n);
            let sort = self.store.sort(t);
            let v = if sort == Sort::Bool {
                let truth = self.graph.root(n) == self.graph.root(super::graph::TRUE);
                Some(Value::truth(truth))
            } else if let Sort::Free(_) = sort {
                let named = (self.graph.value(n)).map(|v| &self.store.get(self.term(v)).op);
                Some(Value::Element(match named {
                    Some(&Op::Abstract(k)) => k,
                    _ => b.count(sort),
                }))
            } else if sort == Sort::Language {
                // Only its term is ever read.
                Some(Value::Element(root))
            } else if let Some(x) = texts.get(&root) {
                Some(Value::Text(x.clone()))
            } else {
                match self.key(n) {
                    Key::Number(x) => Some(Value::Number(x)),
                    Key::Word(v) => Some(Value::word(&v)),
                    Key::Class(_) => None,
                }
            };
            match v {
                Some(v) => b.set(root, sort, v),
                None => late.push(n),
            }
        }
        // Terms no constructor is known for take values the others leave.
        let mut known = IdMap::default();
        for &n in &late {
            self.budget.charge(1)?;
            self.known_whole(&b, n, &mut known);
        }
        late.sort_by_key(|&n| (!known[&self.graph.root(n)], self.graph.value(n).is_none()));
        for n in late {
            self.composite(&mut b, n, shapes)?;
        }
        let mut model = Model::default();
        for (e, bits) in &self.circuit_symbols() {
            model.words.insert(*e, *bits);
        }
        let mut quantified: Vec<(Id, bool)> = Vec::new();
        let mut firsts: HashMap<(Kind, Vec<Value>), u32> = HashMap::new();
        for &t in &relevant.terms {
            let Some(n) = self.node(t) else { continue };
            let v = b.values[&self.graph.root(n)].clone();
            let args: Vec<Value> = (self.graph.args(n).iter())
                .map(|&a| b.values[&self.graph.root(a)].clone())
                .collect();
            if !args.is_empty() && !matches!(self.graph.symbol(n), Symbol::Times | Symbol::Over) {
                let first = *firsts.entry((self.kind(n), args.clone())).or_insert(n);
                if b.values[&self.graph.root(first)] != v {
                    self.distinguish(first, n, round)?;
                    continue;
                }
            }
            match self.store.get(t).op {
                Op::Variable(_) | Op::Witness(_) | Op::Part(_) => {
                    model.constants.insert(t, v);
                }
                Op::Apply(f) => {
                    model.functions.entry(f).or_default().insert(args, v);
                }
                Op::Forall(_) => quantified.push((t, v == Value::truth(true))),
                Op::Field(c, i) if !matches!(&args[0], Value::Data(d) if d.constructor == c) => {
                    let [x] = <[Value; 1]>::try_from(args).expect("one argument");
                    model.fields.insert((c, i, x), v);
                }
                _ => {}
            }
        }
        if quantified.is_empty() {
            return Ok(model);
        }
        model.generalize();
        let free = |(s, &n): (&Sort, &u64)| {
            matches!(s, Sort::Free(_)).then_some((*s, n.try_into().unwrap_or(u32::MAX)))
        };
        model.universe = b.next.iter().filter_map(free).collect();
        let mut found = HashMap::new();
        {
            let mut eval = Evaluator::new(self.cx, self.store, self.sorts, &model);
            for (t, truth) in quantified {
                let term = self.store.get(t);
                let Op::Forall(q) = term.op else {
                    unreachable!("a quantified formula")
                };
                let args: Result<Vec<_>, _> = term.args.iter().map(|&a| eval.term(a)).collect();
                // Two that mention the same values and differ in truth are not of one model.
                if let Ok(args) = args
                    && found
                        .insert((q, args), truth)
                        .is_some_and(|old| old != truth)
                {
                    return Err(super::counterexample::unsure());
                }
            }
        }
        model.quantifiers = found;
        Ok(model)
    }

    /// Notes whether constructors and settled values say all about the value of `n`.
    fn known_whole(&self, b: &Builder, n: u32, known: &mut IdMap<u32, bool>) {
        let mut stack = vec![n];
        while let Some(&n) = stack.last() {
            let root = self.graph.root(n);
            let made = (self.graph.value(n))
                .filter(|&c| matches!(self.graph.symbol(c), Symbol::Construct(_)));
            let whole = match made {
                _ if known.contains_key(&root) => {
                    stack.pop();
                    continue;
                }
                _ if b.values.contains_key(&root) => true,
                None => false,
                Some(c) => {
                    let args = self.graph.args(c).iter();
                    let of = |&a: &u32| known.get(&self.graph.root(a)).copied();
                    if let Some(&a) = args.clone().find(|a| of(a).is_none()) {
                        stack.push(a);
                        continue;
                    }
                    args.clone().all(|a| of(a) == Some(true))
                }
            };
            known.insert(root, whole);
            stack.pop();
        }
    }

    /// Values of arrays and datatypes, from those of what they hold.
    fn composite(
        &mut self,
        b: &mut Builder,
        n: u32,
        shapes: &super::arrays::Shapes,
    ) -> Result<(), Stop> {
        let mut stack = vec![(n, false)];
        let mut open = IdSet::default();
        while let Some((n, ready)) = stack.pop() {
            let root = self.graph.root(n);
            if b.values.contains_key(&root) {
                continue;
            }
            self.budget.charge(1)?;
            let sort = self.store.sort(self.term(n));
            let made = (self.graph.value(n))
                .filter(|&c| matches!(self.graph.symbol(c), Symbol::Construct(_)));
            let shape = shapes.get(&root);
            if !ready {
                if !open.insert(root) {
                    return Err(Stop(Unknown::Unsupported(
                        "a value that contains itself through an array".into(),
                    )));
                }
                stack.push((n, true));
                if let Some(c) = made {
                    stack.extend(self.graph.args(c).iter().map(|&a| (a, false)));
                }
                if let Some(s) = shape {
                    let cells = s.cells.iter().flat_map(|&(i, v)| [i, v]);
                    stack.extend(cells.chain(s.rest).map(|a| (a, false)));
                }
                continue;
            }
            let v = if let Some(c) = made {
                let Symbol::Construct(con) = self.graph.symbol(c) else {
                    unreachable!("a constructor")
                };
                let args = self.graph.args(c).iter();
                let args = args.map(|&a| b.values[&self.graph.root(a)].clone());
                Value::data(con, args.collect())
            } else if let (Some((index, element)), Some(s)) = (self.sorts.cells(sort), shape) {
                let rest = match (s.rest, b.rests.get(&s.group)) {
                    (Some(r), _) => b.values[&self.graph.root(r)].clone(),
                    (None, Some(r)) => r.clone(),
                    (None, None) => {
                        let r = b.fresh(self.sorts, element)?;
                        b.rests.insert(s.group, r.clone());
                        r
                    }
                };
                let at = |n: &u32| b.values[&self.graph.root(*n)].clone();
                let cells = s.cells.iter().map(|(i, v)| (at(i), at(v))).collect();
                array(self.sorts, index, rest, cells)
            } else {
                match self.key(n) {
                    Key::Number(x) => Value::Number(x),
                    Key::Word(v) => Value::word(&v),
                    Key::Class(_) if sort == Sort::Bool => {
                        Value::truth(root == self.graph.root(super::graph::TRUE))
                    }
                    Key::Class(_) => b.fresh(self.sorts, sort)?,
                }
            };
            b.set(root, sort, v);
        }
        Ok(())
    }
}

struct Builder {
    /// By class.
    values: IdMap<u32, Value>,
    used: HashMap<Sort, HashSet<Value>>,
    next: HashMap<Sort, u64>,
    /// What groups of arrays hold almost everywhere.
    rests: IdMap<u32, Value>,
}

impl Builder {
    fn set(&mut self, root: u32, sort: Sort, v: Value) {
        self.used.entry(sort).or_default().insert(v.clone());
        self.values.insert(root, v);
    }

    fn count(&mut self, sort: Sort) -> u32 {
        let n = self.next.entry(sort).or_default();
        *n += 1;
        *n as u32 - 1
    }

    /// A value not used so far, if the sort still has one.
    fn fresh(&mut self, sorts: &Sorts, sort: Sort) -> Result<Value, Stop> {
        let used = self.used.entry(sort).or_default();
        let k = self.next.entry(sort).or_default();
        // Gaps in the numbering are few, and each value used takes one step.
        for _ in 0..used.len() + 64 {
            let v = nth(sorts, sort, *k);
            *k += 1;
            if let Some(v) = v
                && used.insert(v.clone())
            {
                return Ok(v);
            }
        }
        Ok(default(sorts, sort)?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Two trees made separately, where each place has the same part twice.
    #[test]
    fn values_that_share_parts_are_compared_once() {
        let full = |end: u32, depth: usize| {
            (0..depth).fold(Value::data(end, Vec::new()), |v, _| {
                Value::data(2, vec![v.clone(), v])
            })
        };
        assert_eq!(full(0, 100), full(0, 100));
        assert_ne!(full(0, 100), full(1, 100));
        assert!(full(0, 100) < full(1, 100));
        // The first part that differs decides, whatever comes after it.
        let pair = |a: Value, b: Value| Value::data(2, vec![a, b]);
        let [one, two] = [1, 2].map(|k| Value::Number(k.into()));
        let (low, high) = (pair(full(0, 3), two), pair(full(1, 3), one));
        assert!(low < high && high > low);
    }
}
