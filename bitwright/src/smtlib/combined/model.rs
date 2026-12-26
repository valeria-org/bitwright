//! Models: built from what the theories agreed on, and checked by evaluating the
//! assertions from scratch. Only a model that passes is an answer.

use super::big::{Int, Rat};
use super::engine::{Engine, Relevant, Round};
use super::graph::Symbol;
use super::read::{integer, number_of, residue};
use super::sorts::Sorts;
use super::terms::{Atom, Id, Leaf, Op, Sort, Store};
use super::{Stop, text};
use crate::expr::OpCode;
use crate::fp::exact::Rational;
use crate::hash::{IdMap, IdSet};
use crate::prove::Unknown;
use crate::prove::sat::Lit;
use crate::{BitVec, Context, Error, Expr, RoundingMode, SymbolId, UnOp};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) enum Value {
    Word(Vec<u64>, u16),
    Number(Rat),
    Text(Rc<[u32]>),
    /// An element of an uninterpreted sort.
    Element(u32),
    Data(u32, Rc<[Value]>),
    Array(Rc<Cells>),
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

    fn truth(v: bool) -> Self {
        Self::Word(vec![v.into()], 1)
    }
}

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
    /// Fields read from another constructor than theirs.
    fields: HashMap<(u32, u32, Value), Value>,
    /// Symbols of the context that stand for themselves.
    words: IdMap<u32, BitVec>,
}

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
                    return Some(Value::Data(c, args.into()));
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
                return Some(Value::Data(c, args.into()));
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
        Some(Value::Data(c, args?.into()))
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

/// Evaluates terms and expressions in a model by what SMT-LIB says they mean.
pub(super) struct Evaluator<'a> {
    pub(super) cx: &'a Context,
    pub(super) store: &'a Store,
    pub(super) sorts: &'a Sorts,
    pub(super) model: &'a Model,
    terms: IdMap<Id, Value>,
    exprs: IdMap<u32, BitVec>,
    /// What stands for a value that has to exist has none here.
    #[cfg(test)]
    pub(super) declared_only: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Item {
    Term(Id),
    Expr(u32),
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
            #[cfg(test)]
            declared_only: false,
        }
    }

    pub(super) fn term(&mut self, t: Id) -> Result<Value, Error> {
        self.run(Item::Term(t))?;
        Ok(self.terms[&t].clone())
    }

    pub(super) fn expr(&mut self, e: Expr) -> Result<BitVec, Error> {
        self.run(Item::Expr(e.index()))?;
        Ok(self.exprs[&e.index()])
    }

    fn known(&self, i: Item) -> bool {
        match i {
            Item::Term(t) => self.terms.contains_key(&t),
            Item::Expr(e) => self.exprs.contains_key(&e),
        }
    }

    fn run(&mut self, goal: Item) -> Result<(), Error> {
        let mut stack = vec![(goal, false)];
        while let Some((item, ready)) = stack.pop() {
            if self.known(item) {
                continue;
            }
            if ready {
                match item {
                    Item::Term(t) => {
                        let v = self.apply(t)?;
                        self.terms.insert(t, v);
                    }
                    Item::Expr(e) => {
                        let v = self.node(e)?;
                        self.exprs.insert(e, v);
                    }
                }
                continue;
            }
            stack.push((item, true));
            let term = |t: Id| (Item::Term(t), false);
            match item {
                Item::Term(t) => {
                    let term_ = self.store.get(t);
                    stack.extend(term_.args.iter().map(|&a| term(a)));
                    if let Op::Word(e) | Op::If(e) = term_.op {
                        stack.push((Item::Expr(e.index()), false));
                    }
                }
                Item::Expr(e) => match self.store.leaves.get(&e) {
                    Some(&Leaf::Term(t)) => stack.push(term(t)),
                    Some(&Leaf::Atom(a)) => match &self.store.atoms[a as usize].0 {
                        Atom::Below { row, .. } => {
                            let row = &self.store.rows[*row as usize];
                            stack.extend(row.terms.iter().map(|t| term(t.0)));
                        }
                        Atom::Same(x, y) => stack.extend([term(*x), term(*y)]),
                        Atom::Test(_, x) | Atom::Truth(x) => stack.push(term(*x)),
                    },
                    None => {
                        let children = self.cx.node(e).children();
                        stack.extend(children.map(|c| (Item::Expr(c), false)));
                    }
                },
            }
        }
        Ok(())
    }

    fn node(&self, e: u32) -> Result<BitVec, Error> {
        let truth = |v| Ok(BitVec::from_bool(v));
        match self.store.leaves.get(&e) {
            Some(Leaf::Term(t)) => return self.terms[t].bits().ok_or_else(unknown),
            Some(&Leaf::Atom(a)) => {
                return match &self.store.atoms[a as usize].0 {
                    Atom::Below { row, bound, strict } => {
                        let row = &self.store.rows[*row as usize];
                        let mut sum = Rat::ZERO;
                        for (t, k) in &row.terms {
                            sum = sum.add(&self.terms[t].number().ok_or_else(unknown)?.mul(k));
                        }
                        truth(if *strict { sum < *bound } else { sum <= *bound })
                    }
                    Atom::Same(x, y) => truth(self.terms[x] == self.terms[y]),
                    Atom::Test(c, x) => match &self.terms[x] {
                        Value::Data(d, _) => truth(c == d),
                        _ => Err(unknown()),
                    },
                    Atom::Truth(x) => self.terms[x].bits().ok_or_else(unknown),
                };
            }
            None => {}
        }
        if self.cx.node(e).op == OpCode::Sym {
            let w = crate::Width::new(self.cx.wid(e))?;
            return Ok(self.model.words.get(&e).copied().unwrap_or(BitVec::zero(w)));
        }
        self.cx.eval_node(e, |c| self.exprs[&c], |_, _| None)
    }

    fn apply(&self, t: Id) -> Result<Value, Error> {
        let term = self.store.get(t);
        let args: Vec<&Value> = term.args.iter().map(|a| &self.terms[a]).collect();
        let number = |i: usize| args[i].number().ok_or_else(unknown);
        let int = |i: usize| args[i].int().ok_or_else(unknown);
        let default = || default(self.sorts, term.sort);
        Ok(match &term.op {
            Op::Word(e) => Value::word(&self.exprs[&e.index()]),
            #[cfg(test)]
            Op::Witness(_) | Op::Part(_) if self.declared_only => return Err(unknown()),
            Op::Variable(_) | Op::Witness(_) | Op::Part(_) => match self.model.constants.get(&t) {
                Some(v) => v.clone(),
                None => default()?,
            },
            Op::Apply(f) => {
                let known = self.model.functions.get(f);
                let key: Vec<Value> = args.iter().map(|&v| v.clone()).collect();
                match known.and_then(|m| m.get(&key)) {
                    Some(v) => v.clone(),
                    None => default()?,
                }
            }
            Op::If(c) => args[usize::from(self.exprs[&c.index()].is_zero())].clone(),
            Op::Number(x) => Value::Number(x.clone()),
            Op::Sum(factors, constant) => {
                let mut sum = constant.clone();
                for (i, k) in factors.iter().enumerate() {
                    sum = sum.add(&number(i)?.mul(k));
                }
                Value::Number(sum)
            }
            Op::Product => {
                let mut p = Rat::ONE;
                for i in 0..args.len() {
                    p = p.mul(number(i)?);
                }
                Value::Number(p)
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
            Op::Construct(c) => Value::Data(*c, args.into_iter().cloned().collect()),
            Op::Field(c, i) => match args[0] {
                Value::Data(d, fields) if d == c => fields[*i as usize].clone(),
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
            Op::Vague(_) => return Err(unknown()),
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
        let values: Vec<_> = (exprs.iter())
            .map(|&e| eval.expr(e))
            .collect::<Result<_, _>>()?;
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
            Value::Text(x) => out.push_str(&text::quote(x)),
            Value::Element(k) => {
                let _ = write!(out, "(as @v{k} {})", sorts.text(sort));
            }
            Value::Data(c, args) => {
                let made = &sorts.constructors[*c as usize];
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
            if self.graph.parents(n).is_empty() || !seen.insert(self.graph.root(n)) {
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

    /// Two applications whose arguments have the same values must be equal. Where only
    /// the values agree, not the classes, the search decides whether they are the same.
    fn combine(&mut self, relevant: &Relevant, round: &mut Round) -> Result<(), Stop> {
        let mut table: HashMap<(Symbol, Vec<Key>), u32> = HashMap::new();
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
            if args.is_empty() || matches!(symbol, Symbol::Leaf | Symbol::Value) {
                continue;
            }
            let keys = args.iter().map(|&a| self.key(a)).collect();
            let m = *table.entry((symbol, keys)).or_insert(n);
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
            return Ok(Refined::Round(round));
        }
        let texts = self.texts(&relevant, &mut round)?;
        if !round.is_empty() {
            return Ok(Refined::Round(round));
        }
        let model = self.build(&relevant, &shapes, &texts, &mut round)?;
        if !round.is_empty() {
            return Ok(Refined::Round(round));
        }
        if self.satisfies(&model)? {
            return Ok(Refined::Model(Box::new(model)));
        }
        self.products(&relevant, &mut round)?;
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

    fn satisfies(&mut self, model: &Model) -> Result<bool, Stop> {
        let mut eval = Evaluator::new(self.cx, self.store, self.sorts, model);
        for &e in &self.roots {
            match eval.expr(e) {
                Ok(v) if !v.is_zero() => {}
                Ok(_) | Err(Error::Unsupported(_)) => return Ok(false),
                Err(e) => return Err(e.into()),
            }
        }
        self.budget.charge(eval.exprs.len() + eval.terms.len())?;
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
                Some(Value::Element(b.count(sort)))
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
        let mut firsts: HashMap<(Symbol, Vec<Value>), u32> = HashMap::new();
        for &t in &relevant.terms {
            let Some(n) = self.node(t) else { continue };
            let v = b.values[&self.graph.root(n)].clone();
            let args: Vec<Value> = (self.graph.args(n).iter())
                .map(|&a| b.values[&self.graph.root(a)].clone())
                .collect();
            if !args.is_empty() {
                let first = *(firsts.entry((self.graph.symbol(n), args.clone()))).or_insert(n);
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
                Op::Field(c, i) if !matches!(&args[0], Value::Data(d, _) if *d == c) => {
                    let [x] = <[Value; 1]>::try_from(args).expect("one argument");
                    model.fields.insert((c, i, x), v);
                }
                _ => {}
            }
        }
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
                Value::Data(
                    con,
                    args.map(|&a| b.values[&self.graph.root(a)].clone())
                        .collect(),
                )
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
