//! Terms of every sort the word layer has no expressions for. Formulas, words
//! and floats stay expressions of the context. A private symbol there stands
//! for each atom about these terms, and for each word they yield.

use super::big::{Int, LONGEST, Rat};
use crate::hash::IdMap;
use crate::{BinOp, Context, Error, Expr, FpFormat, SymbolKey, UnOp, Width};
use std::collections::HashMap;

pub(super) type Id = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(in crate::smtlib) enum Sort {
    Bool,
    Word(Width),
    Float(FpFormat),
    Rounding,
    Int,
    Real,
    Text,
    Language,
    /// An entry of [`Sorts::arrays`](super::sorts::Sorts).
    Array(u32),
    Free(u32),
    Data(u32),
}

impl Sort {
    /// What applications are told apart by, for an argument of this sort: an integer can also
    /// be where a real is.
    pub(super) fn as_argument(self) -> Self {
        if self == Self::Int { Self::Real } else { self }
    }
}

impl Sort {
    /// Whether the context has expressions of this sort.
    pub(super) fn is_word(self) -> bool {
        matches!(
            self,
            Self::Bool | Self::Word(_) | Self::Float(_) | Self::Rounding
        )
    }

    pub(super) fn is_number(self) -> bool {
        matches!(self, Self::Int | Self::Real)
    }

    /// How many bits an expression of this sort has.
    pub(super) fn width(self) -> Option<Width> {
        match self {
            Self::Bool => Some(Width::W1),
            Self::Word(w) => Some(w),
            Self::Float(f) => Some(f.width()),
            Self::Rounding => Width::new(3).ok(),
            _ => None,
        }
    }
}

/// Operations on strings and regular languages.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum TextOp {
    Concat,
    Length,
    At,
    Substring,
    Contains,
    Prefix,
    Suffix,
    Index,
    Replace,
    ReplaceAll,
    ReplaceRe,
    ReplaceReAll,
    Less,
    LessEqual,
    IsDigit,
    ToCode,
    FromCode,
    ToInt,
    FromInt,
    In,
    Language,
    ReNone,
    ReAll,
    ReAny,
    ReConcat,
    ReUnion,
    ReIntersect,
    ReStar,
    ReComplement,
    ReRange,
    ReLoop(u32, u32),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum Op {
    Word(Expr),
    /// A declared constant, by its place in [`Store::names`].
    Variable(u32),
    /// A constant the solver introduced.
    Witness(u32),
    /// An uninterpreted function, by its place in [`Store::functions`].
    Apply(u32),
    /// The first argument if the condition holds, or the second.
    If(Expr),
    Number(Rat),
    /// Arguments times these factors, plus a constant.
    Sum(Box<[Rat]>, Rat),
    Product,
    /// Integer quotient (rounded so that the remainder is not negative). At a
    /// divisor of zero the reader puts an uninterpreted function around it.
    Quotient,
    Divide,
    Floor,
    Select,
    Store,
    /// The array with this value everywhere.
    Fill,
    Construct(u32),
    /// Constructor and field.
    Field(u32, u32),
    /// A word as an integer, signed or not.
    FromWord(bool),
    /// An integer modulo a power of two, as a word.
    ToWord,
    /// The real value of a finite float.
    FloatValue,
    /// A number rounded to a float, by a rounding mode.
    Round,
    Letters(Box<[u32]>),
    Text(TextOp),
    /// A string the definition of its argument speaks of.
    Part(u32),
    /// A value of an uninterpreted sort, as a model names it.
    Abstract(u32),
    /// A variable a quantifier binds.
    Bound(u32),
    /// Whether an entry of [`Store::quantifiers`] holds for all values of its variables, with
    /// these arguments for what else it mentions.
    Forall(u32),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct Term {
    pub(super) op: Op,
    pub(super) args: Box<[Id]>,
    pub(super) sort: Sort,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum Atom {
    /// A row is at most a constant, or below it. Over the integers never the latter.
    Below { row: u32, bound: Rat, strict: bool },
    /// Two terms of a sort without expressions, other than numbers, are equal.
    Same(Id, Id),
    /// The term was built by this constructor.
    Test(u32, Id),
    /// A Boolean term of another theory.
    Truth(Id),
}

/// A sum of terms with coprime integer factors, the first one positive.
pub(super) struct Row {
    pub(super) terms: Box<[(Id, Rat)]>,
    pub(super) int: bool,
}

/// A formula about all values of its variables.
pub(super) struct Quantifier {
    pub(super) vars: Box<[Id]>,
    pub(super) body: Expr,
    /// Constants and variables of other quantifiers in the body, as the arguments that stand
    /// for them give their values.
    pub(super) mentions: Box<[Id]>,
    /// Terms the script says to look for, those of a list together.
    pub(super) patterns: Vec<Box<[Id]>>,
    /// The functions in it, and how deep quantifiers are nested.
    pub(super) functions: Box<[u32]>,
    pub(super) depth: u32,
}

pub(super) struct Function {
    pub(super) name: String,
    pub(super) params: Vec<Sort>,
    pub(super) result: Sort,
    /// Part of the script, rather than what a partial operator leaves open.
    pub(super) declared: bool,
    /// The script says what it is for all arguments, so no model has to.
    pub(super) given: bool,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Leaf {
    Atom(u32),
    Term(Id),
}

#[derive(Default)]
pub(super) struct Store {
    pub(super) terms: Vec<Term>,
    index: HashMap<Term, Id>,
    pub(super) atoms: Vec<(Atom, Expr)>,
    atom_index: HashMap<Atom, u32>,
    pub(super) rows: Vec<Row>,
    row_index: HashMap<Box<[(Id, Rat)]>, u32>,
    /// What a private symbol stands for, by its node in the context.
    pub(super) leaves: IdMap<u32, Leaf>,
    symbols: IdMap<Id, Expr>,
    word_index: HashMap<Expr, Vec<Id>>,
    /// Equalities of numbers and words, whose atoms alone do not name the two terms.
    pub(super) equalities: Vec<(Id, Id, Expr)>,
    equal_index: HashMap<(Id, Id), Expr>,
    /// The two terms of each of these equalities, by its node.
    pub(super) sides: IdMap<u32, (Id, Id)>,
    /// The equalities a term is in.
    pub(super) equalities_of: IdMap<Id, Vec<u32>>,
    pub(super) quantifiers: Vec<Quantifier>,
    variables: u32,
    pub(super) names: Vec<String>,
    pub(super) functions: Vec<Function>,
    /// The terms of true and false.
    pub(super) truths: [Id; 2],
    keys: u32,
    witnesses: u32,
}

impl Store {
    pub(super) fn add(&mut self, op: Op, args: &[Id], sort: Sort) -> Id {
        let term = Term {
            op,
            args: args.into(),
            sort,
        };
        if let Some(&id) = self.index.get(&term) {
            return id;
        }
        let id = self.terms.len() as u32;
        self.terms.push(term.clone());
        self.index.insert(term, id);
        id
    }

    pub(super) fn find(&self, op: &Op, args: &[Id]) -> Option<Id> {
        let known = [Sort::Int, Sort::Text, Sort::Bool].map(|sort| Term {
            op: op.clone(),
            args: args.into(),
            sort,
        });
        known.iter().find_map(|t| self.index.get(t).copied())
    }

    pub(super) fn get(&self, id: Id) -> &Term {
        &self.terms[id as usize]
    }

    pub(super) fn sort(&self, id: Id) -> Sort {
        self.terms[id as usize].sort
    }

    /// A symbol no script name and no other session can mean.
    fn private(&mut self, cx: &mut Context, w: Width) -> Result<Expr, Error> {
        loop {
            let k = SymbolKey::from(format!("smt|t{}", self.keys).as_str());
            self.keys += 1;
            if cx.find_symbol(&k).is_none() {
                return cx.symbol(k, w);
            }
        }
    }

    pub(super) fn variable(&mut self, name: &str, sort: Sort) -> Id {
        self.names.push(name.to_string());
        self.add(Op::Variable(self.names.len() as u32 - 1), &[], sort)
    }

    pub(super) fn witness(&mut self, sort: Sort) -> Id {
        self.witnesses += 1;
        self.add(Op::Witness(self.witnesses - 1), &[], sort)
    }

    /// A new variable for a quantifier.
    pub(super) fn bound(&mut self, sort: Sort) -> Id {
        self.variables += 1;
        self.add(Op::Bound(self.variables - 1), &[], sort)
    }

    pub(super) fn function(&mut self, f: Function) -> u32 {
        self.functions.push(f);
        self.functions.len() as u32 - 1
    }

    /// The function that says what a partial operator gives where SMT-LIB leaves it open.
    pub(super) fn open(&mut self, name: &str, params: &[Sort], result: Sort) -> u32 {
        let old = self.functions.iter().position(|f| {
            !f.declared && f.name == name && f.params == params && f.result == result
        });
        old.map_or_else(
            || {
                self.function(Function {
                    name: name.to_string(),
                    params: params.to_vec(),
                    result,
                    declared: false,
                    given: false,
                })
            },
            |i| i as u32,
        )
    }

    /// The term of a word: the one its expression stands for, if it is such a symbol.
    pub(super) fn word(&mut self, e: Expr, sort: Sort) -> Id {
        let known = match self.leaves.get(&e.index()) {
            Some(&Leaf::Term(t)) => Some(t),
            Some(&Leaf::Atom(a)) => match self.atoms[a as usize].0 {
                Atom::Truth(t) => Some(t),
                _ => None,
            },
            None => None,
        };
        match known {
            Some(t) if self.sort(t) == sort => t,
            _ => {
                let t = self.add(Op::Word(e), &[], sort);
                let known = self.word_index.entry(e).or_default();
                if !known.contains(&t) {
                    known.push(t);
                }
                t
            }
        }
    }

    /// The terms a word has already, one of each sort that has its bits.
    pub(super) fn terms_of_word(&self, e: Expr) -> impl Iterator<Item = Id> {
        let leaf = match self.leaves.get(&e.index()) {
            Some(&Leaf::Term(t)) => Some(t),
            _ => None,
        };
        let known = self.word_index.get(&e);
        leaf.into_iter().chain(known.into_iter().flatten().copied())
    }

    pub(super) fn known_expr(&self, id: Id) -> Option<Expr> {
        match self.get(id).op {
            Op::Word(e) => Some(e),
            _ => self.symbols.get(&id).copied(),
        }
    }

    /// The row and value that make two numbers equal, unless they never are.
    pub(super) fn difference(&mut self, a: Id, b: Id) -> Option<(u32, Rat)> {
        let d = self.sum(&[(a, Rat::ONE), (b, Rat::MINUS_ONE)], Rat::ZERO, Sort::Real);
        let (terms, c) = self.parts(d);
        if terms.is_empty() {
            return None;
        }
        let (row, k) = self.row(&terms);
        Some((row, c.neg().div(&k)))
    }

    /// The expression of a term whose sort has them.
    pub(super) fn expr(&mut self, cx: &mut Context, id: Id) -> Result<Expr, Error> {
        if let Op::Word(e) = self.get(id).op {
            return Ok(e);
        }
        if let Some(&e) = self.symbols.get(&id) {
            return Ok(e);
        }
        let sort = self.sort(id);
        let e = if sort == Sort::Bool {
            self.atom(cx, Atom::Truth(id))?
        } else {
            let w = sort.width().expect("a word sort");
            let e = self.private(cx, w)?;
            self.leaves.insert(e.index(), Leaf::Term(id));
            e
        };
        self.symbols.insert(id, e);
        Ok(e)
    }

    pub(super) fn atom(&mut self, cx: &mut Context, atom: Atom) -> Result<Expr, Error> {
        if let Some(&i) = self.atom_index.get(&atom) {
            return Ok(self.atoms[i as usize].1);
        }
        let e = self.private(cx, Width::W1)?;
        let i = self.atoms.len() as u32;
        self.leaves.insert(e.index(), Leaf::Atom(i));
        self.atoms.push((atom.clone(), e));
        self.atom_index.insert(atom, i);
        Ok(e)
    }

    pub(super) fn number(&mut self, value: Rat, sort: Sort) -> Id {
        self.add(Op::Number(value), &[], sort)
    }

    pub(super) fn as_number(&self, id: Id) -> Option<&Rat> {
        match &self.get(id).op {
            Op::Number(x) => Some(x),
            _ => None,
        }
    }

    /// A number as factors of terms that are no sums, and a constant.
    pub(super) fn parts(&self, id: Id) -> (Vec<(Id, Rat)>, Rat) {
        let t = self.get(id);
        match &t.op {
            Op::Number(x) => (Vec::new(), x.clone()),
            Op::Sum(factors, constant) => (
                t.args
                    .iter()
                    .copied()
                    .zip(factors.iter().cloned())
                    .collect(),
                constant.clone(),
            ),
            _ => (vec![(id, Rat::ONE)], Rat::ZERO),
        }
    }

    /// The sum of terms with factors and a constant, in its only form.
    pub(super) fn sum(&mut self, items: &[(Id, Rat)], constant: Rat, sort: Sort) -> Id {
        let mut constant = constant;
        let mut all = Vec::with_capacity(items.len());
        for (id, k) in items {
            let (parts, c) = self.parts(*id);
            constant = constant.add(&c.mul(k));
            all.extend(parts.into_iter().map(|(t, f)| (t, f.mul(k))));
        }
        collect(&mut all);
        self.collected(all, constant, sort)
    }

    fn collected(&mut self, all: Vec<(Id, Rat)>, constant: Rat, sort: Sort) -> Id {
        debug_assert!(
            sort != Sort::Int || constant.is_int() && all.iter().all(|(_, k)| k.is_int()),
            "an integer in parts"
        );
        match &*all {
            [] => self.number(constant, sort),
            [(t, f)] if f.is_one() && constant.is_zero() && self.sort(*t) == sort => *t,
            _ => {
                let (args, factors): (Vec<_>, Vec<_>) = all.into_iter().unzip();
                self.add(Op::Sum(factors.into(), constant), &args, sort)
            }
        }
    }

    pub(super) fn scale(&mut self, id: Id, k: Rat) -> Id {
        let sort = self.sort(id);
        self.sum(&[(id, k)], Rat::ZERO, sort)
    }

    /// The same number as a real.
    pub(super) fn real(&mut self, id: Id) -> Id {
        self.sum(&[(id, Rat::ONE)], Rat::ZERO, Sort::Real)
    }

    /// A product, distributed over sums while that stays small.
    pub(super) fn product(&mut self, a: Id, b: Id, sort: Sort) -> Id {
        const SPREAD: usize = 64;
        let ((p, c), (q, d)) = (self.parts(a), self.parts(b));
        let longest = |p: &[(Id, Rat)], c: &Rat| {
            (p.iter().map(|t| t.1.bits())).fold(c.bits(), |a, b| a.max(b))
        };
        if longest(&p, &c).saturating_add(longest(&q, &d)) > LONGEST {
            let t = self.monomial(&[a, b], sort);
            return self.sum(&[(t, Rat::ONE)], Rat::ZERO, sort);
        }
        if p.is_empty() {
            return self.sum(&[(b, c)], Rat::ZERO, sort);
        }
        if q.is_empty() {
            return self.sum(&[(a, d)], Rat::ZERO, sort);
        }
        if (p.len() + 1) * (q.len() + 1) > SPREAD {
            let t = self.monomial(&[a, b], sort);
            return self.sum(&[(t, Rat::ONE)], Rat::ZERO, sort);
        }
        let mut items = Vec::new();
        for (t, f) in &p {
            for (u, g) in &q {
                items.push((self.monomial(&[*t, *u], sort), f.mul(g)));
            }
            items.push((*t, f.mul(&d)));
        }
        items.extend(q.iter().map(|(u, g)| (*u, g.mul(&c))));
        self.sum(&items, c.mul(&d), sort)
    }

    fn monomial(&mut self, factors: &[Id], sort: Sort) -> Id {
        // (The degree doubles with every square of a square.)
        const DEGREE: usize = 256;
        let mut args = Vec::new();
        for &f in factors {
            let inner = &self.get(f).args;
            if self.get(f).op == Op::Product && args.len() + inner.len() < DEGREE {
                args.extend_from_slice(&self.get(f).args);
            } else {
                args.push(f);
            }
        }
        args.sort_unstable();
        // Integral factors have an integral product wherever it is used.
        let int = args.iter().all(|&a| self.sort(a) == Sort::Int);
        self.add(Op::Product, &args, if int { Sort::Int } else { sort })
    }

    /// The row `terms` is a multiple of, and by how much.
    fn row(&mut self, terms: &[(Id, Rat)]) -> (u32, Rat) {
        let mut den = Int::ONE;
        let mut num = Int::ZERO;
        for (_, c) in terms {
            let d = Rat::new(c.den().clone(), den.gcd(c.den()));
            den = den.mul(d.num());
            num = num.gcd(c.num());
        }
        // The gcd of fractions: that of the numerators over a common denominator.
        let whole = |c: &Rat| c.mul(&den.clone().into()).num().clone();
        let gcd = (terms.iter()).fold(Int::ZERO, |g, (_, c)| g.gcd(&whole(c)));
        let mut factor = Rat::new(gcd, den.clone());
        if terms[0].1.is_negative() {
            factor = factor.neg();
        }
        let inverse = factor.recip();
        let row: Vec<_> = (terms.iter()).map(|(t, c)| (*t, c.mul(&inverse))).collect();
        let k: Box<[_]> = row.into();
        if let Some(&i) = self.row_index.get(&k) {
            return (i, factor);
        }
        let int = k.iter().all(|(t, _)| self.sort(*t) == Sort::Int);
        let i = self.rows.len() as u32;
        self.rows.push(Row {
            terms: k.clone(),
            int,
        });
        self.row_index.insert(k, i);
        (i, factor)
    }

    /// `row <= bound`, or `row < bound`.
    fn below(
        &mut self,
        cx: &mut Context,
        row: u32,
        bound: &Rat,
        strict: bool,
    ) -> Result<Expr, Error> {
        let (bound, strict) = if !self.rows[row as usize].int {
            (bound.clone(), strict)
        } else if strict {
            (Rat::from(bound.ceil().sub(&Int::ONE)), false)
        } else {
            (Rat::from(bound.floor()), false)
        };
        self.atom(cx, Atom::Below { row, bound, strict })
    }

    /// `sum <= 0`, or `sum < 0`.
    pub(super) fn negative(
        &mut self,
        cx: &mut Context,
        sum: Id,
        strict: bool,
    ) -> Result<Expr, Error> {
        let (terms, c) = self.parts(sum);
        if terms.is_empty() {
            return cx.bool(c.is_negative() || !strict && c.is_zero());
        }
        let (row, k) = self.row(&terms);
        let bound = c.neg().div(&k);
        if k.is_negative() {
            // row >= bound
            let e = self.below(cx, row, &bound, !strict)?;
            cx.un(UnOp::Not, e)
        } else {
            self.below(cx, row, &bound, strict)
        }
    }

    /// `a <= b`, or `a < b`.
    pub(super) fn compare(
        &mut self,
        cx: &mut Context,
        a: Id,
        b: Id,
        strict: bool,
    ) -> Result<Expr, Error> {
        let d = self.sum(&[(a, Rat::ONE), (b, Rat::MINUS_ONE)], Rat::ZERO, Sort::Real);
        self.negative(cx, d, strict)
    }

    /// Whether the terms are equal or different whatever their variables are.
    fn decided(&self, a: Id, b: Id) -> Option<bool> {
        if a == b {
            return Some(true);
        }
        let (x, y) = (self.get(a), self.get(b));
        match (&x.op, &y.op) {
            (Op::Number(p), Op::Number(q)) => Some(p == q),
            (Op::Letters(p), Op::Letters(q)) => Some(p == q),
            (Op::Abstract(p), Op::Abstract(q)) => Some(p == q),
            (Op::Construct(p), Op::Construct(q)) if p != q => Some(false),
            _ => None,
        }
    }

    /// Whether the terms, of one sort, are equal.
    pub(super) fn same(&mut self, cx: &mut Context, a: Id, b: Id) -> Result<Expr, Error> {
        debug_assert!(
            self.sort(a) == self.sort(b) || self.sort(a).is_number() && self.sort(b).is_number(),
            "{:?} and {:?} have different sorts",
            self.get(a),
            self.get(b)
        );
        enum Task {
            Compare(Id, Id),
            /// The last two results are those of the arms.
            Choose(Expr, (Id, Id)),
        }
        let mut tasks = vec![Task::Compare(a, b)];
        let mut results: Vec<Expr> = Vec::new();
        while let Some(task) = tasks.pop() {
            let e = match task {
                Task::Compare(a, b) => {
                    let (a, b) = (a.min(b), a.max(b));
                    if let Some(e) = self.decided(a, b) {
                        cx.bool(e)?
                    } else if let Some(&e) = self.equal_index.get(&(a, b)) {
                        e
                    } else {
                        // A choice between values equals a value if the right one was chosen.
                        let choice = [(a, b), (b, a)].into_iter().find_map(|(x, y)| {
                            let x = self.get(x);
                            let Op::If(c) = x.op else { return None };
                            let (t, f) = (x.args[0], x.args[1]);
                            let known = self.decided(t, y).or(self.decided(f, y));
                            known.map(|_| (c, t, f, y))
                        });
                        if let Some((c, t, f, y)) = choice {
                            tasks.push(Task::Choose(c, (a, b)));
                            tasks.extend([Task::Compare(f, y), Task::Compare(t, y)]);
                            continue;
                        }
                        let e = self.plainly_same(cx, a, b)?;
                        self.equal_index.insert((a, b), e);
                        e
                    }
                }
                Task::Choose(c, pair) => {
                    let (Some(f), Some(t)) = (results.pop(), results.pop()) else {
                        unreachable!("two arms")
                    };
                    let e = cx.select(c, t, f)?;
                    self.equal_index.insert(pair, e);
                    e
                }
            };
            results.push(e);
        }
        Ok(results[0])
    }

    /// The equality of two terms without a look at what a choice between terms means. What
    /// defines such a choice has to be stated this way.
    pub(super) fn plainly_same(&mut self, cx: &mut Context, a: Id, b: Id) -> Result<Expr, Error> {
        let (a, b) = (a.min(b), a.max(b));
        let sort = self.sort(a);
        Ok(if sort.is_word() {
            let (x, y) = (self.expr(cx, a)?, self.expr(cx, b)?);
            let e = cx.cmp(crate::CmpOpExt::Eq, x, y)?;
            self.equal(a, b, e);
            e
        } else if sort.is_number() {
            // An integer and a real are equal as reals: a class has terms of one sort.
            let (a, b) = if sort == self.sort(b) {
                (a, b)
            } else {
                (self.real(a), self.real(b))
            };
            let d = self.sum(&[(a, Rat::ONE), (b, Rat::MINUS_ONE)], Rat::ZERO, Sort::Real);
            let (terms, c) = self.parts(d);
            if terms.is_empty() {
                cx.bool(c.is_zero())?
            } else {
                let (row, k) = self.row(&terms);
                let bound = c.neg().div(&k);
                if self.rows[row as usize].int && !bound.is_int() {
                    cx.bool(false)?
                } else {
                    let most = self.below(cx, row, &bound, false)?;
                    let less = self.below(cx, row, &bound, true)?;
                    let least = cx.un(UnOp::Not, less)?;
                    let e = cx.bin(BinOp::And, most, least)?;
                    self.equal(a, b, e);
                    e
                }
            }
        } else if let (Op::Construct(_), Op::Construct(_)) = (&self.get(a).op, &self.get(b).op) {
            let (x, y) = (self.get(a).args.clone(), self.get(b).args.clone());
            let mut all = cx.bool(true)?;
            for (&p, &q) in x.iter().zip(&*y) {
                let e = self.same(cx, p, q)?;
                all = cx.bin(BinOp::And, all, e)?;
            }
            all
        } else {
            self.atom(cx, Atom::Same(a, b))?
        })
    }

    fn equal(&mut self, a: Id, b: Id, e: Expr) {
        let i = self.equalities.len() as u32;
        self.equalities.push((a, b, e));
        self.sides.insert(e.index(), (a, b));
        for t in [a, b] {
            self.equalities_of.entry(t).or_default().push(i);
        }
    }

    /// The first term if `c` holds, or the second, both of one sort.
    pub(super) fn choose(&mut self, cx: &mut Context, c: Expr, a: Id, b: Id) -> Result<Id, Error> {
        // The condition also decides a choice by it further inside.
        let arm = |mut t: Id, k: usize| {
            while self.get(t).op == Op::If(c) {
                t = self.get(t).args[k];
            }
            t
        };
        let (a, b) = (arm(a, 0), arm(b, 1));
        if a == b {
            return Ok(a);
        }
        if let Some(v) = cx.as_const(c)? {
            return Ok(if v.is_zero() { b } else { a });
        }
        let sort = self.sort(a);
        if sort.is_word() {
            let (x, y) = (self.expr(cx, a)?, self.expr(cx, b)?);
            let e = cx.select(c, x, y)?;
            return Ok(self.word(e, sort));
        }
        Ok(self.add(Op::If(c), &[a, b], sort))
    }
}

/// Sorts by term, adds up the factors of each and drops those that cancel.
fn collect(all: &mut Vec<(Id, Rat)>) {
    if all.windows(2).all(|w| w[0].0 < w[1].0) && all.iter().all(|(_, f)| !f.is_zero()) {
        return;
    }
    all.sort_by_key(|t| t.0);
    let mut out: Vec<(Id, Rat)> = Vec::with_capacity(all.len());
    for (t, f) in all.drain(..) {
        match out.last_mut() {
            Some(last) if last.0 == t => last.1 = last.1.add(&f),
            _ => {
                if out.last().is_some_and(|l| l.1.is_zero()) {
                    out.pop();
                }
                out.push((t, f));
            }
        }
    }
    if out.last().is_some_and(|l| l.1.is_zero()) {
        out.pop();
    }
    *all = out;
}
