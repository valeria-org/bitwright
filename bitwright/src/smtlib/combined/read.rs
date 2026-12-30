//! Reads the operators of the combined theories. Whatever only concerns
//! formulas, words and floats is left to the reader around this one.

use super::super::{BoundSort, CellSort, Env, FpTest, State, Sx, Val};
use super::big::{Int, Rat};
use super::model::{Data, Value};
use super::quantifier::reach;
use super::simplify::{Definitions, Item, Rewriter};
use super::sorts::{Member, Sorts};
use super::terms::{Atom, Function, Id, Leaf, Op, Sort, Store, TextOp};
use super::{Error, Theory};
use crate::expr::OpCode;
use crate::fp::exact::Rational;
use crate::hash::IdSet;
use crate::{BinOp, BitVec, Context, Expr, FpFormat, RoundingMode, UnOp, Width};
use std::collections::HashMap;
use std::rc::Rc;

/// A function of the script, as reading its applications needs it.
pub(super) type Signature = (Vec<Sort>, Sort);

/// Terms and their sorts.
pub(super) struct Terms<'a> {
    pub(super) store: &'a mut Store,
    pub(super) sorts: &'a mut Sorts,
}

/// The terms and the context, borrowed from different places.
pub(in crate::smtlib) struct Parts<'a> {
    pub(super) cx: &'a mut Context,
    pub(super) t: Terms<'a>,
}

/// What a pattern binds.
type Bindings<'s> = Vec<(&'s str, Val)>;

/// The factors of a product besides those of another one or a term, if these are among them.
fn without(store: &Store, t: Id, d: Id) -> Option<Vec<Id>> {
    let factors = |t: Id| match store.get(t).op {
        Op::Product => store.get(t).args.to_vec(),
        _ => vec![t],
    };
    let mut out = factors(t);
    for d in factors(d) {
        let at = out.iter().position(|&t| t == d)?;
        out.remove(at);
    }
    Some(out)
}

impl Parts<'_> {
    fn number(&mut self, x: impl Into<Rat>, sort: Sort) -> Id {
        self.t.store.number(x.into(), sort)
    }

    /// `x div k` and `x mod k`. Multiples of `k` leave the quotient.
    pub(super) fn euclid(&mut self, x: Id, k: &Int) -> (Id, Id) {
        let modulus = k.abs();
        let whole = Rat::from(modulus.clone());
        let (terms, c) = self.t.store.parts(x);
        let (mut out, mut rest) = (Vec::new(), Vec::new());
        for (t, f) in terms {
            let (q, r) = f.num().euclid(&modulus);
            if !q.is_zero() {
                out.push((t, q.into()));
            }
            if !r.is_zero() {
                rest.push((t, Rat::from(r)));
            }
        }
        let (q, r) = c.num().euclid(&modulus);
        let quotient = if rest.is_empty() {
            self.t.store.sum(&out, q.into(), Sort::Int)
        } else {
            let rest = self.t.store.sum(&rest, r.into(), Sort::Int);
            let by = self.number(modulus, Sort::Int);
            let inner = self.t.store.add(Op::Quotient, &[rest, by], Sort::Int);
            out.push((inner, Rat::ONE));
            self.t.store.sum(&out, q.into(), Sort::Int)
        };
        let remainder = (self.t.store).sum(
            &[(x, Rat::ONE), (quotient, whole.neg())],
            Rat::ZERO,
            Sort::Int,
        );
        let quotient = if k.is_negative() {
            self.t.store.scale(quotient, Rat::MINUS_ONE)
        } else {
            quotient
        };
        (quotient, remainder)
    }

    /// `x div y` for a divisor that is no number, and not zero. Multiples of it leave the
    /// quotient here too, which is all there is to many a remainder of remainders.
    pub(super) fn quotient_by(&mut self, x: Id, y: Id) -> Id {
        let store = &mut *self.t.store;
        let (terms, constant) = store.parts(x);
        let (divisor, more) = store.parts(y);
        let mut out: Vec<(Id, Rat)> = Vec::new();
        let mut whole = Rat::ZERO;
        let mut rest = x;
        if let [(d, k)] = &divisor[..]
            && more.is_zero()
        {
            let mut left = Vec::with_capacity(terms.len());
            for (t, f) in terms {
                let (q, r) = f.num().euclid(k.num());
                let others = (!q.is_zero()).then(|| without(store, t, *d)).flatten();
                let Some(others) = others else {
                    left.push((t, f));
                    continue;
                };
                if others.is_empty() {
                    whole = whole.add(&q.into());
                } else {
                    let t = if let [t] = others[..] {
                        t
                    } else {
                        store.add(Op::Product, &others, Sort::Int)
                    };
                    out.push((t, q.into()));
                }
                if !r.is_zero() {
                    left.push((t, r.into()));
                }
            }
            rest = store.sum(&left, constant, Sort::Int);
        } else if let Some((d, k)) = divisor.first()
            && let Some((_, f)) = terms.iter().find(|(t, _)| t == d)
            && let times = f.div(k)
            && times.is_int()
            && divisor
                .iter()
                .all(|(d, k)| terms.contains(&(*d, k.mul(&times))))
        {
            rest = store.sum(&[(x, Rat::ONE), (y, times.neg())], Rat::ZERO, Sort::Int);
            whole = times;
        }
        if store.as_number(rest).is_none_or(|c| !c.is_zero()) {
            let q = store.add(Op::Quotient, &[rest, y], Sort::Int);
            out.push((q, Rat::ONE));
        }
        store.sum(&out, whole, Sort::Int)
    }

    /// A number where a condition is known not to hold: choices by it in sums and products are
    /// made, which can be all there is between two remainders. (What functions and quotients are
    /// of stays as it is. An instance may need just that term.)
    fn supposing(&mut self, c: Expr, mut x: Id) -> Result<Id, Error> {
        // (Else every one of many conditions inside each other would look through the rest.)
        const NEAR: usize = 256;
        let none = Definitions::default();
        // What is chosen can have a choice by the same again.
        loop {
            let mut seen: IdSet<Id> = IdSet::default();
            let mut pairs = Vec::new();
            let mut stack = vec![x];
            while let Some(t) = stack.pop() {
                if !seen.insert(t) {
                    continue;
                }
                if seen.len() > NEAR {
                    return Ok(x);
                }
                let term = self.t.store.get(t);
                if term.op == Op::If(c) {
                    pairs.push((t, term.args[1]));
                } else if matches!(term.op, Op::Sum(..) | Op::Product) {
                    stack.extend(&*term.args);
                }
            }
            if pairs.is_empty() {
                return Ok(x);
            }
            x = Rewriter::substitution(self.again(), &none, None, &pairs)?.term(x)?;
        }
    }

    /// Where all products in the difference of two numbers have a factor in common, these are
    /// equal if that is zero or what is left without it: one of the two, as a formula.
    fn split_product(&mut self, a: Id, b: Id) -> Result<Option<Expr>, Error> {
        let store = &mut *self.t.store;
        if !store.sort(a).is_number() {
            return Ok(None);
        }
        let d = store.sum(&[(a, Rat::ONE), (b, Rat::MINUS_ONE)], Rat::ZERO, Sort::Real);
        let (terms, constant) = store.parts(d);
        let factors = |store: &Store, t: Id| {
            let term = store.get(t);
            (term.op == Op::Product).then(|| term.args.to_vec())
        };
        let Some(first) = terms.first().and_then(|t| factors(store, t.0)) else {
            return Ok(None);
        };
        let common = first.into_iter().find(|c| {
            let has = |t: &(Id, Rat)| factors(store, t.0).is_some_and(|all| all.contains(c));
            terms.iter().all(has)
        });
        let (Some(common), true) = (common, constant.is_zero()) else {
            return Ok(None);
        };
        // (What a quantifier says is matched as it is written.)
        let bound = |i: &Item| matches!(i, Item::Term(t) if matches!(self.t.store.get(*t).op, Op::Bound(_)));
        if reach(self, [Item::Term(d)]).iter().any(bound) {
            return Ok(None);
        }
        let store = &mut *self.t.store;
        let mut rest = Vec::with_capacity(terms.len());
        for (t, k) in terms {
            let mut all = factors(store, t).expect("a product");
            let at = all.iter().position(|&x| x == common).expect("a factor");
            all.remove(at);
            let one = store.number(Rat::ONE, Sort::Int);
            let left = (all.into_iter()).fold(one, |p, x| {
                let sort = if store.sort(p) == Sort::Int {
                    store.sort(x)
                } else {
                    Sort::Real
                };
                store.product(p, x, sort)
            });
            rest.push((left, k));
        }
        let rest = store.sum(&rest, Rat::ZERO, Sort::Real);
        let zero = store.number(Rat::ZERO, Sort::Int);
        let either = [
            store.same(self.cx, common, zero)?,
            store.same(self.cx, rest, zero)?,
        ];
        self.cx.bin(BinOp::Or, either[0], either[1]).map(Some)
    }

    /// What `name` leaves open at `x`, as a function of it.
    pub(super) fn open(&mut self, name: &str, x: Id, result: Sort) -> Id {
        let sort = self.t.store.sort(x);
        let f = self.t.store.open(name, &[sort], result);
        self.t.store.add(Op::Apply(f), &[x], result)
    }

    /// A value as a term. `element` gives those of uninterpreted sorts.
    pub(super) fn written(
        &mut self,
        v: &Value,
        sort: Sort,
        element: &mut dyn FnMut(&mut Store, Sort, u32) -> Result<Id, Error>,
    ) -> Result<Id, Error> {
        enum Step<'v> {
            Write(&'v Value, Sort),
            /// Applies an operator to the last terms.
            Make(Op, usize, Sort),
            /// Notes the last term as that of a value, which others can share.
            Note(*const Data),
        }
        let mut known: HashMap<*const Data, Id> = HashMap::new();
        let mut steps = vec![Step::Write(v, sort)];
        let mut out: Vec<Id> = Vec::new();
        while let Some(step) = steps.pop() {
            let (v, sort) = match step {
                Step::Make(op, n, sort) => {
                    let args = out.split_off(out.len() - n);
                    out.push(self.t.store.add(op, &args, sort));
                    continue;
                }
                Step::Note(d) => {
                    known.extend(out.last().map(|&t| (d, t)));
                    continue;
                }
                Step::Write(v, sort) => (v, sort),
            };
            let store = &mut *self.t.store;
            out.push(match v {
                Value::Data(d) if known.contains_key(&Rc::as_ptr(d)) => known[&Rc::as_ptr(d)],
                Value::Data(d) => {
                    let (c, args) = (d.constructor, &d.args);
                    steps.push(Step::Note(Rc::as_ptr(d)));
                    let fields = &self.t.sorts.constructors[c as usize].fields;
                    steps.push(Step::Make(Op::Construct(c), args.len(), sort));
                    let parts = args.iter().zip(fields).rev();
                    steps.extend(parts.map(|(v, f)| Step::Write(v, f.1)));
                    continue;
                }
                Value::Array(a) => {
                    let (index, value) = self.t.sorts.cells(sort).expect("an array sort");
                    for (i, v) in a.cells.iter().rev() {
                        steps.push(Step::Make(Op::Store, 3, sort));
                        steps.push(Step::Write(v, value));
                        steps.push(Step::Write(i, index));
                    }
                    steps.push(Step::Make(Op::Fill, 1, sort));
                    steps.push(Step::Write(&a.rest, value));
                    continue;
                }
                Value::Number(x) => store.number(x.clone(), sort),
                Value::Real(_) => {
                    return Err(Error::Unsupported("a root as a term".into()));
                }
                Value::Text(x) => store.add(Op::Letters(x.to_vec().into()), &[], sort),
                Value::Element(k) => element(store, sort, *k)?,
                Value::Word(..) => {
                    let e = self.cx.constant(&v.bits().expect("a word"))?;
                    store.word(e, sort)
                }
            });
        }
        Ok(out.pop().expect("one term"))
    }

    /// The term of a word. A float of the theories here has one NaN anyway: what puts that in
    /// the place of others is left out around it.
    pub(super) fn word(&mut self, e: Expr, sort: Sort) -> Result<Id, Error> {
        let n = self.cx.node(e.index());
        if let Sort::Float(f) = sort
            && n.op == OpCode::Select
            && let Some(&Leaf::Term(t)) = self.t.store.leaves.get(&n.c)
            && self.t.store.sort(t) == sort
            && self.cx.const_val(n.b) == Some(f.nan())
        {
            let x = self.cx.handle(n.c);
            if self.cx.fp_test(f, FpTest::Nan, x)?.index() == n.a {
                return Ok(t);
            }
        }
        Ok(self.t.store.word(e, sort))
    }

    /// A number rounded to a float.
    pub(super) fn round(&mut self, mode: Id, x: Id, f: FpFormat) -> Result<Id, Error> {
        let sort = Sort::Float(f);
        let m = self.t.store.expr(self.cx, mode)?;
        if let (Some(m), Some(x)) = (self.cx.as_const(m)?, self.t.store.as_number(x))
            && let Some(&mode) = RoundingMode::ALL.get(m.limbs()[0] as usize)
            && let Some(v) = super::floats::rounded(f, mode, x)
        {
            let e = self.cx.constant(&v)?;
            return Ok(self.t.store.word(e, sort));
        }
        Ok(self.t.store.add(Op::Round, &[mode, x], sort))
    }

    /// `div` or `mod` by any divisor.
    fn divide(&mut self, x: Id, y: Id, modulo: bool) -> Result<Id, Error> {
        let name = if modulo { "mod" } else { "div" };
        if let Some(k) = self.t.store.as_number(y).cloned() {
            if k.is_zero() {
                return Ok(self.open(name, x, Sort::Int));
            }
            let (q, r) = self.euclid(x, k.num());
            return Ok(if modulo { r } else { q });
        }
        let open = self.open(name, x, Sort::Int);
        let zero = self.number(0, Sort::Int);
        let c = self.t.store.same(self.cx, y, zero)?;
        // What follows is for divisors other than zero, and so are the arms for these in it.
        let x = self.supposing(c, x)?;
        let q = self.quotient_by(x, y);
        let value = if modulo {
            let p = self.t.store.product(y, q, Sort::Int);
            let items = [(x, Rat::ONE), (p, Rat::MINUS_ONE)];
            self.t.store.sum(&items, Rat::ZERO, Sort::Int)
        } else {
            q
        };
        self.t.store.choose(self.cx, c, open, value)
    }

    fn quotient(&mut self, x: Id, y: Id) -> Result<Id, Error> {
        if let Some(k) = self.t.store.as_number(y).cloned() {
            return Ok(if k.is_zero() {
                self.open("/", x, Sort::Real)
            } else {
                self.t.store.scale(x, k.recip())
            });
        }
        let open = self.open("/", x, Sort::Real);
        let q = self.t.store.add(Op::Divide, &[x, y], Sort::Real);
        let zero = self.number(0, Sort::Real);
        let c = self.t.store.same(self.cx, y, zero)?;
        self.t.store.choose(self.cx, c, open, q)
    }

    pub(super) fn floor(&mut self, x: Id) -> Id {
        let (terms, c) = self.t.store.parts(x);
        let store = &self.t.store;
        let whole = |(t, f): &(Id, Rat)| f.is_int() && store.sort(*t) == Sort::Int;
        let (out, rest): (Vec<_>, Vec<_>) = terms.into_iter().partition(whole);
        if rest.is_empty() {
            return self.t.store.sum(&out, c.floor().into(), Sort::Int);
        }
        let (base, part) = (Rat::from(c.floor()), c.sub(&c.floor().into()));
        let rest = self.t.store.sum(&rest, part, Sort::Real);
        let f = self.t.store.add(Op::Floor, &[rest], Sort::Int);
        let mut out = out;
        out.push((f, Rat::ONE));
        self.t.store.sum(&out, base, Sort::Int)
    }

    /// A term as one of `sort`: integers count as the reals they are.
    pub(in crate::smtlib) fn coerce(&mut self, x: Id, sort: Sort) -> Result<Id, Error> {
        match (self.t.store.sort(x), sort) {
            (a, b) if a == b => Ok(x),
            (Sort::Int, Sort::Real) => Ok(self.t.store.real(x)),
            _ => Err(Error::Unsupported(
                "a term of another sort than its place asks for".into(),
            )),
        }
    }

    /// Reads through stores at indices known to differ.
    pub(super) fn select(&mut self, mut a: Id, i: Id) -> Result<Id, Error> {
        let sort = self.t.store.sort(a);
        let Some((_, element)) = self.t.sorts.cells(sort) else {
            return Err(Error::Unsupported(
                "reading from a term that is no array".into(),
            ));
        };
        loop {
            let t = self.t.store.get(a);
            match t.op {
                Op::Fill => return Ok(t.args[0]),
                Op::Store => {
                    let (inner, j, v) = (t.args[0], t.args[1], t.args[2]);
                    let e = self.t.store.same(self.cx, i, j)?;
                    match self.cx.as_const(e)? {
                        Some(b) if b.is_zero() => a = inner,
                        Some(_) => return Ok(v),
                        None => break,
                    }
                }
                _ => break,
            }
        }
        Ok(self.t.store.add(Op::Select, &[a, i], element))
    }

    pub(super) fn field(&mut self, c: u32, i: u32, x: Id) -> Id {
        let t = self.t.store.get(x);
        if t.op == Op::Construct(c) {
            return t.args[i as usize];
        }
        let sort = self.t.sorts.constructors[c as usize].fields[i as usize].1;
        self.t.store.add(Op::Field(c, i), &[x], sort)
    }

    pub(super) fn test(&mut self, c: u32, x: Id) -> Result<Expr, Error> {
        if let Op::Construct(d) = self.t.store.get(x).op {
            return self.cx.bool(c == d);
        }
        let data = self.t.sorts.constructors[c as usize].data;
        if self.t.sorts.data[data as usize].constructors.len() == 1 {
            return self.cx.bool(true);
        }
        self.t.store.atom(self.cx, Atom::Test(c, x))
    }

    pub(super) fn word_to_int(&mut self, e: Expr, signed: bool) -> Result<Id, Error> {
        if let Some(v) = self.cx.as_const(e)? {
            return Ok(self.number(integer(&v, signed), Sort::Int));
        }
        let w = self.cx.width(e)?;
        let word = self.t.store.word(e, Sort::Word(w));
        Ok(self.t.store.add(Op::FromWord(signed), &[word], Sort::Int))
    }

    pub(super) fn int_to_word(&mut self, x: Id, w: Width) -> Result<Id, Error> {
        let sort = Sort::Word(w);
        if let Some(k) = self.t.store.as_number(x) {
            let e = self.cx.constant(&residue(k.num(), w))?;
            return Ok(self.t.store.word(e, sort));
        }
        let t = self.t.store.get(x);
        if let (Op::FromWord(false), a) = (&t.op, &t.args)
            && self.t.store.sort(a[0]) == sort
        {
            return Ok(a[0]);
        }
        Ok(self.t.store.add(Op::ToWord, &[x], sort))
    }
}

/// The integer a word stands for.
pub(super) fn integer(v: &BitVec, signed: bool) -> Int {
    let x = Int::from_limbs(v.limbs());
    if signed && v.msb() {
        x.sub(&Int::power_of_two(v.width().bits().into()))
    } else {
        x
    }
}

/// An integer modulo the size of a word.
pub(super) fn residue(x: &Int, w: Width) -> BitVec {
    let limbs = usize::from(w.bits()).div_ceil(64);
    BitVec::wrapping_from_limbs(w, &x.low_limbs(limbs))
}

impl Env {
    /// Whether the session combines theories.
    pub(in crate::smtlib) fn combines(&self) -> bool {
        self.combined.is_some()
    }
}

/// What the text operator `op` takes and gives.
fn text_operator(op: &str) -> Option<(TextOp, &'static [Sort], Sort)> {
    use Sort::{Bool, Int, Language as R, Text as S};
    Some(match op {
        "str.len" => (TextOp::Length, &[S], Int),
        "str.at" => (TextOp::At, &[S, Int], S),
        "str.substr" => (TextOp::Substring, &[S, Int, Int], S),
        "str.contains" => (TextOp::Contains, &[S, S], Bool),
        "str.prefixof" => (TextOp::Prefix, &[S, S], Bool),
        "str.suffixof" => (TextOp::Suffix, &[S, S], Bool),
        "str.indexof" => (TextOp::Index, &[S, S, Int], Int),
        "str.replace" => (TextOp::Replace, &[S, S, S], S),
        "str.replace_all" => (TextOp::ReplaceAll, &[S, S, S], S),
        "str.replace_re" => (TextOp::ReplaceRe, &[S, R, S], S),
        "str.replace_re_all" => (TextOp::ReplaceReAll, &[S, R, S], S),
        "str.is_digit" => (TextOp::IsDigit, &[S], Bool),
        "str.to_code" => (TextOp::ToCode, &[S], Int),
        "str.from_code" => (TextOp::FromCode, &[Int], S),
        "str.to_int" | "str.to.int" => (TextOp::ToInt, &[S], Int),
        "str.from_int" | "int.to.str" => (TextOp::FromInt, &[Int], S),
        "str.in_re" | "str.in.re" => (TextOp::In, &[S, R], Bool),
        "str.to_re" | "str.to.re" => (TextOp::Language, &[S], R),
        "re.range" => (TextOp::ReRange, &[S, S], R),
        "re.*" => (TextOp::ReStar, &[R], R),
        "re.comp" => (TextOp::ReComplement, &[R], R),
        _ => return None,
    })
}

impl<'s> State<'_, 's> {
    pub(in crate::smtlib) fn parts(&mut self) -> Parts<'_> {
        let t = self.env.combined.as_mut().expect("combined theories");
        Parts {
            cx: self.cx,
            t: t.terms(),
        }
    }

    fn theory(&mut self) -> &mut Theory {
        self.env.combined.as_mut().expect("combined theories")
    }

    /// The shared term of a value.
    pub(in crate::smtlib) fn term_of(&mut self, v: Val) -> Result<Id, Error> {
        let (e, sort) = match v {
            Val::Term(t) => return Ok(t),
            Val::Bool(e) => (e, Sort::Bool),
            Val::Bv(e) => (e, Sort::Word(self.cx.width(e)?)),
            // Equal floats need equal bits here.
            Val::Fp(e, f) => (self.canonical_cell(e, CellSort::Fp(f))?, Sort::Float(f)),
            Val::Rm(m) => (self.mode_number(m, Width::new(3)?)?, Sort::Rounding),
            Val::RmVar(e) => (e, Sort::Rounding),
            _ => {
                return Err(Error::Unsupported(
                    "a term the combined theories cannot hold".into(),
                ));
            }
        };
        self.parts().word(e, sort)
    }

    /// Whether the word is a float of these theories, which have one NaN.
    pub(in crate::smtlib) fn is_combined_float(&self, e: Expr, f: FpFormat) -> bool {
        self.env.combined.as_ref().is_some_and(|t| {
            let leaf = t.store.leaves.get(&e.index());
            matches!(leaf, Some(&Leaf::Term(x)) if t.store.sort(x) == Sort::Float(f))
        })
    }

    /// The value the reader works with for a shared term.
    pub(super) fn value_of(&mut self, id: Id) -> Result<Val, Error> {
        let p = self.parts();
        let sort = p.t.store.sort(id);
        if !sort.is_word() {
            return Ok(Val::Term(id));
        }
        let e = p.t.store.expr(p.cx, id)?;
        Ok(match sort {
            Sort::Bool => Val::Bool(e),
            Sort::Float(f) => Val::Fp(e, f),
            Sort::Rounding => Val::RmVar(e),
            _ => Val::Bv(e),
        })
    }

    pub(in crate::smtlib) fn combined_literal(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        text: &str,
    ) -> Result<Option<Val>, Error> {
        if text.starts_with('#') {
            return Ok(None);
        }
        let p = self.parts();
        let term = if text.starts_with('"') {
            let word = super::text::literal(text)
                .ok_or_else(|| sx.err(id, "expected a printable string or Unicode escapes"))?;
            p.t.store.add(Op::Letters(word), &[], Sort::Text)
        } else {
            let sort = if text.contains('.') {
                Sort::Real
            } else {
                Sort::Int
            };
            let x =
                Rat::parse(text).ok_or_else(|| sx.err(id, "not a literal this reader knows"))?;
            p.t.store.number(x, sort)
        };
        Ok(Some(Val::Term(term)))
    }

    /// The numbers among operands, as reals if any of them is one.
    fn numbers(&mut self, sx: &Sx<'s>, args: &[(u32, Val)]) -> Result<(Vec<Id>, Sort), Error> {
        let mut out = Vec::with_capacity(args.len());
        let mut sort = Sort::Int;
        for &(at, v) in args {
            let Val::Term(t) = v else {
                return Err(sx.err(at, "expected a number"));
            };
            match self.parts().t.store.sort(t) {
                Sort::Int => {}
                Sort::Real => sort = Sort::Real,
                _ => return Err(sx.err(at, "expected a number")),
            }
            out.push(t);
        }
        if sort == Sort::Real {
            for t in &mut out {
                *t = self.parts().coerce(*t, sort)?;
            }
        }
        Ok((out, sort))
    }

    /// Operands as terms of the sorts a function takes.
    fn arguments(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        args: &[(u32, Val)],
        sorts: &[Sort],
    ) -> Result<Vec<Id>, Error> {
        if args.len() != sorts.len() {
            return Err(sx.err(id, "wrong number of operands"));
        }
        args.iter()
            .zip(sorts)
            .map(|(&(at, v), &sort)| {
                let t = self.term_of(v)?;
                self.parts()
                    .coerce(t, sort)
                    .map_err(|_| sx.err(at, "the term does not have the declared sort"))
            })
            .collect()
    }

    /// Equality of terms of one sort, at least one of them no word.
    pub(super) fn same_terms(&mut self, a: Id, b: Id) -> Result<Expr, Error> {
        let mut p = self.parts();
        let e = p.t.store.same(p.cx, a, b)?;
        match p.split_product(a, b)? {
            // (Both say the same. The first alone has the products as a sum.)
            Some(split) => p.cx.bin(BinOp::And, e, split),
            None => Ok(e),
        }
    }

    /// Applies an operator the combined theories know. `None` leaves it to the reader of
    /// formulas and words.
    pub(in crate::smtlib) fn combined_apply(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        op: &str,
        args: &[(u32, Val)],
    ) -> Result<Option<Val>, Error> {
        if self.env.funs.contains_key(op) {
            return self.expand(sx, id, op, args).map(Some);
        }
        let n = args.len();
        let t = self.theory();
        if let Some(&f) = t.functions.get(op) {
            let (params, result): Signature = {
                let f = &t.store.functions[f as usize];
                (f.params.clone(), f.result)
            };
            let args = self.arguments(sx, id, args, &params)?;
            let v = self.parts().t.store.add(Op::Apply(f), &args, result);
            return self.value_of(v).map(Some);
        }
        if let Some(m) = t.sorts.member(op) {
            return self.member(sx, id, m, args, None).map(Some);
        }
        if let Some((o, sorts, result)) = text_operator(op) {
            let args = self.arguments(sx, id, args, sorts)?;
            return self.text(o, &args, result).map(Some);
        }
        if op.starts_with("str.") || op.starts_with("re.") {
            return self.text_chain(sx, id, op, args).map(Some);
        }
        let terms = args.iter().any(|(_, v)| matches!(v, Val::Term(_)));
        let wrong = || sx.err(id, "wrong number of operands");
        let value = match op {
            "+" | "*" | "/" | "-" => {
                let (xs, mut sort) = self.numbers(sx, args)?;
                if xs.is_empty() || n == 1 && op != "-" {
                    return Err(wrong());
                }
                let mut p = self.parts();
                if op == "/" {
                    sort = Sort::Real;
                }
                match op {
                    "-" if n == 1 => p.t.store.scale(xs[0], Rat::MINUS_ONE),
                    "+" | "-" => {
                        let rest = if op == "+" { Rat::ONE } else { Rat::MINUS_ONE };
                        let items: Vec<_> = (xs.iter().enumerate())
                            .map(|(i, &x)| (x, if i == 0 { Rat::ONE } else { rest.clone() }))
                            .collect();
                        p.t.store.sum(&items, Rat::ZERO, sort)
                    }
                    "*" => (xs[1..].iter()).fold(xs[0], |a, &b| p.t.store.product(a, b, sort)),
                    _ => {
                        let mut a = p.coerce(xs[0], sort)?;
                        for &b in &xs[1..] {
                            let b = p.coerce(b, sort)?;
                            a = p.quotient(a, b)?;
                        }
                        a
                    }
                }
            }
            "div" | "mod" => {
                let (xs, sort) = self.numbers(sx, args)?;
                if n < 2 || op == "mod" && n != 2 {
                    return Err(wrong());
                }
                if sort != Sort::Int {
                    return Err(sx.err(id, "expected integers"));
                }
                let mut p = self.parts();
                let mut a = xs[0];
                for &b in &xs[1..] {
                    a = p.divide(a, b, op == "mod")?;
                }
                a
            }
            "abs" => {
                let (xs, sort) = self.numbers(sx, args)?;
                let &[x] = &*xs else { return Err(wrong()) };
                let mut p = self.parts();
                let zero = p.number(0, sort);
                let c = p.t.store.compare(p.cx, x, zero, true)?;
                let minus = p.t.store.scale(x, Rat::MINUS_ONE);
                p.t.store.choose(p.cx, c, minus, x)?
            }
            "to_real" | "to_int" | "is_int" => {
                let (xs, _) = self.numbers(sx, args)?;
                let &[x] = &*xs else { return Err(wrong()) };
                let mut p = self.parts();
                match op {
                    "to_real" => p.coerce(x, Sort::Real)?,
                    "to_int" => p.floor(x),
                    _ => {
                        let f = p.floor(x);
                        let (a, b) = (p.coerce(x, Sort::Real)?, p.coerce(f, Sort::Real)?);
                        return Ok(Some(Val::Bool(p.t.store.same(p.cx, a, b)?)));
                    }
                }
            }
            "<" | "<=" | ">" | ">=" => {
                let (xs, _) = self.numbers(sx, args)?;
                if n < 2 {
                    return Err(wrong());
                }
                return self
                    .comparisons(n, false, |this, i, j| {
                        let (a, b) = if op.starts_with('>') { (j, i) } else { (i, j) };
                        let p = this.parts();
                        p.t.store.compare(p.cx, xs[a], xs[b], op.len() == 1)
                    })
                    .map(Some);
            }
            "=" | "distinct" if terms => {
                if n < 2 {
                    return Err(wrong());
                }
                let mut xs = Vec::with_capacity(n);
                for &(_, v) in args {
                    xs.push(self.term_of(v)?);
                }
                let mut p = self.parts();
                let real = xs.iter().any(|&x| p.t.store.sort(x) == Sort::Real);
                let sort = if real {
                    Sort::Real
                } else {
                    p.t.store.sort(xs[0])
                };
                for x in &mut xs {
                    *x = p
                        .coerce(*x, sort)
                        .map_err(|_| sx.err(id, "operands of different sorts"))?;
                }
                return self
                    .comparisons(n, op == "distinct", |this, i, j| {
                        let e = this.same_terms(xs[i], xs[j])?;
                        if op == "distinct" {
                            this.cx.un(UnOp::Not, e)
                        } else {
                            Ok(e)
                        }
                    })
                    .map(Some);
            }
            "=" if n == 2 => {
                // The reader of words decides what this means. The terms may share it.
                if let (Val::Bv(a), Val::Bv(b)) = (args[0].1, args[1].1)
                    && self.cx.width(a)? == self.cx.width(b)?
                {
                    let e = self.cx.cmp(crate::CmpOpExt::Eq, a, b)?;
                    self.theory().words.push((a, b, e));
                    return Ok(Some(Val::Bool(e)));
                }
                return Ok(None);
            }
            "ite" if terms => {
                let &[(at, Val::Bool(c)), (_, a), (_, b)] = args else {
                    return Err(sx.err(id, "expected a Boolean condition and two terms"));
                };
                let (mut a, mut b) = (self.term_of(a)?, self.term_of(b)?);
                let mut p = self.parts();
                let (s, t) = (p.t.store.sort(a), p.t.store.sort(b));
                if s != t {
                    if !(s.is_number() && t.is_number()) {
                        return Err(sx.err(at, "ite arms of different sorts"));
                    }
                    (a, b) = (p.coerce(a, Sort::Real)?, p.coerce(b, Sort::Real)?);
                }
                p.t.store.choose(p.cx, c, a, b)?
            }
            "select" | "store" => {
                let Some(&(at, Val::Term(a))) = args.first() else {
                    return Err(sx.err(id, "expected an array"));
                };
                let p = self.parts();
                let sort = p.t.store.sort(a);
                let Some((index, element)) = p.t.sorts.cells(sort) else {
                    return Err(sx.err(at, "expected an array"));
                };
                let sorts = [index, element];
                let count = if op == "select" { 1 } else { 2 };
                let xs = self.arguments(sx, id, &args[1..], &sorts[..count])?;
                if op == "select" {
                    self.parts().select(a, xs[0])?
                } else {
                    let store = &mut self.parts().t.store;
                    store.add(Op::Store, &[a, xs[0], xs[1]], sort)
                }
            }
            "bv2nat" | "ubv_to_int" | "sbv_to_int" => {
                let &[(at, v)] = args else {
                    return Err(wrong());
                };
                let Val::Bv(e) = v else {
                    return Err(sx.err(at, "expected a bit-vector"));
                };
                self.parts().word_to_int(e, op == "sbv_to_int")?
            }
            "fp.to_real" => {
                let &[(at, v)] = args else {
                    return Err(wrong());
                };
                let Val::Fp(e, f) = v else {
                    return Err(sx.err(at, "expected a float"));
                };
                if let Some(x) = self.cx.as_const(e)?
                    && let Some(r) = Rational::finite(f, &x)
                {
                    let r = number_of(&r);
                    return Ok(Some(Val::Term(self.parts().number(r, Sort::Real))));
                }
                let (nan, inf) = (
                    self.cx.fp_test(f, FpTest::Nan, e)?,
                    self.cx.fp_test(f, FpTest::Infinite, e)?,
                );
                let special = self.cx.bin(BinOp::Or, nan, inf)?;
                let x = self.term_of(v)?;
                let mut p = self.parts();
                let open = p.open("fp.to_real", x, Sort::Real);
                let value = p.t.store.add(Op::FloatValue, &[x], Sort::Real);
                p.t.store.choose(p.cx, special, open, value)?
            }
            _ if op.strip_prefix("is-").is_some_and(|c| {
                matches!(
                    self.parts().t.sorts.member(c),
                    Some(Member::Constructor(..))
                )
            }) =>
            {
                return self.tester(sx, id, &op[3..], args).map(Some);
            }
            _ if terms => return Err(Error::Unsupported(format!("the operator {op}"))),
            _ => return Ok(None),
        };
        self.value_of(value).map(Some)
    }

    /// A constructor or a selector applied to arguments.
    fn member(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        m: Member,
        args: &[(u32, Val)],
        result: Option<Sort>,
    ) -> Result<Val, Error> {
        let mut xs = Vec::with_capacity(args.len());
        for &(_, v) in args {
            xs.push(self.term_of(v)?);
        }
        let mut p = self.parts();
        let sorts: Vec<_> = xs.iter().map(|&x| p.t.store.sort(x)).collect();
        let wrong = || sx.err(id, "arguments a constructor or selector does not take");
        let term = match m {
            Member::Constructor(t, k) => {
                // An integer where a real is expected decides the sort only as a real.
                let mut c = p.t.sorts.constructor(t, k, &sorts, result)?;
                if c.is_none() && sorts.contains(&Sort::Int) {
                    let real = |&s: &Sort| if s == Sort::Int { Sort::Real } else { s };
                    let sorts: Vec<_> = sorts.iter().map(real).collect();
                    c = p.t.sorts.constructor(t, k, &sorts, result)?;
                }
                let c = c.ok_or_else(wrong)?;
                let made = &p.t.sorts.constructors[c as usize];
                let sort = Sort::Data(made.data);
                let fields: Vec<_> = made.fields.iter().map(|f| f.1).collect();
                for (x, s) in xs.iter_mut().zip(fields) {
                    *x = p.coerce(*x, s)?;
                }
                p.t.store.add(Op::Construct(c), &xs, sort)
            }
            Member::Field(t, k, i) => {
                let (&[x], &[sort]) = (&*xs, &*sorts) else {
                    return Err(wrong());
                };
                let c = p.t.sorts.constructor_of(sort, t, k).ok_or_else(wrong)?;
                p.field(c, i, x)
            }
        };
        self.value_of(term)
    }

    fn tester(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        name: &str,
        args: &[(u32, Val)],
    ) -> Result<Val, Error> {
        let mut p = self.parts();
        let (Some(Member::Constructor(t, k)), &[(_, Val::Term(x))]) =
            (p.t.sorts.member(name), args)
        else {
            return Err(sx.err(id, "expected a constructor and a datatype term"));
        };
        let sort = p.t.store.sort(x);
        let c = p.t.sorts.constructor_of(sort, t, k);
        let c = c.ok_or_else(|| sx.err(id, "a constructor of another datatype"))?;
        Ok(Val::Bool(p.test(c, x)?))
    }

    /// The condition that `x` matches a pattern of `match`, and the fields it binds.
    pub(in crate::smtlib) fn pattern(
        &mut self,
        sx: &Sx<'s>,
        at: u32,
        x: Val,
    ) -> Result<(Expr, Bindings<'s>), Error> {
        let wrong = || sx.err(at, "expected a pattern");
        let Val::Term(x) = x else {
            return Err(sx.err(at, "matching a term that is no datatype"));
        };
        let (head, vars) = match sx.list(at) {
            Some(list) => list.split_first().ok_or_else(wrong)?,
            None => (&at, &[][..]),
        };
        let name = sx.name(*head)?;
        let mut p = self.parts();
        let Some(Member::Constructor(t, k)) = p.t.sorts.member(name) else {
            if vars.is_empty() {
                let every = p.cx.bool(true)?;
                return Ok((every, vec![(name, Val::Term(x))]));
            }
            return Err(wrong());
        };
        let sort = p.t.store.sort(x);
        let c = p.t.sorts.constructor_of(sort, t, k).ok_or_else(wrong)?;
        if p.t.sorts.constructors[c as usize].fields.len() != vars.len() {
            return Err(wrong());
        }
        let is = p.test(c, x)?;
        let mut bound = Vec::with_capacity(vars.len());
        for (i, &v) in vars.iter().enumerate() {
            let field = self.parts().field(c, i as u32, x);
            bound.push((sx.name(v)?, self.value_of(field)?));
        }
        Ok((is, bound))
    }

    /// A constant of the combined theories that is not declared: a constructor without
    /// fields, or a language.
    pub(in crate::smtlib) fn combined_symbol(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        name: &str,
    ) -> Result<Option<Val>, Error> {
        let terms = self.parts().t;
        if let Some(m @ Member::Constructor(..)) = terms.sorts.member(name) {
            return self.member(sx, id, m, &[], None).map(Some);
        }
        let op = match name {
            "re.none" | "re.nostr" => TextOp::ReNone,
            "re.all" => TextOp::ReAll,
            "re.allchar" => TextOp::ReAny,
            _ => return Ok(None),
        };
        let t = terms.store.add(Op::Text(op), &[], Sort::Language);
        Ok(Some(Val::Term(t)))
    }

    /// `(as name sort)`, applied to `args` or alone.
    pub(in crate::smtlib) fn combined_qualified(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        head: &[u32],
        args: &[(u32, Val)],
    ) -> Result<Val, Error> {
        let &[_, name, sort] = head else {
            return Err(sx.err(id, "expected (as name sort)"));
        };
        let name = sx.name(name)?;
        let p = self.parts();
        let sort = p.t.sorts.read(sx, sort)?;
        if name == "const" {
            let Some((_, element)) = p.t.sorts.cells(sort) else {
                return Err(sx.err(id, "expected an array sort"));
            };
            let x = self.arguments(sx, id, args, &[element])?;
            let t = self.parts().t.store.add(Op::Fill, &x, sort);
            return Ok(Val::Term(t));
        }
        if let Some(m @ Member::Constructor(..)) = p.t.sorts.member(name) {
            return self.member(sx, id, m, args, Some(sort));
        }
        // How a model writes the elements of an uninterpreted sort.
        if let (Sort::Free(_), Some(k)) = (sort, name.strip_prefix("@v"))
            && let Ok(k) = k.parse::<u32>()
        {
            let count = p.t.sorts.elements.entry(sort).or_default();
            *count = (*count).max(k.saturating_add(1));
            return Ok(Val::Term(p.t.store.add(Op::Abstract(k), &[], sort)));
        }
        Err(sx.err(id, "nothing of this name and sort"))
    }

    /// Whether an indexed operator is one of the combined theories, and its value.
    pub(in crate::smtlib) fn combined_indexed(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        head: &[u32],
        args: &[(u32, Val)],
    ) -> Result<Option<Val>, Error> {
        let Some(&[_, op, ref indices @ ..]) = Some(head) else {
            return Ok(None);
        };
        let index = |i: usize| match indices.get(i) {
            Some(&at) => sx.numeral(at),
            None => Err(sx.err(id, "expected another index")),
        };
        let one = || match args {
            &[(_, v)] => Ok(v),
            _ => Err(sx.err(id, "an indexed operator takes one operand")),
        };
        let term = match (sx.name(op)?, args) {
            ("is", _) if indices.len() == 1 => {
                // The constructor may be qualified, as in `(_ is (as nil (List Int)))`.
                let name = match sx.list(indices[0]) {
                    Some(&[_, name, ..]) => name,
                    _ => indices[0],
                };
                return self.tester(sx, id, sx.name(name)?, args).map(Some);
            }
            ("int2bv" | "int_to_bv", _) => {
                let w = sx.width(id, index(0)?)?;
                let x = self.arguments(sx, id, &[(id, one()?)], &[Sort::Int])?;
                self.parts().int_to_word(x[0], w)?
            }
            ("divisible", _) => {
                let k = match sx.tok(indices[0]) {
                    super::super::Tok::Lit(text) => Int::parse(text),
                    _ => None,
                };
                let k = k.filter(|k| !k.is_zero());
                let k = k.ok_or_else(|| sx.err(id, "expected a positive index"))?;
                let x = self.arguments(sx, id, &[(id, one()?)], &[Sort::Int])?;
                let mut p = self.parts();
                let (_, r) = p.euclid(x[0], &k);
                let zero = p.number(0, Sort::Int);
                return Ok(Some(Val::Bool(p.t.store.same(p.cx, r, zero)?)));
            }
            ("to_fp", &[(at, mode), (_, Val::Term(x))]) => {
                let f = self.format(sx, id, indices[0], indices[1])?;
                let p = self.parts();
                if !p.t.store.sort(x).is_number() {
                    return Err(sx.err(id, "expected a number"));
                }
                let number = p.t.store.as_number(x).and_then(rational_of);
                if let Some(r) = number {
                    return self.round_real(sx, at, mode, f, r).map(Some);
                }
                let m = self.term_of(mode)?;
                self.parts().round(m, x, f)?
            }
            ("re.^", _) => {
                let n = index(0)?;
                return self.repeat(sx, id, args, n, n).map(Some);
            }
            ("re.loop", _) => {
                return self.repeat(sx, id, args, index(0)?, index(1)?).map(Some);
            }
            ("char", &[]) => return Ok(None),
            _ => return Ok(None),
        };
        self.value_of(term).map(Some)
    }

    fn repeat(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        args: &[(u32, Val)],
        low: u32,
        high: u32,
    ) -> Result<Val, Error> {
        let x = self.arguments(sx, id, args, &[Sort::Language])?;
        self.text(TextOp::ReLoop(low, high), &x, Sort::Language)
    }

    /// Applies a string operator. Some are formulas over others.
    fn text(&mut self, op: TextOp, args: &[Id], result: Sort) -> Result<Val, Error> {
        let p = self.parts();
        let t = p.t.store.text(op, args, result);
        if p.t.store.get(t).op != Op::Text(op) {
            return self.value_of(t);
        }
        let e = match op {
            TextOp::Prefix | TextOp::Suffix => {
                let (x, s) = (args[0], args[1]);
                let (n, m) = (p.t.store.length(x), p.t.store.length(s));
                let items = [(m, Rat::ONE), (n, Rat::MINUS_ONE)];
                let start = if op == TextOp::Prefix {
                    p.t.store.number(Rat::ZERO, Sort::Int)
                } else {
                    p.t.store.sum(&items, Rat::ZERO, Sort::Int)
                };
                let part =
                    p.t.store
                        .text(TextOp::Substring, &[s, start, n], Sort::Text);
                let fits = p.t.store.compare(p.cx, n, m, false)?;
                let same = p.t.store.same(p.cx, part, x)?;
                p.cx.bin(BinOp::And, fits, same)?
            }
            TextOp::IsDigit => {
                let code = p.t.store.text(TextOp::ToCode, args, Sort::Int);
                let (low, high) = (
                    p.t.store.number(Rat::from(48), Sort::Int),
                    p.t.store.number(Rat::from(57), Sort::Int),
                );
                let a = p.t.store.compare(p.cx, low, code, false)?;
                let b = p.t.store.compare(p.cx, code, high, false)?;
                p.cx.bin(BinOp::And, a, b)?
            }
            TextOp::LessEqual => {
                let same = p.t.store.same(p.cx, args[0], args[1])?;
                let less = p.t.store.text(TextOp::Less, args, Sort::Bool);
                let less = p.t.store.expr(p.cx, less)?;
                p.cx.bin(BinOp::Or, same, less)?
            }
            _ => return self.value_of(t),
        };
        Ok(Val::Bool(e))
    }

    /// String operators that take any number of operands, or abbreviate others.
    fn text_chain(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        op: &str,
        args: &[(u32, Val)],
    ) -> Result<Val, Error> {
        let sort = if op.starts_with("str.") {
            Sort::Text
        } else {
            Sort::Language
        };
        let xs = self.arguments(sx, id, args, &vec![sort; args.len()])?;
        let wrong = || sx.err(id, "wrong number of operands");
        let chain = match op {
            "str.++" => TextOp::Concat,
            "re.++" => TextOp::ReConcat,
            "re.union" => TextOp::ReUnion,
            "re.inter" => TextOp::ReIntersect,
            "str.<" | "str.<=" => {
                if xs.len() < 2 {
                    return Err(wrong());
                }
                let o = if op == "str.<" {
                    TextOp::Less
                } else {
                    TextOp::LessEqual
                };
                return self.comparisons(xs.len(), false, |this, i, j| {
                    match this.text(o, &[xs[i], xs[j]], Sort::Bool)? {
                        Val::Bool(e) => Ok(e),
                        _ => unreachable!("a comparison"),
                    }
                });
            }
            "re.+" | "re.opt" => {
                let &[x] = &*xs else { return Err(wrong()) };
                if op == "re.opt" {
                    return self.text(TextOp::ReLoop(0, 1), &[x], sort);
                }
                let star = self.parts().t.store.text(TextOp::ReStar, &[x], sort);
                return self.text(TextOp::ReConcat, &[x, star], sort);
            }
            "re.diff" => {
                let &[x, y] = &*xs else { return Err(wrong()) };
                let not = self.parts().t.store.text(TextOp::ReComplement, &[y], sort);
                return self.text(TextOp::ReIntersect, &[x, not], sort);
            }
            _ => return Err(Error::Unsupported(format!("the operator {op}"))),
        };
        if xs.is_empty() {
            return Err(wrong());
        }
        self.text(chain, &xs, sort)
    }

    /// The value of a float conversion where SMT-LIB leaves it open.
    pub(in crate::smtlib) fn open_conversion(
        &mut self,
        name: &str,
        x: Val,
        w: Width,
    ) -> Result<Expr, Error> {
        let x = self.term_of(x)?;
        let mut p = self.parts();
        let t = p.open(name, x, Sort::Word(w));
        p.t.store.expr(p.cx, t)
    }

    /// The sort written at `id`, as the reader around this one names it.
    pub(in crate::smtlib) fn combined_sort(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
    ) -> Result<super::super::Sort, Error> {
        use super::super::Sort as Outer;
        Ok(match self.parts().t.sorts.read(sx, id)? {
            Sort::Bool => Outer::Bool,
            Sort::Word(w) => Outer::Bv(w),
            Sort::Float(f) => Outer::Fp(f),
            Sort::Rounding => Outer::Rm,
            sort => Outer::Term(sort),
        })
    }

    /// Commands that declare something of the combined theories. `false` leaves the
    /// command to the reader around this one.
    pub(in crate::smtlib) fn combined_command(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        name: &str,
        args: &[u32],
    ) -> Result<bool, Error> {
        match (name, args) {
            ("declare-sort", &[name]) => self.parts().t.sorts.declare(sx, name, 0)?,
            ("declare-sort", &[name, n]) => {
                let n = sx.numeral(n)? as usize;
                self.parts().t.sorts.declare(sx, name, n)?;
            }
            ("define-sort", &[name, params, body]) => {
                self.parts().t.sorts.define(sx, name, params, body)?;
            }
            ("declare-datatype", &[name, body]) => {
                let arity = match sx.list(body) {
                    Some(&[par, params, _]) if sx.sym(par) == Some("par") => {
                        sx.list(params).map_or(0, <[_]>::len)
                    }
                    _ => 0,
                };
                self.datatypes(sx, &[(name, arity)], &[body])?;
            }
            ("declare-datatypes", &[heads, bodies]) => {
                let (Some(list), Some(bodies)) = (sx.list(heads), sx.list(bodies)) else {
                    return Err(sx.err(id, "expected sort declarations and datatypes"));
                };
                let mut out = Vec::with_capacity(list.len());
                for &h in list {
                    let Some(&[name, n]) = sx.list(h) else {
                        return Err(sx.err(h, "expected (name arity)"));
                    };
                    out.push((name, sx.numeral(n)? as usize));
                }
                if out.is_empty() || out.len() != bodies.len() {
                    return Err(sx.err(id, "expected one datatype for each sort"));
                }
                self.datatypes(sx, &out, bodies)?;
            }
            ("declare-fun", &[name, params, result])
                if sx.list(params).is_some_and(|p| !p.is_empty()) =>
            {
                let t = self.theory();
                let sorts = sx.list(params).unwrap_or_default();
                let params = (sorts.iter())
                    .map(|&p| t.sorts.read(sx, p))
                    .collect::<Result<_, _>>()?;
                let result = t.sorts.read(sx, result)?;
                self.function(sx, name, params, result, false)?;
            }
            ("define-fun-rec", &[name, params, result, body]) => {
                self.recursive(sx, &[[name, params, result]], &[body])?;
            }
            ("define-funs-rec", &[heads, bodies]) => {
                let (Some(list), Some(bodies)) = (sx.list(heads), sx.list(bodies)) else {
                    return Err(sx.err(id, "expected function declarations and terms"));
                };
                let mut out = Vec::with_capacity(list.len());
                for &h in list {
                    match sx.list(h) {
                        Some(&[name, params, result]) => out.push([name, params, result]),
                        _ => return Err(sx.err(h, "expected (name (parameters) sort)")),
                    }
                }
                if out.is_empty() || out.len() != bodies.len() {
                    return Err(sx.err(id, "expected one term for each function"));
                }
                self.recursive(sx, &out, bodies)?;
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    fn function(
        &mut self,
        sx: &Sx<'s>,
        at: u32,
        params: Vec<Sort>,
        result: Sort,
        given: bool,
    ) -> Result<u32, Error> {
        let name = sx.name(at)?;
        if self.taken(name) {
            return Err(sx.err(at, "already declared"));
        }
        let t = self.theory();
        let f = t.store.function(Function {
            name: name.to_string(),
            params,
            result,
            declared: true,
            given,
        });
        t.functions.insert(name.to_string(), f);
        t.function_journal.push(name.to_string());
        Ok(f)
    }

    /// Declares functions, and asserts of each that it is its term for all arguments. This is
    /// what SMT-LIB has such definitions mean. No function need be like that: with
    /// `f(x) = f(x) + 1` nothing holds.
    fn recursive(&mut self, sx: &Sx<'s>, heads: &[[u32; 3]], bodies: &[u32]) -> Result<(), Error> {
        let mut all = Vec::with_capacity(heads.len());
        for &[name, params, result] in heads {
            let mut vars: Vec<(&'s str, Val, Id)> = Vec::new();
            for (x, sort) in self.bound(sx, params)? {
                if vars.iter().any(|v| v.0 == x) {
                    return Err(sx.err(params, "two parameters of one name"));
                }
                let (v, t) = self.combined_variable(sort)?;
                vars.push((x, v, t));
            }
            let ids: Vec<Id> = vars.iter().map(|v| v.2).collect();
            let value = if ids.is_empty() {
                self.declare(sx, name, result)?;
                self.term(sx, name)?
            } else {
                let t = self.theory();
                let result = t.sorts.read(sx, result)?;
                let params = ids.iter().map(|&x| t.store.sort(x)).collect();
                let f = self.function(sx, name, params, result, true)?;
                let t = self.theory().store.add(Op::Apply(f), &ids, result);
                self.value_of(t)?
            };
            all.push((name, vars, ids, value));
        }
        for ((name, vars, ids, value), &body) in all.into_iter().zip(bodies) {
            let outer = self.scope.len();
            for &(x, v, _) in &vars {
                self.scope.push(x, Some(v));
            }
            let is = self.term(sx, body)?;
            self.scope.truncate(outer);
            let Val::Bool(same) = self.apply(sx, body, "=", &[(name, value), (body, is)])? else {
                unreachable!("an equation")
            };
            let Val::Bool(all) = self.quantified(true, &ids, same, Vec::new())? else {
                unreachable!("a formula")
            };
            self.env.out.assertions.push(all);
        }
        Ok(())
    }

    fn datatypes(
        &mut self,
        sx: &Sx<'s>,
        heads: &[(u32, usize)],
        bodies: &[u32],
    ) -> Result<(), Error> {
        let env = &mut *self.env;
        let t = env.combined.as_mut().expect("combined theories");
        let (globals, funs, functions) = (&env.globals, &env.funs, &t.functions);
        let free = |n: &str| {
            !globals.contains_key(n) && !funs.contains_key(n) && !functions.contains_key(n)
        };
        let mark = t.sorts.mark();
        let done = t.sorts.datatypes(sx, heads, bodies, free);
        if done.is_err() {
            t.sorts.forget(mark);
        }
        done
    }

    /// Declares a constant of a sort the reader of words has no values for.
    pub(in crate::smtlib) fn combined_constant(
        &mut self,
        sx: &Sx<'s>,
        at: u32,
        name: &str,
        sort: Sort,
    ) -> Result<(), Error> {
        if self.taken(name) {
            return Err(sx.err(at, "already declared"));
        }
        let t = self.parts().t.store.variable(name, sort);
        self.bind_global(sx, at, name, Val::Term(t))
    }

    /// How many values a sort has whose terms can be written down.
    pub(in crate::smtlib) fn combined_count(&mut self, sort: Sort) -> Option<u64> {
        let sorts = &self.parts().t.sorts;
        matches!(sort, Sort::Data(_)).then(|| sorts.count(sort))?
    }

    /// The `k`-th of them.
    pub(in crate::smtlib) fn combined_value(&mut self, sort: Sort, k: u64) -> Result<Val, Error> {
        let mut p = self.parts();
        let v = super::model::nth(p.t.sorts, sort, k)
            .ok_or_else(|| Error::Unsupported("a value of a quantified sort".into()))?;
        let none = &mut |_: &mut Store, _, _| {
            Err(Error::Unsupported("a value of a quantified sort".into()))
        };
        Ok(Val::Term(p.written(&v, sort, none)?))
    }

    /// That terms are all different, as an assertion: each has a number of its own. `None` where
    /// that has no advantage over pairs.
    pub(in crate::smtlib) fn all_different(
        &mut self,
        args: &[(u32, Val)],
    ) -> Result<Option<Val>, Error> {
        let mut xs = Vec::with_capacity(args.len());
        for &(_, v) in args {
            xs.push(self.term_of(v)?);
        }
        let mut p = self.parts();
        let real = xs.iter().any(|&x| p.t.store.sort(x) == Sort::Real);
        let sort = if real {
            Sort::Real
        } else {
            p.t.store.sort(xs[0])
        };
        if sort.is_word() {
            return Ok(None);
        }
        for x in &mut xs {
            match p.coerce(*x, sort) {
                Ok(new) => *x = new,
                Err(_) => return Ok(None),
            }
        }
        let numbers = p.t.sorts.numbering(xs.len());
        let f = p.t.store.function(Function {
            name: "distinct".into(),
            params: vec![sort],
            result: numbers,
            declared: false,
            given: false,
        });
        let mut all = p.cx.bool(true)?;
        for (i, &x) in xs.iter().enumerate() {
            let own = p.t.store.add(Op::Apply(f), &[x], numbers);
            let i = p.t.store.add(Op::Abstract(i as u32), &[], numbers);
            let e = p.t.store.same(p.cx, own, i)?;
            all = p.cx.bin(BinOp::And, all, e)?;
        }
        Ok(Some(Val::Bool(all)))
    }

    /// A new variable for a quantifier, and its term.
    pub(in crate::smtlib) fn combined_variable(
        &mut self,
        sort: BoundSort,
    ) -> Result<(Val, Id), Error> {
        let sort = match sort {
            BoundSort::Term(sort) => sort,
            BoundSort::Bool => Sort::Bool,
            BoundSort::Bv(w) => Sort::Word(w),
            BoundSort::Fp(f) => Sort::Float(f),
            BoundSort::Rm => Sort::Rounding,
            BoundSort::Free(_) => unreachable!("a sort of the reader around this one"),
        };
        let t = self.parts().t.store.bound(sort);
        Ok((self.value_of(t)?, t))
    }

    /// That `body` holds for all values of the variables, or for some.
    pub(in crate::smtlib) fn quantified(
        &mut self,
        forall: bool,
        vars: &[Id],
        body: Expr,
        patterns: Vec<Box<[Id]>>,
    ) -> Result<Val, Error> {
        let mut p = self.parts();
        Ok(Val::Bool(if forall {
            p.forall(vars, body, patterns)?
        } else {
            let not = p.cx.un(UnOp::Not, body)?;
            let e = p.forall(vars, not, patterns)?;
            p.cx.un(UnOp::Not, e)?
        }))
    }

    /// A new constant of the sort, for a variable a quantifier asks a witness of.
    pub(in crate::smtlib) fn combined_witness(&mut self, sort: Sort) -> Val {
        Val::Term(self.parts().t.store.witness(sort))
    }
}

/// The exact value of a float as a number here.
pub(super) fn number_of(r: &Rational) -> Rat {
    let (negative, num, den) = r.limbs();
    let x = Rat::new(Int::from_limbs(&num), Int::from_limbs(&den));
    if negative { x.neg() } else { x }
}

pub(super) fn rational_of(x: &Rat) -> Option<Rational> {
    if x.num().bits() > 1280 || x.den().bits() > 1280 {
        return None;
    }
    Some(Rational::from_limbs(
        x.is_negative(),
        &x.num().abs().low_limbs(20),
        &x.den().low_limbs(20),
    ))
}
