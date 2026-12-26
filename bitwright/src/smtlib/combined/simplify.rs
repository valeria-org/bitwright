//! Before a search: constants the assertions define are replaced by what they equal, and
//! everything is built again by the constructors that simplify. A model gives the
//! constants back.

use super::Theory;
use super::big::{Int, Rat};
use super::model::{Evaluator, Model};
use super::read::{Parts, number_of};
use super::terms::{Atom, Id, Leaf, Op, Sort};
use crate::expr::OpCode;
use crate::fp::exact::Rational;
use crate::hash::{IdMap, IdSet};
use crate::{Context, Error, Expr, UnOp};

/// Rounds of substitution: what is known simplifies the rest, which can define more.
const PASSES: usize = 24;
/// Steps that looking for cyclic definitions may take in one pass.
const STEPS: usize = 1 << 24;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Item {
    Term(Id),
    Expr(u32),
}

/// What was replaced, in the order of the passes.
#[derive(Default)]
pub(super) struct Solved {
    passes: Vec<Pass>,
}

/// Constants and the values that replaced them.
struct Pass {
    terms: Vec<(Id, Id)>,
    words: Vec<(Expr, Expr)>,
}

impl Solved {
    /// Adds the replaced constants to a model of the rest.
    pub(super) fn complete(&self, cx: &Context, t: &Theory, m: &mut Model) -> Result<(), Error> {
        for Pass { terms, words } in self.passes.iter().rev() {
            let mut constants = Vec::with_capacity(terms.len());
            let mut symbols = Vec::with_capacity(words.len());
            {
                let mut eval = Evaluator::new(cx, &t.store, &t.sorts, m);
                for &(x, value) in terms {
                    constants.push((x, eval.term(value)?));
                }
                for &(x, value) in words {
                    symbols.push((x, eval.expr(value)?));
                }
            }
            constants.into_iter().for_each(|(x, v)| m.set(x, v));
            symbols.into_iter().for_each(|(x, v)| m.set_word(x, v));
        }
        Ok(())
    }
}

/// Definitions found in one pass.
#[derive(Default)]
struct Definitions {
    terms: IdMap<Id, Id>,
    words: IdMap<u32, Expr>,
    /// Atoms with one truth value throughout.
    facts: IdMap<u32, bool>,
    /// Everything the accepted definitions mention.
    used: IdSet<u64>,
    steps: usize,
}

fn code(i: Item) -> u64 {
    match i {
        Item::Term(t) => u64::from(t) << 1,
        Item::Expr(e) => u64::from(e) << 1 | 1,
    }
}

fn parts_of(p: &Parts<'_>, i: Item, out: &mut Vec<Item>) {
    match i {
        Item::Term(t) => {
            let term = p.t.store.get(t);
            out.extend(term.args.iter().map(|&a| Item::Term(a)));
            if let Op::Word(e) | Op::If(e) = term.op {
                out.push(Item::Expr(e.index()));
            }
        }
        Item::Expr(e) => match p.t.store.leaves.get(&e) {
            Some(&Leaf::Term(t)) => out.push(Item::Term(t)),
            Some(&Leaf::Atom(a)) => match &p.t.store.atoms[a as usize].0 {
                Atom::Below { row, .. } => {
                    let row = &p.t.store.rows[*row as usize];
                    out.extend(row.terms.iter().map(|t| Item::Term(t.0)));
                }
                Atom::Same(x, y) => out.extend([Item::Term(*x), Item::Term(*y)]),
                Atom::Test(_, x) | Atom::Truth(x) => out.push(Item::Term(*x)),
            },
            None => out.extend(p.cx.node(e).children().map(Item::Expr)),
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
            if i == x {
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
                _ => parts_of(p, i, &mut stack),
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
    /// core has to name may define any.
    pub(super) fn solve_definitions(
        &mut self,
        hard: &mut Vec<Expr>,
        soft: &mut [Expr],
    ) -> Result<Solved, Error> {
        let mut solved = Solved::default();
        let mut facts = 0;
        for _ in 0..PASSES {
            *hard = self.conjuncts(hard)?;
            let d = self.definitions(hard)?;
            if d.terms.is_empty() && d.words.is_empty() && d.facts.len() <= facts {
                break;
            }
            facts = d.facts.len();
            let mut r = Rewriter {
                p: Parts {
                    cx: self.cx,
                    t: self.t,
                },
                d: &d,
                terms: IdMap::default(),
                exprs: IdMap::default(),
            };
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
            // The terms of a comparison stay known under its new form.
            for (a, b, e) in r.p.t.words.clone() {
                if r.done(Item::Expr(e.index())) {
                    let (x, y, new) = (r.expr(a)?, r.expr(b)?, r.expr(e)?);
                    if new != e && r.p.cx.as_const(new)?.is_none() {
                        r.p.t.words.push((x, y, new));
                    }
                }
            }
            solved.passes.push(Pass { terms, words });
        }
        Ok(solved)
    }

    /// The expression without a negation around it, and whether there was none.
    fn literal(&self, e: Expr) -> (Expr, bool) {
        let n = self.cx.node(e.index());
        if n.op == OpCode::Not {
            (self.cx.handle(n.a), false)
        } else {
            (e, true)
        }
    }

    /// The assertions split at every conjunction, without repetition and without those that
    /// always hold.
    fn conjuncts(&mut self, hard: &[Expr]) -> Result<Vec<Expr>, Error> {
        // An equality of numbers is two comparisons, and worth more in one piece.
        let whole: IdSet<u32> = (self.t.store.equalities.iter())
            .map(|(_, _, e)| e.index())
            .collect();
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
                OpCode::And if positive && !whole.contains(&e) => {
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

    fn definitions(&mut self, hard: &[Expr]) -> Result<Definitions, Error> {
        let mut sides: IdMap<u32, (Id, Id)> = IdMap::default();
        for &(a, b, e) in &self.t.store.equalities {
            sides.insert(e.index(), (a, b));
        }
        let words: IdMap<u32, (Expr, Expr)> = (self.t.words.iter())
            .map(|&(a, b, e)| (e.index(), (a, b)))
            .collect();
        let mut d = Definitions::default();
        for &e in hard {
            let (atom, positive) = self.literal(e);
            let i = atom.index();
            if positive && let Some(&(a, b)) = sides.get(&i) {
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
        let items = [(a, Rat::ONE), (b, Rat::MINUS_ONE)];
        let sum = self.t.store.sum(&items, Rat::ZERO, Sort::Real);
        let (terms, c) = self.t.store.parts(sum);
        for (i, (x, k)) in terms.iter().enumerate() {
            let sort = self.t.store.sort(*x);
            if !self.is_constant(*x) || d.defined(Item::Term(*x)) {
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
            if d.accept(self, Item::Term(*x), Item::Term(value)) {
                d.terms.insert(*x, value);
                return;
            }
        }
    }
}

struct Rewriter<'a, 'd> {
    p: Parts<'a>,
    d: &'d Definitions,
    terms: IdMap<Id, Id>,
    exprs: IdMap<u32, u32>,
}

impl Rewriter<'_, '_> {
    fn term(&mut self, t: Id) -> Result<Id, Error> {
        self.run(Item::Term(t))?;
        Ok(self.terms[&t])
    }

    fn expr(&mut self, e: Expr) -> Result<Expr, Error> {
        self.run(Item::Expr(e.index()))?;
        Ok(self.p.cx.handle(self.exprs[&e.index()]))
    }

    /// An atom rebuilt, whatever is known of its truth.
    fn atom(&mut self, e: Expr) -> Result<Expr, Error> {
        let mut parts = Vec::new();
        parts_of(&self.p, Item::Expr(e.index()), &mut parts);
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
                    _ => parts_of(&self.p, i, &mut parts),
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

    fn reform(&mut self, e: u32) -> Result<u32, Error> {
        let p = &mut self.p;
        let Some(&leaf) = p.t.store.leaves.get(&e) else {
            let n = p.cx.node(e);
            let mut kids = [n.a, n.b, n.c];
            let mut changed = false;
            for (k, c) in n.children().enumerate() {
                let new = self.exprs[&c];
                changed |= new != c;
                kids[k] = new;
            }
            return if changed {
                p.cx.rebuild(e, kids)
            } else {
                Ok(e)
            };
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

    fn remake(&mut self, t: Id) -> Result<Id, Error> {
        let term = self.p.t.store.get(t).clone();
        let args: Vec<Id> = term.args.iter().map(|a| self.terms[a]).collect();
        let sort = term.sort;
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
                None => p.t.store.add(Op::Quotient, &args, sort),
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
