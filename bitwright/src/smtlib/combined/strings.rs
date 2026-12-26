//! Strings. Lengths are integers of the shared arithmetic, so a complete assignment
//! says how long every string is. Concatenations in one class are compared piece by
//! piece at those lengths. What remains free takes a value its languages, codes and
//! neighbours allow, and every other operator is checked on the values.

use super::Stop;
use super::big::{Int, Rat};
use super::engine::{Engine, Lemma, Relevant, Round};
use super::model::Value;
use super::terms::{Atom, Id, Op, Sort, TextOp};
use super::text::{evaluate, language};
use crate::hash::{IdMap, IdSet};
use crate::prove::Unknown;
use crate::prove::sat::Lit;
use crate::smtlib::session::strings::{Op as Regular, Work, regular::Language};
use crate::{BinOp, Expr, UnOp};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// The largest code point of SMT-LIB strings.
const LAST: i64 = 0x2ffff;
/// Longer strings are not written out.
const LONG: usize = 1 << 20;

/// A piece of a normal form: known letters, or a class of strings of some length.
#[derive(Clone, Debug)]
enum Piece {
    Letters(Rc<[u32]>),
    Class { node: u32, length: usize },
}

impl Piece {
    fn len(&self) -> usize {
        match self {
            Self::Letters(w) => w.len(),
            Self::Class { length, .. } => *length,
        }
    }
}

/// What a class is made of, and the equal nodes that say so.
#[derive(Clone, Default)]
struct Form {
    pieces: Vec<Piece>,
    pairs: Vec<(u32, u32)>,
}

/// A string whose class an operator of the search has something to say about.
struct Wish {
    language: Language,
    holds: bool,
    term: Id,
}

impl Engine<'_, '_> {
    fn text_term(&mut self, op: TextOp, args: &[Id], sort: Sort) -> Id {
        self.store.text(op, args, sort)
    }

    /// The node-level length of any string term: equal strings have equal ones.
    fn raw_length(&mut self, t: Id) -> Id {
        self.store.add(Op::Text(TextOp::Length), &[t], Sort::Int)
    }

    fn whole(&mut self, x: i64) -> Id {
        self.store.number(x.into(), Sort::Int)
    }

    fn less(&mut self, a: Id, b: Id, strict: bool) -> Result<Expr, Stop> {
        Ok(self.store.compare(self.cx, a, b, strict)?)
    }

    fn equal(&mut self, a: Id, b: Id) -> Result<Expr, Stop> {
        Ok(self.store.same(self.cx, a, b)?)
    }

    fn all(&mut self, es: &[Expr]) -> Result<Expr, Stop> {
        let mut out = self.cx.bool(true)?;
        for &e in es {
            out = self.cx.bin(BinOp::And, out, e)?;
        }
        Ok(out)
    }

    fn not(&mut self, e: Expr) -> Result<Expr, Stop> {
        Ok(self.cx.un(UnOp::Not, e)?)
    }

    fn part(&mut self, t: Id, k: u32) -> Id {
        self.store.add(Op::Part(k), &[t], Sort::Text)
    }

    fn join(&mut self, parts: &[Id]) -> Id {
        self.store.concat(parts)
    }

    /// What holds of every string, and what its operator makes of it.
    pub(super) fn define_string(&mut self, t: Id) -> Result<(), Stop> {
        let raw = self.raw_length(t);
        self.need(raw)?;
        let empty = self.join(&[]);
        let term = self.store.get(t).clone();
        let sum = self.store.length(t);
        if sum != raw {
            let e = self.equal(raw, sum)?;
            return self.define(t, e);
        }
        let zero = self.whole(0);
        let e = self.less(zero, raw, false)?;
        self.define(t, e)?;
        let (none, is) = (self.equal(raw, zero)?, self.equal(t, empty)?);
        let e = self.cx.cmp(crate::CmpOpExt::Eq, none, is)?;
        self.define(t, e)?;
        let Op::Text(op) = term.op else {
            return Ok(());
        };
        match (op, &*term.args) {
            (TextOp::Substring, &[s, i, n]) => {
                let len = self.store.length(s);
                let inside = [
                    self.less(zero, i, false)?,
                    self.less(i, len, true)?,
                    self.less(zero, n, true)?,
                ];
                let inside = self.all(&inside)?;
                let (p, q) = (self.part(t, 0), self.part(t, 1));
                let (lp, lq) = (self.store.length(p), self.store.length(q));
                let whole = self.join(&[p, t, q]);
                let end = self
                    .store
                    .sum(&[(i, Rat::ONE), (n, Rat::ONE)], Rat::ZERO, Sort::Int);
                let fits = self.less(end, len, false)?;
                let (exact, rest) = (self.equal(raw, n)?, self.equal(lq, zero)?);
                let facts = [
                    self.equal(s, whole)?,
                    self.equal(lp, i)?,
                    self.cx.select(fits, exact, rest)?,
                ];
                let facts = self.all(&facts)?;
                let e = self.cx.select(inside, facts, is)?;
                self.define(t, e)?;
            }
            (TextOp::Replace, &[s, x, u]) => {
                let nothing = self.equal(x, empty)?;
                let front = self.join(&[u, s]);
                let front = self.equal(t, front)?;
                let has = self.text_term(TextOp::Contains, &[s, x], Sort::Bool);
                let has = self.store.expr(self.cx, has)?;
                let same = self.equal(t, s)?;
                let (p, q) = (self.part(t, 0), self.part(t, 1));
                let (old, new) = (self.join(&[p, x, q]), self.join(&[p, u, q]));
                let facts = [
                    self.equal(s, old)?,
                    self.equal(t, new)?,
                    self.first(s, p, x)?,
                ];
                let facts = self.all(&facts)?;
                let e = self.cx.select(has, facts, same)?;
                let e = self.cx.select(nothing, front, e)?;
                self.define(t, e)?;
            }
            (TextOp::FromCode, &[n]) => {
                let last = self.whole(LAST);
                let valid = [self.less(zero, n, false)?, self.less(n, last, false)?];
                let valid = self.all(&valid)?;
                let code = self.text_term(TextOp::ToCode, &[t], Sort::Int);
                let e = self.equal(code, n)?;
                let e = self.cx.select(valid, e, is)?;
                self.define(t, e)?;
            }
            (TextOp::FromInt, &[n]) => {
                let negative = self.less(n, zero, true)?;
                let back = self.text_term(TextOp::ToInt, &[t], Sort::Int);
                let e = self.equal(back, n)?;
                let e = self.cx.select(negative, is, e)?;
                self.define(t, e)?;
            }
            _ => {}
        }
        Ok(())
    }

    /// That `x` occurs in `s` right after `p`, and nowhere before. `x` is not empty.
    fn first(&mut self, s: Id, p: Id, x: Id) -> Result<Expr, Stop> {
        let (lp, lx) = (self.store.length(p), self.store.length(x));
        let zero = self.whole(0);
        let end = self
            .store
            .sum(&[(lp, Rat::ONE), (lx, Rat::ONE)], Rat::MINUS_ONE, Sort::Int);
        let before = self.text_term(TextOp::Substring, &[s, zero, end], Sort::Text);
        let has = self.text_term(TextOp::Contains, &[before, x], Sort::Bool);
        let has = self.store.expr(self.cx, has)?;
        self.not(has)
    }

    /// What an operator from strings to numbers or truth values says.
    pub(super) fn define_text(&mut self, t: Id, op: TextOp, args: &[Id]) -> Result<(), Stop> {
        let zero = self.whole(0);
        match (op, args) {
            (TextOp::Contains, &[s, x]) => {
                let e = self.store.expr(self.cx, t)?;
                let (p, q) = (self.part(t, 0), self.part(t, 1));
                let whole = self.join(&[p, x, q]);
                let same = self.equal(s, whole)?;
                let e = self.implies(e, same)?;
                self.define(t, e)?;
                let (n, m) = (self.store.length(x), self.store.length(s));
                let (e, nothing) = (self.store.expr(self.cx, t)?, self.equal(n, zero)?);
                let e1 = self.implies(nothing, e)?;
                self.define(t, e1)?;
                let fits = self.less(n, m, false)?;
                let e = self.implies(e, fits)?;
                self.define(t, e)?;
            }
            (TextOp::Index, &[s, x, i]) => {
                let len = self.store.length(s);
                let valid = [self.less(zero, i, false)?, self.less(i, len, false)?];
                let valid = self.all(&valid)?;
                let items = [(len, Rat::ONE), (i, Rat::MINUS_ONE)];
                let left = self.store.sum(&items, Rat::ZERO, Sort::Int);
                let rest = self.text_term(TextOp::Substring, &[s, i, left], Sort::Text);
                let has = self.text_term(TextOp::Contains, &[rest, x], Sort::Bool);
                let has = self.store.expr(self.cx, has)?;
                let minus = self.whole(-1);
                let none = self.equal(t, minus)?;
                let (p, q) = (self.part(t, 0), self.part(t, 1));
                let whole = self.join(&[p, x, q]);
                let lp = self.store.length(p);
                let place = self
                    .store
                    .sum(&[(i, Rat::ONE), (lp, Rat::ONE)], Rat::ZERO, Sort::Int);
                let lx = self.store.length(x);
                let (nothing, start) = (self.equal(lx, zero)?, self.equal(t, i)?);
                let facts = [
                    self.equal(rest, whole)?,
                    self.equal(t, place)?,
                    self.first(rest, p, x)?,
                ];
                let facts = self.all(&facts)?;
                let found = self.cx.select(nothing, start, facts)?;
                let some = self.all(&[valid, has])?;
                let e = self.cx.select(some, found, none)?;
                self.define(t, e)?;
            }
            (TextOp::ToCode, &[s]) => {
                let (len, one) = (self.store.length(s), self.whole(1));
                let (last, minus) = (self.whole(LAST), self.whole(-1));
                let single = self.equal(len, one)?;
                let range = [self.less(zero, t, false)?, self.less(t, last, false)?];
                let range = self.all(&range)?;
                let none = self.equal(t, minus)?;
                let e = self.cx.select(single, range, none)?;
                self.define(t, e)?;
            }
            (TextOp::ToInt, _) => {
                let minus = self.whole(-1);
                let e = self.less(minus, t, false)?;
                self.define(t, e)?;
            }
            _ => {}
        }
        Ok(())
    }

    fn string_length(&self, n: u32) -> Option<usize> {
        // Some node of the class has a length the arithmetic knows.
        let length = |m: u32| {
            let t = self
                .store
                .find(&Op::Text(TextOp::Length), &[self.term(m)])?;
            self.node(t).map(|_| self.number_value(t))
        };
        let v = self.graph.members(n).find_map(length)?;
        usize::try_from(v.num().small().filter(|_| v.is_int())?).ok()
    }

    /// Values for string classes, or lemmas about them.
    pub(super) fn texts(
        &mut self,
        relevant: &Relevant,
        round: &mut Round,
    ) -> Result<IdMap<u32, Rc<[u32]>>, Stop> {
        let mut classes: Vec<u32> = Vec::new();
        let mut members: IdMap<u32, Vec<u32>> = IdMap::default();
        let mut todo: Vec<u32> = Vec::new();
        for &t in relevant.terms.iter().rev() {
            if let (Sort::Text, Some(n)) = (self.store.sort(t), self.node(t)) {
                todo.push(n);
            }
        }
        // A lemma may have written a string as pieces no assertion mentions.
        while let Some(n) = todo.pop() {
            let root = self.graph.root(n);
            if members.contains_key(&root) {
                continue;
            }
            classes.push(root);
            let whole =
                |&m: &u32| matches!(self.store.get(self.term(m)).op, Op::Text(TextOp::Concat));
            let mut all: Vec<u32> = self.graph.members(n).filter(whole).collect();
            all.sort_unstable();
            self.budget.charge(all.len() + 1)?;
            todo.extend(all.iter().flat_map(|&m| self.graph.args(m)));
            members.insert(root, all);
        }
        let mut values: IdMap<u32, Rc<[u32]>> = IdMap::default();
        if classes.is_empty() {
            return Ok(values);
        }
        // Definitions speak of these too.
        let forms = self.normal_forms(&classes, &members, round)?;
        if !round.is_empty() {
            return Ok(values);
        }
        let mut free: Vec<u32> = Vec::new();
        for &c in &classes {
            for p in &forms[&c].pieces {
                if let Piece::Class { node, .. } = p {
                    let r = self.graph.root(*node);
                    if !free.contains(&r) {
                        free.push(r);
                    }
                }
            }
        }
        self.pick(relevant, &forms, &free, &mut values, round)?;
        if !round.is_empty() {
            return Ok(values);
        }
        for &c in &classes {
            if !values.contains_key(&c) {
                let mut w = Vec::new();
                for p in &forms[&c].pieces {
                    match p {
                        Piece::Letters(l) => w.extend_from_slice(l),
                        Piece::Class { node, .. } => {
                            w.extend_from_slice(&values[&self.graph.root(*node)]);
                        }
                    }
                }
                values.insert(c, w.into());
            }
        }
        self.judge(relevant, &values, round)?;
        Ok(values)
    }

    /// Writes every class as letters and classes that are no concatenation, and compares the
    /// ways a class has.
    fn normal_forms(
        &mut self,
        classes: &[u32],
        members: &IdMap<u32, Vec<u32>>,
        round: &mut Round,
    ) -> Result<IdMap<u32, Form>, Stop> {
        let mut forms: IdMap<u32, Form> = IdMap::default();
        let mut open = IdSet::default();
        for &c in classes {
            let mut stack = vec![(c, false)];
            while let Some((c, ready)) = stack.pop() {
                if forms.contains_key(&c) {
                    continue;
                }
                self.budget.charge(1)?;
                if let Some(v) = self.graph.value(c) {
                    let Op::Letters(w) = &self.store.get(self.term(v)).op else {
                        unreachable!("a string constant")
                    };
                    let w: Rc<[u32]> = w.to_vec().into();
                    let pieces = if w.is_empty() {
                        vec![]
                    } else {
                        vec![Piece::Letters(w)]
                    };
                    forms.insert(
                        c,
                        Form {
                            pieces,
                            pairs: vec![],
                        },
                    );
                    continue;
                }
                let Some(&whole) = members[&c].first() else {
                    let Some(length) = self.string_length(c) else {
                        return Err(Stop(Unknown::Unsupported(
                            "a string without a length".into(),
                        )));
                    };
                    let pieces = vec![Piece::Class { node: c, length }];
                    forms.insert(
                        c,
                        Form {
                            pieces,
                            pairs: vec![],
                        },
                    );
                    continue;
                };
                if !ready {
                    if !open.insert(c) {
                        // It contains itself: the other pieces are empty, which their
                        // lengths say already, or will.
                        let Some(length) = self.string_length(c) else {
                            return Err(Stop(Unknown::Unsupported(
                                "a string without a length".into(),
                            )));
                        };
                        let pieces = vec![Piece::Class { node: c, length }];
                        forms.insert(
                            c,
                            Form {
                                pieces,
                                pairs: vec![],
                            },
                        );
                        continue;
                    }
                    stack.push((c, true));
                    let args = self.graph.args(whole).iter();
                    stack.extend(args.map(|&a| (self.graph.root(a), false)));
                    continue;
                }
                let form = self.expand(whole, &forms);
                forms.insert(c, form);
            }
        }
        for &c in classes {
            let base = forms[&c].clone();
            for &n in &members[&c] {
                let other = self.expand(n, &forms);
                self.align(c, n, &base, &other, round)?;
                if round.lemmas.len() > 16 {
                    return Ok(forms);
                }
            }
        }
        Ok(forms)
    }

    fn expand(&self, whole: u32, forms: &IdMap<u32, Form>) -> Form {
        let mut out = Form::default();
        out.pairs.push((whole, whole));
        for &a in self.graph.args(whole) {
            let root = self.graph.root(a);
            let f = &forms[&root];
            out.pairs.extend_from_slice(&f.pairs);
            // The form belongs to whichever member it came from.
            let from = f.pairs.first().map(|p| p.0);
            let from = from.or_else(|| self.graph.value(root));
            if let Some(from) = from {
                out.pairs.push((a, from));
            }
            for p in &f.pieces {
                match (out.pieces.last_mut(), p) {
                    (Some(Piece::Letters(l)), Piece::Letters(w)) => {
                        *l = l.iter().chain(w.iter()).copied().collect();
                    }
                    (_, Piece::Class { node, length }) if *node == root => {
                        out.pieces.push(Piece::Class {
                            node: a,
                            length: *length,
                        });
                    }
                    (_, p) => out.pieces.push(p.clone()),
                }
            }
        }
        out
    }

    /// The lemma a first difference between two forms of one class calls for.
    fn align(
        &mut self,
        class: u32,
        n: u32,
        a: &Form,
        b: &Form,
        round: &mut Round,
    ) -> Result<(), Stop> {
        let (mut x, mut y) = (a.pieces.iter().cloned(), b.pieces.iter().cloned());
        let (mut p, mut q) = (x.next(), y.next());
        loop {
            self.budget.charge(1)?;
            let (u, v) = match (p.take(), q.take()) {
                (Some(u), Some(v)) => (u, v),
                (None, None) => return Ok(()),
                // Of the same length, so the rest is empty and will be known to be.
                (Some(rest), None) | (None, Some(rest)) => {
                    if rest.len() == 0 {
                        return Ok(());
                    }
                    let mut pairs = a.pairs.clone();
                    pairs.extend_from_slice(&b.pairs);
                    pairs.push((self.anchor(class, a), n));
                    let unless = self.graph.explain(&pairs);
                    if let Piece::Class { node, .. } = rest {
                        let t = self.term(node);
                        let empty = self.join(&[]);
                        let any = vec![self.equal(t, empty)?];
                        round.lemmas.push(Lemma { any, unless });
                    } else {
                        round.lemmas.push(Lemma {
                            any: vec![],
                            unless,
                        });
                    }
                    return Ok(());
                }
            };
            let any = match (&u, &v) {
                (Piece::Letters(l), Piece::Letters(m)) => {
                    let k = l.len().min(m.len());
                    if l[..k] == m[..k] {
                        let rest =
                            |w: &Rc<[u32]>| (w.len() > k).then(|| Piece::Letters(w[k..].into()));
                        p = rest(l).or_else(|| x.next());
                        q = rest(m).or_else(|| y.next());
                        continue;
                    }
                    Vec::new()
                }
                (Piece::Class { node: s, .. }, Piece::Class { node: t, .. })
                    if self.graph.root(*s) == self.graph.root(*t) =>
                {
                    // Equal pieces, though perhaps through other nodes.
                    p = x.next();
                    q = y.next();
                    continue;
                }
                (Piece::Letters(l), Piece::Class { node, length })
                | (Piece::Class { node, length }, Piece::Letters(l)) => {
                    let t = self.term(*node);
                    let len = self.store.length(t);
                    if *length < l.len() {
                        let n = self.whole(*length as i64);
                        let is = self.equal(len, n)?;
                        let w = self
                            .store
                            .add(Op::Letters(l[..*length].into()), &[], Sort::Text);
                        vec![self.not(is)?, self.equal(t, w)?]
                    } else {
                        let n = self.whole(l.len() as i64);
                        let fits = self.less(n, len, false)?;
                        let w = self.store.add(Op::Letters((**l).into()), &[], Sort::Text);
                        let rest = self.tail(t, w);
                        let whole = self.join(&[w, rest]);
                        vec![self.not(fits)?, self.equal(t, whole)?]
                    }
                }
                (Piece::Class { node: s, length: i }, Piece::Class { node: t, length: j }) => {
                    let (s, t) = (self.term(*s), self.term(*t));
                    let (ls, lt) = (self.store.length(s), self.store.length(t));
                    if i == j {
                        let same = self.equal(ls, lt)?;
                        vec![self.not(same)?, self.equal(s, t)?]
                    } else {
                        let ((s, ls), (t, lt)) = if i < j {
                            ((s, ls), (t, lt))
                        } else {
                            ((t, lt), (s, ls))
                        };
                        let shorter = self.less(ls, lt, true)?;
                        let rest = self.tail(t, s);
                        let whole = self.join(&[s, rest]);
                        vec![self.not(shorter)?, self.equal(t, whole)?]
                    }
                }
            };
            // The pieces before are the same classes, and all in one class with the whole.
            let mut pairs = a.pairs.clone();
            pairs.extend_from_slice(&b.pairs);
            pairs.push((self.anchor(class, a), n));
            self.matched(a, b, &mut pairs);
            let unless = self.graph.explain(&pairs);
            round.lemmas.push(Lemma { any, unless });
            return Ok(());
        }
    }

    /// The node a form of a class was read from.
    fn anchor(&self, class: u32, f: &Form) -> u32 {
        let from = f.pairs.first().map(|p| p.0);
        from.or_else(|| self.graph.value(class)).unwrap_or(class)
    }

    /// The equalities behind the pieces two forms share from the start.
    fn matched(&self, a: &Form, b: &Form, pairs: &mut Vec<(u32, u32)>) {
        let nodes = |f: &Form| -> Vec<u32> {
            let node = |p: &Piece| match p {
                Piece::Class { node, .. } => Some(*node),
                Piece::Letters(_) => None,
            };
            f.pieces.iter().filter_map(node).collect()
        };
        for (s, t) in nodes(a).into_iter().zip(nodes(b)) {
            if self.graph.root(s) != self.graph.root(t) {
                break;
            }
            pairs.push((s, t));
        }
    }

    /// What is left of `t` after `front`, once it begins with it.
    fn tail(&mut self, t: Id, front: Id) -> Id {
        let key = self
            .store
            .add(Op::Text(TextOp::Prefix), &[front, t], Sort::Bool);
        self.part(key, 0)
    }

    /// Gives every free class a value.
    fn pick(
        &mut self,
        relevant: &Relevant,
        forms: &IdMap<u32, Form>,
        free: &[u32],
        values: &mut IdMap<u32, Rc<[u32]>>,
        round: &mut Round,
    ) -> Result<(), Stop> {
        // Letters that occur in the script would match its patterns by accident.
        let mut spent: HashSet<u32> = HashSet::new();
        for &t in &relevant.terms {
            if let Op::Letters(w) = &self.store.get(t).op {
                spent.extend(w.iter());
            }
        }
        let mut wishes: IdMap<u32, Vec<Wish>> = IdMap::default();
        let mut codes: IdMap<u32, (u32, Id)> = IdMap::default();
        let mut numbers: IdMap<u32, Int> = IdMap::default();
        for &t in &relevant.terms {
            let term = self.store.get(t);
            let Op::Text(op) = term.op else { continue };
            let args = term.args.clone();
            let Some(n) = args.first().and_then(|&s| self.node(s)) else {
                continue;
            };
            let root = self.graph.root(n);
            match op {
                TextOp::In => {
                    let Some(l) = language(self.store, args[1]) else {
                        continue;
                    };
                    let e = self.store.expr(self.cx, t)?;
                    wishes.entry(root).or_default().push(Wish {
                        language: l,
                        holds: self.holds(e.index()) == Some(true),
                        term: t,
                    });
                }
                TextOp::ToCode => {
                    let v = self.number_value(t);
                    if let Some(c) = v.num().small().and_then(|c| u32::try_from(c).ok()) {
                        codes.insert(root, (c, t));
                    }
                }
                TextOp::ToInt => {
                    let v = self.number_value(t);
                    if !v.is_negative() {
                        numbers.insert(root, v.num().clone());
                    }
                }
                _ => {}
            }
        }
        let mut used: HashMap<Rc<[u32]>, u32> = HashMap::new();
        let mut roots: Vec<u32> = wishes.keys().copied().collect();
        roots.sort_unstable();
        // Concatenations in a language settle several pieces at once.
        for r in roots {
            let ws = &wishes[&r];
            let form = &forms[&r];
            let mut fixed: Vec<Option<u32>> = Vec::new();
            let mut firm: Vec<Option<u32>> = Vec::new();
            for p in &form.pieces {
                if fixed.len() + p.len() > LONG {
                    return Err(Stop(Unknown::Unsupported("a string this long".into())));
                }
                match p {
                    Piece::Letters(w) => {
                        fixed.extend(w.iter().map(|&c| Some(c)));
                        firm.extend(w.iter().map(|&c| Some(c)));
                    }
                    Piece::Class { node, length } => {
                        let root = self.graph.root(*node);
                        firm.extend(std::iter::repeat_n(None, *length));
                        match (values.get(&root), codes.get(&root)) {
                            (Some(w), _) => fixed.extend(w.iter().map(|&c| Some(c))),
                            (None, Some(&(c, _))) if *length == 1 => fixed.push(Some(c)),
                            _ => fixed.extend(std::iter::repeat_n(None, *length)),
                        }
                    }
                }
            }
            let mut work = Work::steps(1 << 22);
            let language = intersection(ws, &mut work)?;
            let single = matches!(&*form.pieces, [Piece::Class { .. }]);
            let taken = |w: &[u32]| single && used.contains_key(w);
            let word = match language.fill(&fixed, taken, &mut work)? {
                Some(Some(w)) => w,
                Some(None) => {
                    // Is it the choices made before, or do the lengths rule it out?
                    if fixed != firm {
                        if let Some(Some(w)) = language.fill(&firm, |_| false, &mut work)? {
                            // Keep what the languages want and let the check below complain.
                            w
                        } else {
                            self.refuse(r, form, ws, &language, round, &mut work)?;
                            continue;
                        }
                    } else {
                        self.refuse(r, form, ws, &language, round, &mut work)?;
                        continue;
                    }
                }
                None => match language.fill(&fixed, |_| false, &mut work)? {
                    Some(Some(w)) => w,
                    _ => continue,
                },
            };
            let mut at = 0;
            for p in &form.pieces {
                if let Piece::Class { node, length } = p {
                    let w: Rc<[u32]> = word[at..at + length].into();
                    used.insert(w.clone(), *node);
                    values.entry(self.graph.root(*node)).or_insert(w);
                }
                at += p.len();
            }
        }
        if !round.is_empty() {
            return Ok(());
        }
        let mut letter = 97;
        for &r in free {
            if values.contains_key(&r) {
                continue;
            }
            let length = match &*forms.get(&r).map_or(Vec::new(), |f| f.pieces.clone()) {
                [Piece::Class { length, .. }] => *length,
                _ => self.string_length(r).unwrap_or(0),
            };
            if length > LONG {
                return Err(Stop(Unknown::Unsupported("a string this long".into())));
            }
            let w: Rc<[u32]> = match (codes.get(&r), numbers.get(&r)) {
                (Some(&(c, _)), _) if length == 1 => vec![c].into(),
                (_, Some(n)) => {
                    let digits = n.to_string();
                    if digits.len() > length {
                        // A number needs its digits.
                        self.digits(relevant, r, length, round)?;
                        return Ok(());
                    }
                    let zeros = std::iter::repeat_n(48, length - digits.len());
                    zeros.chain(digits.bytes().map(u32::from)).collect()
                }
                _ => {
                    while spent.contains(&letter)
                        || !char::from_u32(letter).is_some_and(char::is_alphabetic)
                    {
                        letter += 1;
                    }
                    let w = vec![letter; length];
                    letter += 1;
                    w.into()
                }
            };
            used.insert(w.clone(), r);
            values.insert(r, w);
        }
        // Different strings of one letter have different codes.
        let mut by_code: HashMap<u32, (u32, Id)> = HashMap::new();
        let mut all: Vec<_> = codes.into_iter().collect();
        all.sort_unstable();
        for (r, (c, t)) in all {
            let Some(&(s, u)) = by_code.get(&c) else {
                by_code.insert(c, (r, t));
                continue;
            };
            if s != r {
                let (x, y) = (self.store.get(t).args[0], self.store.get(u).args[0]);
                let minus = self.whole(-1);
                let codes = self.equal(t, u)?;
                let any = vec![self.not(codes)?, self.equal(t, minus)?, self.equal(x, y)?];
                round.lemma(any);
            }
        }
        Ok(())
    }

    /// That no string of these lengths is in all the languages asked for.
    fn refuse(
        &mut self,
        class: u32,
        form: &Form,
        wishes: &[Wish],
        language: &Language,
        round: &mut Round,
        work: &mut Work<'_>,
    ) -> Result<(), Stop> {
        let mut unless: Vec<Lit> = Vec::new();
        let mut any = Vec::new();
        let mut pairs = form.pairs.clone();
        let anchor = self.anchor(class, form);
        let mut length = None;
        for w in wishes {
            let e = self.store.expr(self.cx, w.term)?;
            any.push(if w.holds { self.not(e)? } else { e });
            let s = self.store.get(w.term).args[0];
            length = Some(self.store.length(s));
            pairs.push((self.node(s).expect("an argument"), anchor));
        }
        unless.extend(self.graph.explain(&pairs));
        let length = length.expect("a language");
        // Bounds that hold for every word say more than one length.
        let shortest = language.witness(work)?;
        let total: usize = form.pieces.iter().map(Piece::len).sum();
        match shortest {
            None => {}
            Some(w) if w.len() > total => {
                let n = self.whole(w.len() as i64);
                any.push(self.less(n, length, false)?);
            }
            Some(_) => match language.max_length() {
                Some(m) if m < total as u128 => {
                    let n = self.whole(i64::try_from(m).unwrap_or(i64::MAX));
                    any.push(self.less(length, n, false)?);
                }
                _ => {
                    for p in &form.pieces {
                        if let Piece::Class { node, length } = p {
                            let len = self.store.length(self.terms[*node as usize]);
                            let n = self.whole(*length as i64);
                            let e = self.equal(len, n)?;
                            any.push(self.not(e)?);
                        }
                    }
                }
            },
        }
        round.lemmas.push(Lemma { any, unless });
        Ok(())
    }

    /// A string of few letters is no large number.
    fn digits(
        &mut self,
        relevant: &Relevant,
        class: u32,
        length: usize,
        round: &mut Round,
    ) -> Result<(), Stop> {
        for &t in &relevant.terms {
            let term = self.store.get(t);
            if term.op != Op::Text(TextOp::ToInt) {
                continue;
            }
            let s = term.args[0];
            if self.node(s).is_some_and(|n| self.graph.root(n) == class) {
                let len = self.store.length(s);
                let (n, zeros) = (self.whole(length as i64), "0".repeat(length));
                let bound = Int::parse(&format!("1{zeros}")).expect("digits");
                let bound = self.store.number(bound.into(), Sort::Int);
                let longer = self.less(n, len, true)?;
                let small = self.less(t, bound, true)?;
                round.lemma(vec![longer, small]);
            }
        }
        Ok(())
    }

    /// Compares every string operator with its value on the values chosen.
    fn judge(
        &mut self,
        relevant: &Relevant,
        values: &IdMap<u32, Rc<[u32]>>,
        round: &mut Round,
    ) -> Result<(), Stop> {
        for &t in &relevant.terms {
            let term = self.store.get(t).clone();
            let Op::Text(op) = term.op else { continue };
            let done = matches!(op, TextOp::Concat | TextOp::Length);
            if done || term.sort == Sort::Language || self.node(t).is_none() {
                continue;
            }
            self.budget.charge(1)?;
            let mut args = Vec::with_capacity(term.args.len());
            for &a in &term.args {
                let v = match self.store.sort(a) {
                    Sort::Text => {
                        let n = self.node(a).expect("an argument");
                        values.get(&self.graph.root(n)).cloned().map(Value::Text)
                    }
                    Sort::Int => Some(Value::Number(self.number_value(a))),
                    _ => Some(Value::Element(0)),
                };
                args.extend(v);
            }
            if args.len() != term.args.len() {
                continue;
            }
            let refs: Vec<_> = args.iter().collect();
            let Some(v) = evaluate(self.store, op, &term.args, &refs) else {
                return Err(Stop(Unknown::Unsupported("string reasoning limit".into())));
            };
            let n = self.node(t).expect("checked");
            let (good, result) = match (&v, term.sort) {
                (Value::Text(w), _) => {
                    let known = values.get(&self.graph.root(n));
                    let w = self
                        .store
                        .add(Op::Letters(w.to_vec().into()), &[], Sort::Text);
                    (known.is_some_and(|k| Value::Text(k.clone()) == v), w)
                }
                (Value::Number(x), _) => {
                    let good = *x == self.number_value(t);
                    (good, self.store.number(x.clone(), Sort::Int))
                }
                (v, _) => {
                    let truth = v.bits().is_some_and(|b| !b.is_zero());
                    let e = self.store.expr(self.cx, t)?;
                    let known = self.holds(e.index()) == Some(true);
                    let e = self.cx.bool(truth)?;
                    (known == truth, self.store.word(e, Sort::Bool))
                }
            };
            if good {
                continue;
            }
            // At these arguments the result is this one.
            let mut any = Vec::with_capacity(args.len() + 1);
            for (&a, v) in term.args.iter().zip(&args) {
                let k = match v {
                    Value::Text(w) => {
                        self.store
                            .add(Op::Letters(w.to_vec().into()), &[], Sort::Text)
                    }
                    Value::Number(x) => self.store.number(x.clone(), Sort::Int),
                    _ => continue,
                };
                let e = self.equal(a, k)?;
                any.push(self.not(e)?);
            }
            any.push(self.equal(t, result)?);
            round.lemma(any);
        }
        // Strings that differ do so at some place, or in length.
        for &(a, value) in &relevant.atoms {
            let (Atom::Same(x, y), e) = self.store.atoms[a as usize].clone() else {
                continue;
            };
            if value || self.store.sort(x) != Sort::Text {
                continue;
            }
            let at = |s: &Self, t| {
                s.node(t)
                    .and_then(|n| values.get(&s.graph.root(n)).cloned())
            };
            let (Some(p), Some(q)) = (at(self, x), at(self, y)) else {
                continue;
            };
            if p != q || !self.extended.insert(a) {
                continue;
            }
            let (lx, ly) = (self.store.length(x), self.store.length(y));
            let same = self.equal(lx, ly)?;
            let key = self.store.word(e, Sort::Bool);
            let parts: Vec<Id> = (0..5).map(|k| self.part(key, k)).collect();
            let (one, lc, ld) = (
                self.whole(1),
                self.store.length(parts[1]),
                self.store.length(parts[2]),
            );
            let left = self.join(&[parts[0], parts[1], parts[3]]);
            let right = self.join(&[parts[0], parts[2], parts[4]]);
            let letters = self.equal(parts[1], parts[2])?;
            let facts = [
                self.equal(x, left)?,
                self.equal(y, right)?,
                self.equal(lc, one)?,
                self.equal(ld, one)?,
                self.not(letters)?,
            ];
            let facts = self.all(&facts)?;
            let other = self.not(same)?;
            round.lemma(vec![e, other, facts]);
        }
        Ok(())
    }
}

/// The words all of these agree on.
fn intersection(wishes: &[Wish], work: &mut Work<'_>) -> Result<Language, Stop> {
    let mut parts = Vec::with_capacity(wishes.len());
    for w in wishes {
        parts.push(if w.holds {
            w.language.clone()
        } else {
            Language::group(Regular::Complement, vec![w.language.clone()], work)?
        });
    }
    if let [one] = &*parts {
        return Ok(one.clone());
    }
    Ok(Language::group(Regular::Inter, parts, work)?)
}
