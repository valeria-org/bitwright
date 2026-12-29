//! Quantified formulas in a whole model. With constants and functions read off the model, that
//! a clause fails for some values is a question without them, which another search answers. If
//! it does, terms take the place of the values: an instance about terms that border on where
//! the clause fails rules out more than this one model.

use super::Budget;
use super::Stop;
use super::big::{Int, Rat};
use super::engine::{Engine, Outcome, Relevant, symbol_of};
use super::graph::Symbol;
use super::model::{Evaluator, Model, Value};
use super::quantifier::{Part, reach};
use super::rules::Rule;
use super::simplify::{Definitions, Item, Reading, Rewriter};
use super::terms::{Atom, Id, Leaf, Op, Sort, Store};
use crate::expr::OpCode;
use crate::prove::Unknown;
use crate::{BinOp, BitVec, Error, Expr, UnOp, Width};
use std::collections::HashMap;

/// Work for one question about a clause, at first.
pub(super) const WORK: u64 = 1 << 22;
/// Quantifiers inside one another that are read in a model.
const DEPTH: u32 = 40;
/// Clauses refuted in one round.
const REFUTED: usize = 16;
/// Terms tried for one variable.
const TRIED: usize = 24;

/// Terms by the value they have in a model.
pub(super) type ByValue = HashMap<(Sort, Value), Id>;

/// A bound and the term it comes from.
type End = (Rat, Id);

impl Engine<'_, '_> {
    /// Whether the quantified formulas the assignment relies on have the truth in the model
    /// it gives them. If one has not, the round gets an instance that says so.
    pub(super) fn confirm_all(
        &mut self,
        relevant: &Relevant,
        model: &mut Model,
        round: &mut super::engine::Round,
    ) -> Result<bool, Stop> {
        let all = self.quantified(relevant);
        for &(t, holds, _) in &all {
            if holds {
                continue;
            }
            // The witnesses have to be right about it.
            let c = self.closure(t)?;
            let names = self.instances.witnesses[&t].clone();
            let body = self.terms_and_context().body_at(&c, &names)?;
            let mut eval = Evaluator::new(self.cx, self.store, self.sorts, model);
            if !eval.expr(body).is_ok_and(|v| v.is_zero()) {
                return Err(unsure());
            }
        }
        let held: Vec<Id> = (all.iter())
            .filter_map(|&(t, holds, _)| holds.then_some(t))
            .collect();
        let induced = self.induced(&held, model)?;
        self.note_interest(&held)?;
        if self.interest.take_turn() {
            // These say more than values, which are for when no clause fails for the terms.
            let values = self.interesting(relevant, model)?;
            for &(t, holds, l) in &all {
                if !holds {
                    continue;
                }
                let c = self.closure(t)?;
                for (k, part) in (0..).zip(&c.parts) {
                    let at = (t, k);
                    if model.rules().any(|r| r.by == at) || induced.contains(&at) {
                        continue;
                    }
                    for terms in self.failing(at, part, &values, model)? {
                        let age = terms.iter().map(|&t| self.age(t)).max().unwrap_or(0);
                        self.add_instance(t, k, &terms, age, l, round)?;
                    }
                    self.budget.charge(model.steps())?;
                    if round.lemmas.len() >= REFUTED {
                        return Ok(false);
                    }
                }
            }
            if !round.is_empty() {
                return Ok(false);
            }
        }
        let mut open = None;
        let mut by_value = None;
        for (t, holds, l) in all {
            if !holds {
                continue;
            }
            let c = self.closure(t)?;
            for (k, part) in c.parts.iter().enumerate() {
                self.budget.charge(model.steps())?;
                let at = (t, k as u32);
                if model.rules().any(|r| r.by == at) || induced.contains(&at) {
                    continue;
                }
                let few = self.each(part, model, REFUTED)?;
                let all = match few {
                    Some(all) => all,
                    None => match self.counterexample(part, model) {
                        Ok(found) => found.into_iter().collect(),
                        Err(stop) => {
                            if self.budget.left() == 0 {
                                return Err(stop);
                            }
                            open = Some(stop);
                            continue;
                        }
                    },
                };
                for values in all {
                    let known = match &by_value {
                        Some(known) => known,
                        None => by_value.insert(self.by_value(relevant, model)?),
                    };
                    let terms = self.generalized(part, model, &values, known)?;
                    let mut new = match terms {
                        Some(terms) => {
                            let age = terms.iter().map(|&t| self.age(t)).max().unwrap_or(0);
                            self.add_instance(t, k as u32, &terms, age, l, round)?
                        }
                        None => false,
                    };
                    // The values themselves say less, but simpler things.
                    let plain: Option<Vec<Id>> = (part.vars.iter().zip(&values))
                        .map(|(&x, v)| match v {
                            Value::Number(_) | Value::Word(..) => {
                                let sort = self.store.sort(x);
                                self.value_term(v, sort, &ByValue::new()).ok().flatten()
                            }
                            _ => None,
                        })
                        .collect();
                    if let Some(plain) = plain {
                        new |= self.add_instance(t, k as u32, &plain, 0, l, round)?;
                    }
                    if !new {
                        open = Some(unsure());
                    }
                }
                if round.lemmas.len() >= REFUTED {
                    return Ok(false);
                }
            }
        }
        match open {
            _ if !round.is_empty() => Ok(false),
            Some(stop) => Err(stop),
            None => Ok(true),
        }
    }

    fn by_value(&mut self, relevant: &Relevant, model: &Model) -> Result<ByValue, Stop> {
        let mut out = ByValue::new();
        let mut eval = Evaluator::new(self.cx, self.store, self.sorts, model);
        for &t in &relevant.terms {
            let sort = self.store.sort(t);
            if sort != Sort::Bool
                && let Ok(v) = eval.term(t)
            {
                out.entry((sort, v)).or_insert(t);
            }
        }
        self.budget.charge(relevant.terms.len())?;
        Ok(out)
    }

    /// Values for which a clause fails in the model, if there are any.
    fn counterexample(&mut self, part: &Part, model: &Model) -> Result<Option<Vec<Value>>, Stop> {
        let names: Vec<Id> = (part.vars.iter())
            .map(|&v| {
                let sort = self.store.sort(v);
                self.store.witness(sort)
            })
            .collect();
        let any = self.terms_and_context().instance(part, &names)?;
        let none = Definitions::default();
        let mut hard = Vec::with_capacity(any.len() + names.len());
        {
            let reading = Reading {
                model,
                keep: &names,
                depth: DEPTH,
            };
            let mut r = Rewriter::reading(self.terms_and_context(), &none, reading);
            for e in any {
                let e = r.expr(e)?;
                hard.push(r.p.cx.un(UnOp::Not, e)?);
            }
            for &t in &names {
                hard.extend(r.p.among(t, model)?);
            }
        }
        // Functions with a rule are left in where their arguments are open.
        let mut left: Vec<u32> = Vec::new();
        {
            let p = self.terms_and_context();
            for i in reach(&p, hard.iter().map(|e| Item::Expr(e.index()))) {
                if let Item::Term(t) = i
                    && let Op::Apply(f) = p.t.store.get(t).op
                    && model.rule(f).is_some()
                    && !left.contains(&f)
                {
                    left.push(f);
                }
            }
        }
        if !left.is_empty() {
            let about = |r: &Rule| r.returns || left.contains(&r.function);
            let known = self.known_of_rules(model, about)?;
            let mut r = {
                let reading = Reading {
                    model,
                    keep: &[],
                    depth: DEPTH,
                };
                Rewriter::reading(self.terms_and_context(), &none, reading)
            };
            for e in known {
                hard.push(r.expr(e)?);
            }
        }
        let solved = (self.terms_and_context()).solve_definitions(
            &mut Vec::new(),
            &mut hard,
            &mut [],
            false,
        )?;
        let work = self.budget.left().min(self.instances.work);
        let budget = Budget::new(work, self.budget.deadline);
        let mut inner = Engine::new(self.cx, self.store, self.sorts, &[], budget, self.limits);
        inner.elements.clone_from(model.universe());
        inner.inner = true;
        // (What it is told holds in no model but the one it looks for.)
        #[cfg(test)]
        let audit = super::audit::pause();
        let outcome = inner.solve(&hard, &[]);
        #[cfg(test)]
        super::audit::resume(audit);
        let used = inner.budget.used;
        self.budget.charge(used as usize)?;
        self.instances.stopped |= matches!(outcome, Err(Stop(Unknown::Budget { .. })));
        let mut found = match outcome? {
            Outcome::Unsat(_) => return Ok(None),
            Outcome::Sat(m) => *m,
        };
        solved.complete(self.cx, self.store, self.sorts, &mut found)?;
        let mut eval = Evaluator::new(self.cx, self.store, self.sorts, &found);
        let values: Result<Vec<_>, Error> = names.iter().map(|&t| eval.term(t)).collect();
        let values = values?;
        if !left.is_empty() {
            // (The other search may have the functions differ where no rule applies.)
            let mut wrong = false;
            {
                let mut eval = Evaluator::new(self.cx, self.store, self.sorts, model);
                eval.assume(&part.vars, &values);
                for &e in &part.any {
                    wrong |= !eval.expr(e).is_ok_and(|v| v.is_zero());
                }
            }
            if wrong {
                return Err(unsure());
            }
        }
        Ok(Some(values))
    }

    /// Whether all disjuncts are false in the model. `None` if that cannot be said.
    fn fails(&self, any: &[Expr], model: &Model) -> Option<bool> {
        let mut eval = Evaluator::new(self.cx, self.store, self.sorts, model);
        let mut sure = true;
        for &e in any {
            match eval.expr(e) {
                Ok(v) if v.is_zero() => {}
                Ok(_) => return Some(false),
                Err(_) => sure = false,
            }
        }
        sure.then_some(true)
    }

    /// Terms for the variables of a clause that fails for these values.
    fn generalized(
        &mut self,
        part: &Part,
        model: &mut Model,
        values: &[Value],
        known: &ByValue,
    ) -> Result<Option<Vec<Id>>, Stop> {
        for (&x, v) in part.vars.iter().zip(values) {
            model.set(x, v.clone());
        }
        let mut any = part.any.clone();
        let mut chosen: Vec<(Id, Id)> = Vec::with_capacity(values.len());
        for (&x, v) in part.vars.iter().zip(values) {
            let sort = self.store.sort(x);
            let mut found = None;
            let candidates = self.candidates(x, v, &any, model, known)?;
            for t in candidates.into_iter().take(TRIED) {
                self.budget.charge(part.nodes.len())?;
                let value = Evaluator::new(self.cx, self.store, self.sorts, model).term(t);
                let Ok(value) = value else { continue };
                if value == *v {
                    found = Some(t);
                    break;
                }
                model.set(x, value);
                if self.fails(&any, model) == Some(true) {
                    found = Some(t);
                    break;
                }
                model.set(x, v.clone());
            }
            let t = match found {
                Some(t) => t,
                None => match self.value_term(v, sort, known)? {
                    Some(t) => t,
                    None => return Ok(None),
                },
            };
            // The terms for the variables after this one must not mention it.
            let none = Definitions::default();
            let mut r = Rewriter::substitution(self.terms_and_context(), &none, None, &[(x, t)])?;
            for e in &mut any {
                *e = r.expr(*e)?;
            }
            chosen.push((x, t));
        }
        // Each term may have variables that got theirs later.
        let mut out: Vec<(Id, Id)> = Vec::with_capacity(chosen.len());
        let none = Definitions::default();
        for &(x, t) in chosen.iter().rev() {
            let t = Rewriter::substitution(self.terms_and_context(), &none, None, &out)?.term(t)?;
            out.push((x, t));
        }
        out.reverse();
        Ok(Some(out.into_iter().map(|(_, t)| t).collect()))
    }

    /// A term with this value: one there is, or the value written out.
    fn value_term(&mut self, v: &Value, sort: Sort, known: &ByValue) -> Result<Option<Id>, Stop> {
        if let Some(&t) = known.get(&(sort, v.clone())) {
            return Ok(Some(t));
        }
        let element = &mut |_: &mut Store, sort, k| {
            let t = known.get(&(sort, Value::Element(k))).copied();
            t.ok_or_else(|| Error::Unsupported("an element without a name".into()))
        };
        match self.terms_and_context().written(v, sort, element) {
            Ok(t) => Ok(Some(t)),
            // Nothing is said of any element, so any will do.
            Err(Error::Unsupported(_)) if matches!(sort, Sort::Free(_)) => {
                self.default(sort).map(Some)
            }
            Err(Error::Unsupported(_)) => Ok(None),
            Err(e) => Err(e.into()),
        }
    }

    /// Terms that may do for a variable instead of its value, best first.
    fn candidates(
        &mut self,
        x: Id,
        v: &Value,
        any: &[Expr],
        model: &Model,
        known: &ByValue,
    ) -> Result<Vec<Id>, Stop> {
        let sort = self.store.sort(x);
        let same = known.get(&(sort, v.clone())).copied();
        let items = {
            let p = self.terms_and_context();
            reach(&p, any.iter().map(|e| Item::Expr(e.index())))
        };
        // Below a function a term stands for itself, and not only for its value.
        let applied = items.iter().any(|&i| match i {
            Item::Term(t) => {
                let made = matches!(
                    symbol_of(self.store, t),
                    Some(s) if !matches!(s, Symbol::Construct(_) | Symbol::Times | Symbol::Over)
                );
                made && self.store.get(t).args.contains(&x)
            }
            Item::Expr(_) => false,
        });
        let mut out = Vec::new();
        if applied {
            out.extend(same);
        }
        self.solved(x, &items, &mut out)?;
        match (sort, v) {
            (Sort::Int | Sort::Real, Value::Number(v)) => {
                self.near_numbers(x, v, sort, &items, model, &mut out)?;
            }
            (Sort::Word(w), Value::Word(..)) => {
                let v = v.bits().expect("a word");
                self.near_words(x, &v, w, &items, model, &mut out)?;
            }
            _ => {}
        }
        out.extend(same);
        // (A comparison can have the variable in several places.)
        let p = self.terms_and_context();
        out.retain(|&t| !reach(&p, [Item::Term(t)]).contains(&Item::Term(x)));
        Ok(out)
    }

    /// What equations between arrays or datatypes make of a variable inside one side.
    fn solved(&mut self, x: Id, items: &[Item], out: &mut Vec<Id>) -> Result<(), Stop> {
        for &i in items {
            let Item::Expr(e) = i else { continue };
            let Some(&Leaf::Atom(a)) = self.store.leaves.get(&e) else {
                continue;
            };
            let Atom::Same(a, b) = self.store.atoms[a as usize].0 else {
                continue;
            };
            for (mut a, mut b) in [(a, b), (b, a)] {
                let has = |s: &mut Self, t: Id| {
                    let p = s.terms_and_context();
                    reach(&p, [Item::Term(t)]).contains(&Item::Term(x))
                };
                if has(self, b) {
                    continue;
                }
                while a != x {
                    let term = self.store.get(a).clone();
                    let inside: Vec<usize> = (0..term.args.len())
                        .filter(|&k| has(self, term.args[k]))
                        .collect();
                    let &[k] = &*inside else { break };
                    b = match (term.op, k) {
                        // Wherever nothing is stored the two agree.
                        (Op::Store, 0) => b,
                        (Op::Store, 2) => self.terms_and_context().select(b, term.args[1])?,
                        (Op::Construct(c), k) => self.terms_and_context().field(c, k as u32, b),
                        _ => break,
                    };
                    a = term.args[k];
                }
                if a == x && !out.contains(&b) {
                    out.push(b);
                }
            }
        }
        Ok(())
    }

    /// The value of `x` where a row is `bound`, or near that: whole quotients and floors are
    /// taken for fractions, and what is no integer is rounded. A quotient by something that is
    /// no number, and what `x` is multiplied by, stay what they are in the model, and so do
    /// conditions.
    fn edge(&mut self, row: u32, bound: &Rat, x: Id, model: &Model) -> Result<Option<Id>, Stop> {
        let sort = self.store.sort(x);
        let mut todo: Vec<(Id, Rat)> = self.store.rows[row as usize].terms.to_vec();
        let mut rest: Vec<(Id, Rat)> = Vec::with_capacity(todo.len());
        let (mut factor, mut constant) = (Rat::ZERO, bound.clone());
        while let Some((t, k)) = todo.pop() {
            self.budget.charge(1)?;
            if t == x {
                factor = factor.add(&k);
                continue;
            }
            let p = self.terms_and_context();
            if !reach(&p, [Item::Term(t)]).contains(&Item::Term(x)) {
                rest.push((t, k));
                continue;
            }
            let term = self.store.get(t);
            let (inner, k) = match term.op {
                Op::Quotient => match self.store.as_number(term.args[1]) {
                    Some(by) if !by.is_zero() => (term.args[0], k.div(by)),
                    _ => {
                        let Some(v) = self.number_in(t, model) else {
                            return Ok(None);
                        };
                        constant = constant.sub(&v.mul(&k));
                        continue;
                    }
                },
                Op::Floor => (term.args[0], k),
                Op::If(c) => {
                    let v = Evaluator::new(self.cx, self.store, self.sorts, model).expr(c);
                    let Ok(v) = v else { return Ok(None) };
                    (term.args[usize::from(v.is_zero())], k)
                }
                Op::Product => {
                    // Of the factors with `x` in them, a quotient is what stays.
                    let (args, sort) = (term.args.clone(), term.sort);
                    let quotient = |a: &Id| matches!(self.store.get(*a).op, Op::Quotient);
                    let Some(at) = args.iter().position(quotient) else {
                        return Ok(None);
                    };
                    let Some(v) = self.number_in(args[at], model) else {
                        return Ok(None);
                    };
                    let others = (args.iter().enumerate()).filter(|(i, _)| *i != at);
                    let mut rest = self.store.number(Rat::ONE, sort);
                    for (_, &a) in others {
                        rest = self.store.product(rest, a, sort);
                    }
                    (rest, k.mul(&v))
                }
                _ => return Ok(None),
            };
            let (parts, c) = self.store.parts(inner);
            constant = constant.sub(&c.mul(&k));
            todo.extend(parts.into_iter().map(|(t, f)| (t, f.mul(&k))));
        }
        if factor.is_zero() {
            return Ok(None);
        }
        // x = (constant - rest) / factor
        let by = factor.recip();
        let constant = constant.mul(&by);
        for (_, k) in &mut rest {
            *k = k.mul(&by).neg();
        }
        if sort == Sort::Real {
            return Ok(Some(self.store.sum(&rest, constant, sort)));
        }
        let mut size = constant.den().clone();
        for (t, k) in &rest {
            if self.store.sort(*t) != Sort::Int {
                return Ok(None);
            }
            size = size.mul(k.den()).euclid(&size.gcd(k.den())).0;
        }
        let whole = Rat::from(size.clone());
        for (_, k) in &mut rest {
            *k = k.mul(&whole);
        }
        let sum = self.store.sum(&rest, constant.mul(&whole), sort);
        Ok(Some(if size.is_one() {
            sum
        } else {
            self.terms_and_context().euclid(sum, &size).0
        }))
    }

    fn number_in(&self, t: Id, model: &Model) -> Option<Rat> {
        let v = Evaluator::new(self.cx, self.store, self.sorts, model).term(t);
        v.ok()?.number().cloned()
    }

    /// Where the comparisons of a clause change their truth, next to the value.
    fn near_numbers(
        &mut self,
        x: Id,
        v: &Rat,
        sort: Sort,
        items: &[Item],
        model: &Model,
        out: &mut Vec<Id>,
    ) -> Result<(), Stop> {
        let mut edges: Vec<Id> = Vec::new();
        let mut period = Int::ONE;
        for &i in items {
            match i {
                Item::Expr(e) => {
                    let Some(&Leaf::Atom(a)) = self.store.leaves.get(&e) else {
                        continue;
                    };
                    let Atom::Below { row, ref bound, .. } = self.store.atoms[a as usize].0 else {
                        continue;
                    };
                    let Some(edge) = self.edge(row, &bound.clone(), x, model)? else {
                        continue;
                    };
                    if !edges.contains(&edge) {
                        edges.push(edge);
                    }
                }
                // Something repeats after a step of this size.
                Item::Term(t) => {
                    let term = self.store.get(t);
                    if term.op == Op::Quotient
                        && let Some(k) = self.store.as_number(term.args[1])
                        && k.is_int()
                        && !k.is_zero()
                    {
                        let k = k.num().abs();
                        let g = period.gcd(&k);
                        let next = period.mul(&k).euclid(&g).0;
                        if next.bits() < 64 {
                            period = next;
                        }
                    }
                }
            }
        }
        let (mut low, mut high): (Option<End>, Option<End>) = (None, None);
        {
            let mut eval = Evaluator::new(self.cx, self.store, self.sorts, model);
            for t in edges {
                let Ok(at) = eval.term(t) else { continue };
                let Some(at) = at.number().cloned() else {
                    continue;
                };
                if at <= *v && low.as_ref().is_none_or(|l| l.0 < at) {
                    low = Some((at.clone(), t));
                }
                if at >= *v && high.as_ref().is_none_or(|h| h.0 > at) {
                    high = Some((at, t));
                }
            }
        }
        let shifted = |s: &mut Self, t: Id, d: Rat| s.store.sum(&[(t, Rat::ONE)], d, sort);
        let ends = [&low, &high];
        out.extend(ends.iter().filter_map(|e| e.as_ref().map(|e| e.1)));
        if let (Some((a, l)), Some((b, h))) = (&low, &high)
            && sort == Sort::Real
            && a != b
        {
            let half = Rat::from(2).recip();
            let middle = [(*l, half.clone()), (*h, half)];
            out.push(self.store.sum(&middle, Rat::ZERO, sort));
        }
        if let Some((_, l)) = &low {
            out.push(shifted(self, *l, Rat::ONE));
        }
        if let Some((_, h)) = &high {
            out.push(shifted(self, *h, Rat::MINUS_ONE));
        }
        if low.is_none() && high.is_none() {
            out.push(self.store.number(Rat::ZERO, sort));
        }
        // The same place in the next period, or as far away as the value.
        for (at, t) in [low, high].into_iter().flatten() {
            let d = v.sub(&at);
            if d.is_int() && !period.is_one() {
                let r = d.num().euclid(&period).1;
                out.push(shifted(self, t, r.clone().into()));
                out.push(shifted(self, t, r.sub(&period).into()));
            }
            if sort == Sort::Real || d.is_int() {
                out.push(shifted(self, t, d));
            }
        }
        Ok(())
    }

    /// The operand of `a` with the variable in it, and what makes `a` equal to `b` as its value.
    /// Bits of it that make no difference stay as they are in the model.
    fn undo(
        &mut self,
        a: Expr,
        b: Expr,
        x: Id,
        model: &Model,
    ) -> Result<Option<(Expr, Expr)>, Stop> {
        let n = self.cx.node(a.index());
        if self.store.leaves.contains_key(&a.index()) {
            return Ok(None);
        }
        let has = |s: &mut Self, e: Expr| -> bool {
            let p = s.terms_and_context();
            reach(&p, [Item::Expr(e.index())]).contains(&Item::Term(x))
        };
        let value = |s: &Self, e: Expr| {
            let v = Evaluator::new(s.cx, s.store, s.sorts, model).expr(e);
            v.map_err(Stop::from)
        };
        let p = self.cx.handle(n.a);
        let size = |s: &Self, e: Expr| s.cx.wid(e.index());
        match n.op {
            OpCode::Not => return Ok(Some((p, self.cx.un(UnOp::Not, b)?))),
            OpCode::Neg => return Ok(Some((p, self.cx.un(UnOp::Neg, b)?))),
            OpCode::Zext | OpCode::Sext => {
                let w = self.cx.width(p)?;
                return Ok(Some((p, self.cx.extract(b, 0, w)?)));
            }
            OpCode::Extract => {
                let (low, w, all) = (n.b as u16, size(self, a), size(self, p));
                let v = value(self, p)?;
                let mut out = b;
                if low > 0 {
                    let rest = v.extract(0, Width::new(low).map_err(Error::from)?);
                    let rest = self.cx.constant(&rest.map_err(Error::from)?)?;
                    out = self.cx.concat(out, rest)?;
                }
                if low + w < all {
                    let rest = Width::new(all - low - w).map_err(Error::from)?;
                    let rest = v.extract(low + w, rest).map_err(Error::from)?;
                    let rest = self.cx.constant(&rest)?;
                    out = self.cx.concat(rest, out)?;
                }
                return Ok(Some((p, out)));
            }
            _ => {}
        }
        if n.children().count() != 2 {
            return Ok(None);
        }
        let q = self.cx.handle(n.b);
        let (left, right) = (has(self, p), has(self, q));
        if left == right {
            return Ok(None);
        }
        let (inner, other) = if left { (p, q) } else { (q, p) };
        let new = match n.op {
            OpCode::Concat => {
                let low = size(self, q);
                let w = self.cx.width(inner)?;
                self.cx.extract(b, if left { low } else { 0 }, w)?
            }
            OpCode::Add => self.cx.bin(BinOp::Sub, b, other)?,
            OpCode::Xor => self.cx.bin(BinOp::Xor, b, other)?,
            OpCode::Sub if left => self.cx.bin(BinOp::Add, b, other)?,
            OpCode::Sub => self.cx.bin(BinOp::Sub, other, b)?,
            OpCode::Mul => {
                let Some(k) = self.cx.as_const(other)?.filter(|k| !k.is_zero()) else {
                    return Ok(None);
                };
                let shift = (0..k.width().bits()).find(|&i| k.bit(i) == Some(true));
                let shift = u64::from(shift.expect("not zero"));
                let shift = BitVec::wrapping_from_u64(k.width(), shift);
                let odd = BitVec::bin_unchecked(BinOp::LShr, &k, &shift);
                // Each step doubles the bits the inverse is right in.
                let two = BitVec::wrapping_from_u64(k.width(), 2);
                let mut inverse = odd;
                for _ in 0..10 {
                    let error = BitVec::bin_unchecked(BinOp::Mul, &odd, &inverse);
                    let error = BitVec::bin_unchecked(BinOp::Sub, &two, &error);
                    inverse = BitVec::bin_unchecked(BinOp::Mul, &inverse, &error);
                }
                let (shift, inverse) = (self.cx.constant(&shift)?, self.cx.constant(&inverse)?);
                let b = self.cx.bin(BinOp::LShr, b, shift)?;
                self.cx.bin(BinOp::Mul, b, inverse)?
            }
            OpCode::Shl if left => self.cx.bin(BinOp::LShr, b, other)?,
            OpCode::LShr | OpCode::AShr if left => {
                // The bits shifted out.
                let ones = self.cx.constant(&BitVec::ones(self.cx.width(b)?))?;
                let mask = self.cx.bin(BinOp::Shl, ones, other)?;
                let mask = self.cx.un(UnOp::Not, mask)?;
                let v = value(self, inner)?;
                let v = self.cx.constant(&v)?;
                let low = self.cx.bin(BinOp::And, v, mask)?;
                let b = self.cx.bin(BinOp::Shl, b, other)?;
                self.cx.bin(BinOp::Or, b, low)?
            }
            OpCode::And | OpCode::Or => {
                // Where the other operand decides the result, any bit will do.
                let mut free = other;
                if n.op == OpCode::And {
                    free = self.cx.un(UnOp::Not, free)?;
                }
                let v = value(self, inner)?;
                let v = self.cx.constant(&v)?;
                let kept = self.cx.bin(BinOp::And, v, free)?;
                let set = self.cx.un(UnOp::Not, free)?;
                let b = self.cx.bin(BinOp::And, b, set)?;
                self.cx.bin(BinOp::Or, b, kept)?
            }
            _ => return Ok(None),
        };
        Ok(Some((inner, new)))
    }

    /// Words that comparisons of a clause make a variable equal to, or next to.
    fn near_words(
        &mut self,
        x: Id,
        v: &BitVec,
        w: crate::Width,
        items: &[Item],
        model: &Model,
        out: &mut Vec<Id>,
    ) -> Result<(), Stop> {
        let symbol = self.store.expr(self.cx, x)?;
        let below = |s: &mut Self, e: Expr| -> bool {
            let p = s.terms_and_context();
            reach(&p, [Item::Expr(e.index())]).contains(&Item::Term(x))
        };
        let mut edges: Vec<Expr> = Vec::new();
        for &i in items {
            let Item::Expr(e) = i else { continue };
            let n = self.cx.node(e);
            if self.store.leaves.contains_key(&e)
                || !matches!(
                    n.op,
                    OpCode::Eq | OpCode::Ne | OpCode::Ult | OpCode::Ule | OpCode::Slt | OpCode::Sle
                )
                || self.cx.wid(n.a) == 1
            {
                continue;
            }
            for (a, b) in [(n.a, n.b), (n.b, n.a)] {
                let (mut a, mut b) = (self.cx.handle(a), self.cx.handle(b));
                if below(self, b) {
                    continue;
                }
                while a != symbol {
                    match self.undo(a, b, x, model)? {
                        Some(inner) => (a, b) = inner,
                        None => break,
                    }
                }
                if a == symbol && !edges.contains(&b) {
                    edges.push(b);
                }
            }
        }
        let one = self.cx.constant(&BitVec::one(w))?;
        let mut near = Vec::new();
        for &e in &edges {
            let at = Evaluator::new(self.cx, self.store, self.sorts, model).expr(e);
            let Ok(at) = at else { continue };
            if at == *v {
                near.push((0, e));
                continue;
            }
            near.push((1, e));
            for op in [BinOp::Add, BinOp::Sub] {
                near.push((2, self.cx.bin(op, e, one)?));
            }
            let d = BitVec::bin_unchecked(BinOp::Sub, v, &at);
            let d = self.cx.constant(&d)?;
            near.push((3, self.cx.bin(BinOp::Add, e, d)?));
        }
        near.sort_by_key(|n| n.0);
        for (_, e) in near {
            out.push(self.store.word(e, Sort::Word(w)));
        }
        Ok(())
    }
}

pub(super) fn unsure() -> Stop {
    Stop(Unknown::Unsupported(
        "instances of quantified formulas that may not be enough".into(),
    ))
}
