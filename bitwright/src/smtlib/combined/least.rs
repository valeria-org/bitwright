//! Induction over the constants of a script. If the assertions hold for some values of these,
//! they do for least ones: values such that nothing holds for any others with less in the place
//! of one constant. So this may be assumed of it, and where the assertions deny what is true by
//! induction, it is the hypothesis. A contradiction that is found with it is one without.

use super::big::Rat;
use super::founded::Call;
use super::quantifier::reach;
use super::read::Parts;
use super::rules::{Rule, cycle};
use super::simplify::{Definitions, Item, Rewriter};
use super::terms::{Atom, Id, Leaf, Op, Sort};
use crate::expr::OpCode;
use crate::hash::{IdMap, IdSet};
use crate::{BinOp, Error, Expr, UnOp};
use std::rc::Rc;

/// Constants that induction is tried on.
const TRIED: usize = 4;
/// The most terms and formulas around a constant that are said again of less.
const SIZE: usize = 1 << 12;

/// Where functions go on with something else than their own argument, and the number an integer
/// there is above.
pub(super) type Descents = IdMap<u32, Vec<(usize, Rat)>>;

impl Parts<'_> {
    /// Constants in a formula, apart from those that only stand for a value it asks for.
    pub(super) fn constants(&mut self, e: Expr) -> Result<(Vec<Id>, usize), Error> {
        let mut out = Vec::new();
        let all = reach(self, [Item::Expr(e.index())]);
        for &i in &all {
            match i {
                Item::Term(t) => {
                    if let Op::Variable(_) | Op::Witness(_) = self.t.store.get(t).op {
                        out.push(t);
                    }
                }
                Item::Expr(e) => {
                    let symbol = self.cx.node(e).op == OpCode::Sym;
                    if symbol && !self.t.store.leaves.contains_key(&e) {
                        let e = self.cx.handle(e);
                        let w = self.cx.width(e)?;
                        let one = w == crate::Width::W1;
                        let sort = if one { Sort::Bool } else { Sort::Word(w) };
                        out.push(self.t.store.word(e, sort));
                    }
                }
            }
        }
        Ok((out, all.len()))
    }

    /// Where functions of the assertions that use themselves, at once or by way of others, are
    /// given something else than their own argument, and the number an integer there is above.
    pub(super) fn descents(&mut self, hard: &[Expr]) -> Result<Descents, Error> {
        let mut out = Descents::default();
        let mut others: Vec<Rc<Rule>> = Vec::new();
        let mut places: IdMap<u32, usize> = IdMap::default();
        for &e in hard {
            let Some(&Leaf::Atom(a)) = self.t.store.leaves.get(&e.index()) else {
                continue;
            };
            let Atom::Truth(t) = self.t.store.atoms[a as usize].0 else {
                continue;
            };
            let Op::Forall(q) = self.t.store.get(t).op else {
                continue;
            };
            let functions = &self.t.store.quantifiers[q as usize].functions;
            if functions.iter().all(|f| out.contains_key(f)) {
                continue;
            }
            let c = self.closure(t)?;
            for (k, part) in (0..).zip(&c.parts) {
                for rule in self.rule(t, k, part)? {
                    if !rule.uses.contains(&rule.function) {
                        places.entry(rule.function).or_insert_with(|| {
                            others.push(rule);
                            others.len() - 1
                        });
                        continue;
                    }
                    if out.contains_key(&rule.function) {
                        continue;
                    }
                    let group = [Rc::clone(&rule)];
                    let Some(calls) = self.calls(&group, 0)? else {
                        continue;
                    };
                    let least = self.falls(&rule, &calls).map_or(Rat::ZERO, |f| f.1);
                    let changed = (0..rule.vars.len())
                        .filter(|&p| calls.iter().any(|c| c.args[p] != rule.vars[p]))
                        .map(|p| (p, least.clone()));
                    out.insert(rule.function, changed.collect());
                }
            }
        }
        for rule in &others {
            if out.contains_key(&rule.function) {
                continue;
            }
            let own = places.remove(&rule.function);
            let (group, _) = cycle(rule, &others, &places);
            places.extend(own.map(|at| (rule.function, at)));
            let mut calls = Vec::new();
            for from in 0..group.len() {
                calls.extend(self.calls(&group, from)?.into_iter().flatten());
            }
            for (to, rule) in group.iter().enumerate() {
                let mut changed = Vec::new();
                for p in 0..rule.vars.len() {
                    let new = |c: &&Call| c.to == to && !group[c.from].vars.contains(&c.args[p]);
                    let mut calls = calls.iter().filter(new).peekable();
                    if calls.peek().is_some() {
                        let least = calls
                            .filter_map(|c| self.down_to(&group[c.from], c, p))
                            .min();
                        changed.push((p, least.unwrap_or(Rat::ZERO)));
                    }
                }
                out.insert(rule.function, changed);
            }
        }
        Ok(out)
    }

    /// What the variable is above that an argument is less than by a number.
    fn down_to(&self, from: &Rule, call: &Call, p: usize) -> Option<Rat> {
        let less = |v: &&Id| self.is_less(call.args[p], **v);
        let v = *from.vars.iter().find(less)?;
        call.path.iter().filter_map(|&e| self.above(e, v)).max()
    }

    /// For some constants each, that the assertions with these in them fail for less.
    pub(super) fn least(&mut self, hard: &[Expr], soft: &[Expr]) -> Result<Vec<Vec<Expr>>, Error> {
        let descents = self.descents(hard)?;
        if descents.is_empty() {
            return Ok(Vec::new());
        }
        let mut roots: Vec<(Expr, Vec<Id>, usize)> = Vec::new();
        for e in self.conjuncts(hard)? {
            let (constants, size) = self.constants(e)?;
            if !constants.is_empty() {
                roots.push((e, constants, size));
            }
        }
        let mut taken: IdSet<Id> = IdSet::default();
        for &e in soft {
            taken.extend(self.constants(e)?.0);
        }
        let order = self.inductive(roots.iter().map(|r| r.0), &descents);
        let mut out = Vec::new();
        for (x, least) in order {
            if out.len() == TRIED {
                break;
            }
            // All that is said of it and of what that mentions.
            let mut about: Vec<Id> = vec![x];
            let mut said: Vec<Expr> = Vec::new();
            let mut open = vec![x];
            let mut size = 0;
            while let Some(y) = open.pop() {
                for (e, constants, n) in &roots {
                    if !constants.contains(&y) || said.contains(e) {
                        continue;
                    }
                    said.push(*e);
                    size += n;
                    for &z in constants {
                        if !about.contains(&z) {
                            about.push(z);
                            open.push(z);
                        }
                    }
                }
            }
            if size > SIZE || about.iter().any(|y| taken.contains(y)) {
                continue;
            }
            let more = self.hypotheses(x, &about, &said, &least)?;
            if !more.is_empty() {
                out.push(more);
            }
        }
        Ok(out)
    }

    /// Constants that induction may be about, those first that are most often where a function
    /// goes on with something else.
    pub(super) fn inductive(
        &self,
        of: impl Iterator<Item = Expr>,
        descents: &Descents,
    ) -> Vec<(Id, Rat)> {
        let mut count: IdMap<Id, (usize, Rat)> = IdMap::default();
        for i in reach(self, of.map(|e| Item::Expr(e.index()))) {
            let Item::Term(t) = i else { continue };
            let term = self.t.store.get(t);
            let Op::Apply(f) = term.op else { continue };
            for (p, least) in descents.get(&f).into_iter().flatten() {
                for (x, _) in self.t.store.parts(term.args[*p]).0 {
                    let constant =
                        matches!(self.t.store.get(x).op, Op::Variable(_) | Op::Witness(_));
                    if constant && matches!(self.t.store.sort(x), Sort::Int | Sort::Data(_)) {
                        let known = count.entry(x).or_insert((0, least.clone()));
                        known.0 += 1;
                    }
                }
            }
        }
        let mut order: Vec<(Id, usize, Rat)> =
            count.into_iter().map(|(x, (n, l))| (x, n, l)).collect();
        order.sort_unstable_by_key(|&(x, n, _)| (std::cmp::Reverse(n), x));
        order.into_iter().map(|(x, _, least)| (x, least)).collect()
    }

    /// That these formulas fail for all values of the constants with less for `x`.
    pub(super) fn hypotheses(
        &mut self,
        x: Id,
        constants: &[Id],
        said: &[Expr],
        least: &Rat,
    ) -> Result<Vec<Expr>, Error> {
        let mut out = Vec::new();
        match self.t.store.sort(x) {
            Sort::Int => {
                let new = self.t.store.bound(Sort::Int);
                let least = self.t.store.number(least.clone(), Sort::Int);
                let above = self.t.store.compare(self.cx, least, new, false)?;
                let below = self.t.store.compare(self.cx, new, x, true)?;
                let when = self.cx.bin(BinOp::And, above, below)?;
                out.push(self.fails(x, new, Some(new), constants, said, when)?);
            }
            sort @ Sort::Data(_) => {
                for (part, is) in self.fields_of(x)? {
                    if self.t.store.sort(part) == sort {
                        out.push(self.fails(x, part, None, constants, said, is)?);
                        continue;
                    }
                    // One of another sort can have some of this one again.
                    for (inner, also) in self.fields_of(part)? {
                        if self.t.store.sort(inner) == sort {
                            let both = self.cx.bin(BinOp::And, is, also)?;
                            out.push(self.fails(x, inner, None, constants, said, both)?);
                        }
                    }
                }
            }
            _ => {}
        }
        Ok(out)
    }

    /// The fields of a value of a datatype that are such values, and when it has them.
    fn fields_of(&mut self, x: Id) -> Result<Vec<(Id, Expr)>, Error> {
        let Sort::Data(d) = self.t.store.sort(x) else {
            return Ok(Vec::new());
        };
        let mut out = Vec::new();
        for c in self.t.sorts.data[d as usize].constructors.clone() {
            let sorts: Vec<Sort> = (self.t.sorts.constructors[c as usize].fields.iter())
                .map(|f| f.1)
                .collect();
            for (i, sort) in (0..).zip(sorts) {
                if matches!(sort, Sort::Data(_)) {
                    out.push((self.field(c, i, x), self.test(c, x)?));
                }
            }
        }
        Ok(out)
    }

    /// That these formulas fail with something else for `x` where it is that.
    fn fails(
        &mut self,
        x: Id,
        new: Id,
        bound: Option<Id>,
        constants: &[Id],
        said: &[Expr],
        when: Expr,
    ) -> Result<Expr, Error> {
        let mut vars: Vec<Id> = bound.into_iter().collect();
        let mut pairs = vec![(x, new)];
        for &c in constants {
            if c != x {
                let v = self.t.store.bound(self.t.store.sort(c));
                pairs.push((c, v));
                vars.push(v);
            }
        }
        let mut body = self.cx.un(UnOp::Not, when)?;
        let none = Definitions::default();
        for &e in said {
            let e = Rewriter::substitution(self.again(), &none, None, &pairs)?.expr(e)?;
            let not = self.cx.un(UnOp::Not, e)?;
            body = self.cx.bin(BinOp::Or, body, not)?;
        }
        self.forall(&vars, body, Vec::new())
    }
}
