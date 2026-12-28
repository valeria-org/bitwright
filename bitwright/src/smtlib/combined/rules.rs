//! Functions given by recursion. Where a formula says what `f(x)` is by values of `f` at less
//! than `x`, that is a definition as good as any for all `x` it speaks of, and no table of
//! values is one. A model takes the formula for what the function is ([`Rule`]). Then it needs
//! no proof, only the other formulas about the function do. What these say of all numbers
//! follows by induction if at all.

use super::big::{Int, Rat};
use super::engine::{Engine, Outcome, Relevant, Round};
use super::model::{Evaluator, Model, Value};
use super::quantifier::{Part, reach};
use super::read::Parts;
use super::simplify::{Definitions, Item, Rewriter, code};
use super::terms::{Atom, Id, Leaf, Op, Quantifier, Sort};
use super::{Budget, Stop};
use crate::hash::{IdMap, IdSet};
use crate::prove::sat::Lit;
use crate::{BinOp, BitVec, Error, Expr, UnOp};
use std::collections::BTreeMap;
use std::rc::Rc;

/// Values of a function that a search is told of at once.
const TOLD: usize = 64;
/// How far above its end a recursion starts in a search, as long as nothing says otherwise.
const NEAR: [i64; 6] = [1, 2, 3, 4, 6, 8];
/// Values of the variables of a clause that are gone through one by one.
const EACH: usize = 1 << 12;
/// Work for a step of an induction. All that need little come before those that need more.
const WORK: [u64; 4] = [1 << 14, 1 << 17, 1 << 20, 1 << 22];
/// Variables tried for an induction.
const TRIED: usize = 3;

/// What a function is where some conditions hold.
pub(super) struct Rule {
    pub(super) function: u32,
    /// In the order of its arguments.
    pub(super) vars: Box<[Id]>,
    /// All of these hold where the rule does.
    pub(super) when: Box<[Expr]>,
    pub(super) value: Id,
    /// The formula and clause that say so.
    pub(super) by: (Id, u32),
    /// Which argument is less for each value it rests on, and what it is above.
    pub(super) falls: Option<(usize, Rat)>,
}

impl Parts<'_> {
    /// Reads a clause as a rule for a function of just its variables.
    fn rule(&mut self, t: Id, k: u32, part: &Part) -> Result<Option<Rule>, Error> {
        for (i, &e) in part.any.iter().enumerate() {
            for (function, body) in self.heads(e, &part.vars)? {
                let mut when = Vec::with_capacity(part.any.len() - 1);
                for (j, &other) in part.any.iter().enumerate() {
                    if j != i {
                        when.push(self.cx.un(UnOp::Not, other)?);
                    }
                }
                let items =
                    (when.iter().map(|e| Item::Expr(e.index()))).chain([Item::Term(body.value)]);
                let mut again: Vec<Box<[Id]>> = Vec::new();
                let mut fine = true;
                for i in reach(self, items) {
                    let Item::Term(t) = i else { continue };
                    let term = self.t.store.get(t);
                    match term.op {
                        Op::Forall(_) => fine = false,
                        Op::Apply(f) if f == function => again.push(term.args.clone()),
                        _ => {}
                    }
                }
                let ruled = |e: &Expr| {
                    !reach(self, [Item::Expr(e.index())]).iter().any(|i| {
                        matches!(i, Item::Term(t) if self.t.store.get(*t).op == Op::Apply(function))
                    })
                };
                if !fine || !when.iter().all(ruled) {
                    continue;
                }
                let falls = if again.is_empty() {
                    None
                } else {
                    let found = (0..body.vars.len()).find_map(|p| {
                        let v = body.vars[p];
                        let less = again.iter().all(|args| self.is_less(args[p], v));
                        let above = when.iter().filter_map(|&e| self.above(e, v)).max();
                        above.filter(|_| less).map(|least| (p, least))
                    });
                    if found.is_none() {
                        continue;
                    }
                    found
                };
                return Ok(Some(Rule {
                    function,
                    vars: body.vars,
                    when: when.into(),
                    value: body.value,
                    by: (t, k),
                    falls,
                }));
            }
        }
        Ok(None)
    }

    /// Whether a term is an integer variable minus a positive number.
    fn is_less(&self, t: Id, v: Id) -> bool {
        let (sum, constant) = self.t.store.parts(t);
        self.t.store.sort(v) == Sort::Int
            && matches!(&sum[..], [(x, k)] if *x == v && k.is_one())
            && constant.is_negative()
    }

    /// The number a variable is greater than where a comparison holds.
    fn above(&self, e: Expr, v: Id) -> Option<Rat> {
        let (atom, holds) = self.literal(e);
        let Some(&Leaf::Atom(a)) = self.t.store.leaves.get(&atom.index()) else {
            return None;
        };
        let Atom::Below { row, bound, strict } = &self.t.store.atoms[a as usize].0 else {
            return None;
        };
        // (The first factor of a row is positive.)
        let alone =
            matches!(&*self.t.store.rows[*row as usize].terms, [(x, k)] if *x == v && k.is_one());
        (alone && !holds && !strict).then(|| bound.clone())
    }

    fn all_of(&mut self, vars: &[Id], any: &[Expr]) -> Result<Expr, Error> {
        let mut body = self.cx.bool(false)?;
        for &e in any {
            body = self.cx.bin(BinOp::Or, body, e)?;
        }
        if vars.is_empty() {
            return Ok(body);
        }
        self.forall(vars, body, Vec::new())
    }
}

impl Parts<'_> {
    /// Whether some quantified formula in these speaks of a function of its variables and of the
    /// same function of less.
    pub(super) fn recursive(&self, roots: &[Expr]) -> bool {
        let mut seen: IdSet<u32> = IdSet::default();
        let mut stack: Vec<Expr> = roots.to_vec();
        while let Some(e) = stack.pop() {
            for i in reach(self, [Item::Expr(e.index())]) {
                let Item::Term(t) = i else { continue };
                if let Op::Forall(q) = self.t.store.get(t).op
                    && seen.insert(q)
                {
                    let q = &self.t.store.quantifiers[q as usize];
                    if self.goes_down(q) {
                        return true;
                    }
                    stack.push(q.body);
                }
            }
        }
        false
    }

    fn goes_down(&self, q: &Quantifier) -> bool {
        let mut plain: Vec<u32> = Vec::new();
        let mut less: Vec<u32> = Vec::new();
        for i in reach(self, [Item::Expr(q.body.index())]) {
            let Item::Term(t) = i else { continue };
            let term = self.t.store.get(t);
            let Op::Apply(f) = term.op else { continue };
            if term.args.iter().all(|a| q.vars.contains(a)) {
                plain.push(f);
            } else if (term.args.iter()).any(|&a| q.vars.iter().any(|&v| self.is_less(a, v))) {
                less.push(f);
            }
        }
        plain.iter().any(|f| less.contains(f))
    }

    /// Rules that values of functions at places next to each other suggest. Nothing says that
    /// they hold, but a model in which they do is one.
    pub(super) fn guessed(&mut self, hard: &[Expr]) -> Result<Vec<Expr>, Error> {
        let mut values: BTreeMap<(u32, Int), Rat> = BTreeMap::new();
        for e in self.conjuncts(hard)? {
            let Some(&(a, b)) = self.t.store.sides.get(&e.index()) else {
                continue;
            };
            let place = |p: &Self, t: Id| match (&p.t.store.get(t).op, &*p.t.store.get(t).args) {
                (Op::Apply(f), &[at]) if p.t.store.sort(at) == Sort::Int => {
                    let at = p.t.store.as_number(at)?;
                    p.t.store.functions[*f as usize]
                        .declared
                        .then_some((*f, at.num().clone()))
                }
                _ => None,
            };
            for (t, v) in self.solutions(a, b, |p, t| place(p, t).is_some()) {
                if let (Some(at), Some(v)) = (place(self, t), self.t.store.as_number(v)) {
                    values.insert(at, v.clone());
                }
            }
        }
        let mut out = Vec::new();
        let all: Vec<_> = values.into_iter().collect();
        for same in all.chunk_by(|((f, i), _), ((g, j), _)| f == g && i.add(&Int::ONE) == *j) {
            let [((f, first), u), (_, v), (_, w), _, ..] = same else {
                continue;
            };
            let step = v.sub(u);
            let factor = if step.is_zero() {
                Rat::ONE
            } else {
                w.sub(v).div(&step)
            };
            let more = v.sub(&factor.mul(u));
            let sort = self.t.store.functions[*f as usize].result;
            let fits = |s: &[((u32, Int), Rat)]| s[1].1 == s[0].1.mul(&factor).add(&more);
            if !same.windows(2).all(fits)
                || sort == Sort::Int && !(factor.is_int() && more.is_int())
            {
                continue;
            }
            let store = &mut *self.t.store;
            let x = store.bound(Sort::Int);
            let less = store.sum(&[(x, Rat::ONE)], Rat::MINUS_ONE, Sort::Int);
            let [at, before] = [x, less].map(|t| store.add(Op::Apply(*f), &[t], sort));
            let value = store.sum(&[(before, factor)], more, sort);
            let first = store.number(first.clone().into(), Sort::Int);
            let outside = store.compare(self.cx, x, first, false)?;
            let is = store.same(self.cx, at, value)?;
            let body = self.cx.bin(BinOp::Or, outside, is)?;
            out.push(self.forall(&[x], body, Vec::new())?);
        }
        Ok(out)
    }
}

/// Variables with the numbers at which recursion over them ends.
type Ends = Vec<(Id, Rat)>;

/// What has been found out about recursive functions.
#[derive(Default)]
pub(super) struct Recursion {
    /// By formula and clause, if that is a rule.
    rules: IdMap<Id, Rc<[Option<Rc<Rule>>]>>,
    /// Clauses as formulas.
    formulas: IdMap<Id, Vec<(u32, Expr)>>,
    proven: Vec<Proven>,
    /// Arguments that a search has been asked to keep small.
    near: IdSet<Id>,
}

/// Clauses that follow from rules, and from values of their functions where these say nothing.
struct Proven {
    rules: Vec<(Id, u32)>,
    values: Vec<Expr>,
    clauses: Vec<(Id, u32)>,
    /// What an attempt on each clause was made with: the clauses proven by then, and work.
    tried: Vec<((Id, u32), usize, usize)>,
}

impl Recursion {
    /// Whether induction proved anything.
    pub(super) fn helped(&self) -> bool {
        self.proven.iter().any(|p| !p.clauses.is_empty())
    }
}

impl Engine<'_, '_> {
    /// Rules for functions among the formulas an assignment holds for true, one for each
    /// function. None leads back to its function through another one.
    pub(super) fn rules(&mut self, relevant: &Relevant) -> Result<Vec<Rc<Rule>>, Stop> {
        let mut out: Vec<Rc<Rule>> = Vec::new();
        for (t, holds, _) in self.quantified(relevant) {
            if !holds {
                continue;
            }
            let found = match self.recursion.rules.get(&t) {
                Some(found) => Rc::clone(found),
                None => {
                    let c = self.closure(t)?;
                    let mut found = Vec::with_capacity(c.parts.len());
                    for (k, part) in (0..).zip(&c.parts) {
                        self.budget.charge(part.nodes.len())?;
                        found.push(self.terms_and_context().rule(t, k, part)?.map(Rc::new));
                    }
                    let found: Rc<[Option<Rc<Rule>>]> = found.into();
                    self.recursion.rules.insert(t, Rc::clone(&found));
                    found
                }
            };
            for rule in found.iter().flatten() {
                let known = out.iter().any(|r| r.function == rule.function);
                if !known && !self.leads_back(rule, &out) {
                    out.push(Rc::clone(rule));
                }
            }
        }
        Ok(out)
    }

    /// Whether the value of a rule rests on a function that rests on its own.
    fn leads_back(&mut self, rule: &Rule, others: &[Rc<Rule>]) -> bool {
        let p = self.terms_and_context();
        let mentions = |r: &Rule| -> Vec<u32> {
            let items = (r.when.iter().map(|e| Item::Expr(e.index()))).chain([Item::Term(r.value)]);
            (reach(&p, items).into_iter())
                .filter_map(|i| match i {
                    Item::Term(t) => match p.t.store.get(t).op {
                        Op::Apply(f) if f != r.function => Some(f),
                        _ => None,
                    },
                    Item::Expr(_) => None,
                })
                .collect()
        };
        let mut stack = mentions(rule);
        let mut seen: Vec<u32> = Vec::new();
        while let Some(f) = stack.pop() {
            if f == rule.function {
                return true;
            }
            if !seen.contains(&f) {
                seen.push(f);
                if let Some(r) = others.iter().find(|r| r.function == f) {
                    stack.extend(mentions(r));
                }
            }
        }
        false
    }

    /// Compares the values the search has for applications of functions with those of their
    /// rules. Where they differ, the round gets the instances that the latter come from.
    pub(super) fn unroll(
        &mut self,
        relevant: &Relevant,
        model: &Model,
        round: &mut Round,
    ) -> Result<(), Stop> {
        let literals: IdMap<Id, Lit> = (self.quantified(relevant).into_iter())
            .map(|(t, _, l)| (t, l))
            .collect();
        for &t in &relevant.terms {
            let term = self.store.get(t);
            let Op::Apply(f) = term.op else { continue };
            let (Some(rule), sort) = (model.rule(f).cloned(), term.sort) else {
                continue;
            };
            let args = term.args.clone();
            // A long way down is no way to start.
            if let Some((p, least)) = &rule.falls
                && self.store.as_number(args[*p]).is_none()
                && self.recursion.near.insert(args[*p])
            {
                let mut all = Vec::with_capacity(NEAR.len());
                for k in NEAR {
                    all.push(self.at_most(args[*p], &least.add(&Rat::from(k)), false)?);
                }
                round.wishes.push(all);
            }
            let (value, values, used) = {
                let mut eval = Evaluator::new(self.cx, self.store, self.sorts, model);
                let Ok(value) = eval.term(t) else { continue };
                let values: Result<Vec<Value>, Error> =
                    args.iter().map(|&a| eval.term(a)).collect();
                let values = values?;
                let used = model.unrolled(f, &values, TOLD);
                (value, values, used)
            };
            self.budget.charge(used.len() + 1)?;
            let same = match &value {
                Value::Number(x) => *x == self.number_value(t),
                _ if sort.width().is_some() => {
                    let e = self.store.expr(self.cx, t)?;
                    value.bits() == Some(self.word_value(e))
                }
                _ => true,
            };
            if same {
                continue;
            }
            for (f, values) in used {
                let rule = model.rule(f).expect("a rule").clone();
                let Some(terms) = self.plain_terms(&rule, &values)? else {
                    continue;
                };
                let l = literals[&rule.by.0];
                self.add_instance(rule.by.0, rule.by.1, &terms, 0, l, round)?;
            }
            for (&a, v) in args.iter().zip(&values) {
                let sort = self.store.sort(a);
                if let Some(v) = self.plain_term(v, sort)?
                    && v != a
                {
                    let e = self.store.same(self.cx, a, v)?;
                    if self.cx.as_const(e)?.is_none() && !self.denied_already(e) {
                        round.prefer.push(e);
                    }
                }
            }
        }
        Ok(())
    }

    /// Terms for the values of a rule's variables, in the order its clause has them.
    fn plain_terms(&mut self, rule: &Rule, values: &[Value]) -> Result<Option<Vec<Id>>, Stop> {
        let c = self.closure(rule.by.0)?;
        let vars = &c.parts[rule.by.1 as usize].vars;
        let mut out = Vec::with_capacity(vars.len());
        for v in vars {
            let at = rule.vars.iter().position(|x| x == v).expect("an argument");
            match self.plain_term(&values[at], self.store.sort(*v))? {
                Some(t) => out.push(t),
                None => return Ok(None),
            }
        }
        Ok(Some(out))
    }

    fn plain_term(&mut self, v: &Value, sort: Sort) -> Result<Option<Id>, Stop> {
        Ok(match v {
            Value::Number(x) => Some(self.store.number(x.clone(), sort)),
            Value::Word(..) => {
                let e = self.cx.constant(&v.bits().expect("a word"))?;
                Some(self.store.word(e, sort))
            }
            _ => None,
        })
    }

    /// The formulas of rules, and what the model has for their functions elsewhere. Whatever
    /// follows from these holds in the model.
    pub(super) fn known_of_rules(&mut self, model: &Model) -> Result<Vec<Expr>, Stop> {
        let mut out = Vec::new();
        let rules: Vec<Rc<Rule>> = model.rules().cloned().collect();
        for rule in rules {
            out.push(self.clause(rule.by.0, rule.by.1)?);
        }
        out.extend(self.values_beside(model)?);
        Ok(out)
    }

    fn values_beside(&mut self, model: &Model) -> Result<Vec<Expr>, Stop> {
        let mut out = Vec::new();
        let functions: Vec<u32> = model.rules().map(|r| r.function).collect();
        for f in functions {
            for (args, v) in model.beside(f, self.cx, self.store, self.sorts) {
                let params = self.store.functions[f as usize].params.clone();
                let result = self.store.functions[f as usize].result;
                let mut terms = Vec::with_capacity(args.len());
                for (a, &s) in args.iter().zip(&params) {
                    terms.extend(self.plain_term(a, s)?);
                }
                let Some(v) = self.plain_term(&v, result)? else {
                    continue;
                };
                if terms.len() == args.len() {
                    let t = self.store.add(Op::Apply(f), &terms, result);
                    out.push(self.store.same(self.cx, t, v)?);
                }
            }
        }
        Ok(out)
    }

    /// A clause for all values of its variables, as a formula.
    fn clause(&mut self, t: Id, k: u32) -> Result<Expr, Stop> {
        let known = self.recursion.formulas.get(&t);
        if let Some(e) = known.and_then(|all| all.iter().find(|c| c.0 == k)) {
            return Ok(e.1);
        }
        let c = self.closure(t)?;
        let part = &c.parts[k as usize];
        let e = self.terms_and_context().all_of(&part.vars, &part.any)?;
        self.recursion.formulas.entry(t).or_default().push((k, e));
        Ok(e)
    }

    /// Those of the clauses the assignment holds for true that are about functions with rules
    /// and follow from these by induction.
    pub(super) fn induced(&mut self, held: &[Id], model: &Model) -> Result<Vec<(Id, u32)>, Stop> {
        let rules: Vec<(Id, u32)> = model.rules().map(|r| r.by).collect();
        if self.inner || rules.is_empty() {
            return Ok(Vec::new());
        }
        let mut open: Vec<(Id, u32, Ends)> = Vec::new();
        for &t in held {
            let c = self.closure(t)?;
            for (k, part) in (0..).zip(&c.parts) {
                let from = self.falling(part, model);
                if !rules.contains(&(t, k)) && !from.is_empty() {
                    open.push((t, k, from));
                }
            }
        }
        if open.is_empty() {
            return Ok(Vec::new());
        }
        let values = self.values_beside(model)?;
        let all = &mut self.recursion.proven;
        let place = match all
            .iter()
            .position(|p| p.rules == rules && p.values == values)
        {
            Some(i) => i,
            None => {
                all.push(Proven {
                    rules,
                    values,
                    clauses: Vec::new(),
                    tried: Vec::new(),
                });
                all.len() - 1
            }
        };
        let mut turn = 0;
        while turn < WORK.len() {
            let mut more = false;
            for (t, k, from) in &open {
                let p = &self.recursion.proven[place];
                let (at, known) = ((*t, *k), p.clauses.len());
                if p.clauses.contains(&at) || p.tried.contains(&(at, known, turn)) {
                    continue;
                }
                let mut hard = self.known_of_rules(model)?;
                for (t, k) in self.recursion.proven[place].clauses.clone() {
                    hard.push(self.clause(t, k)?);
                }
                let c = self.closure(*t)?;
                let mut proven = false;
                for (v, least) in from {
                    let part = &c.parts[*k as usize];
                    proven =
                        proven || self.induction(&hard, part, (*v, least), WORK[turn], model)?;
                }
                let p = &mut self.recursion.proven[place];
                if proven {
                    p.clauses.push(at);
                    more = true;
                } else {
                    p.tried.push((at, known, turn));
                }
            }
            // What is new may make the others easy.
            turn = if more { 0 } else { turn + 1 };
        }
        Ok(self.recursion.proven[place].clauses.clone())
    }

    /// The variables of a clause that rules of its functions go down from, with the numbers
    /// they stop at.
    fn falling(&mut self, part: &Part, model: &Model) -> Ends {
        let mut out: Ends = Vec::new();
        let p = self.terms_and_context();
        for i in reach(&p, part.any.iter().map(|e| Item::Expr(e.index()))) {
            let Item::Term(t) = i else { continue };
            let term = p.t.store.get(t);
            if let Op::Apply(f) = term.op
                && let Some(rule) = model.rule(f)
                && let Some((at, least)) = &rule.falls
            {
                for (v, _) in p.t.store.parts(term.args[*at]).0 {
                    if part.vars.contains(&v) && out.iter().all(|x| x.0 != v) {
                        out.push((v, least.clone()));
                    }
                }
            }
        }
        out.truncate(TRIED);
        out
    }

    /// Whether a clause holds for `v` up to a number, and for one more wherever it holds for
    /// `v`.
    fn induction(
        &mut self,
        known: &[Expr],
        part: &Part,
        (v, least): (Id, &Rat),
        work: u64,
        model: &Model,
    ) -> Result<bool, Stop> {
        let least = Rat::from(least.floor());
        for step in [false, true] {
            let mut hard = known.to_vec();
            let x = self.store.witness(Sort::Int);
            let end = self.at_most(x, &least, false)?;
            let mut at = x;
            if step {
                let below = self.at_most(x, &least, true)?;
                hard.push(self.cx.un(UnOp::Not, below)?);
                let any = self.with(&part.any, &[(v, x)])?;
                let others: Vec<Id> = part.vars.iter().copied().filter(|&w| w != v).collect();
                hard.push(self.terms_and_context().all_of(&others, &any)?);
                at = self.store.sum(&[(x, Rat::ONE)], Int::ONE.into(), Sort::Int);
            } else {
                hard.push(end);
            }
            let mut pairs = Vec::with_capacity(part.vars.len());
            for &w in &part.vars {
                let sort = self.store.sort(w);
                pairs.push((w, if w == v { at } else { self.store.witness(sort) }));
            }
            let mut any = self.with(&part.any, &pairs)?;
            if step {
                any = self.unfolded(any, x, model)?;
            }
            for e in any {
                hard.push(self.cx.un(UnOp::Not, e)?);
            }
            if !self.refutes(&hard, work)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Formulas with the values rules give for functions of more than `x`, which is where the
    /// rules end or more.
    fn unfolded(&mut self, any: Vec<Expr>, x: Id, model: &Model) -> Result<Vec<Expr>, Stop> {
        let mut pairs: Vec<(Id, Id)> = Vec::new();
        for i in reach(
            &self.terms_and_context(),
            any.iter().map(|e| Item::Expr(e.index())),
        ) {
            let Item::Term(t) = i else { continue };
            let term = self.store.get(t);
            let Op::Apply(f) = term.op else { continue };
            // (Nothing else has to hold for the rule.)
            if let Some(rule) = model.rule(f).cloned()
                && let ([_], Some((p, _))) = (&*rule.when, &rule.falls)
                && let (sum, more) = self.store.parts(term.args[*p])
                && matches!(&sum[..], [(v, k)] if *v == x && k.is_one())
                && !more.is_negative()
                && !more.is_zero()
            {
                let args = term.args.clone();
                let all: Vec<(Id, Id)> = rule.vars.iter().copied().zip(args).collect();
                let none = Definitions::default();
                let mut r = Rewriter::substitution(self.terms_and_context(), &none, None, &all)?;
                pairs.push((t, r.term(rule.value)?));
            }
        }
        if pairs.is_empty() {
            return Ok(any);
        }
        self.with(&any, &pairs)
    }

    /// Goes through all values of the variables that a clause can fail for in the model, if it
    /// says itself that these are few: for which it does.
    pub(super) fn each(
        &mut self,
        part: &Part,
        model: &Model,
        most: usize,
    ) -> Result<Option<Vec<Vec<Value>>>, Stop> {
        let mut ends: Vec<[Option<Rat>; 2]> = vec![[None, None]; part.vars.len()];
        let mut words: Vec<usize> = vec![0; part.vars.len()];
        for (v, n) in part.vars.iter().zip(&mut words) {
            *n = match self.store.sort(*v) {
                Sort::Int => 0,
                Sort::Bool => 2,
                Sort::Word(w) if w.bits() < 8 => 1 << w.bits(),
                _ => return Ok(None),
            };
        }
        {
            let p = self.terms_and_context();
            let mut eval = Evaluator::new(p.cx, p.t.store, p.t.sorts, model);
            for &e in &part.any {
                // Where this fails, one variable has a bound by things without any.
                let (atom, holds) = p.literal(e);
                let Some(&Leaf::Atom(a)) = p.t.store.leaves.get(&atom.index()) else {
                    continue;
                };
                let Atom::Below { row, bound, .. } = &p.t.store.atoms[a as usize].0 else {
                    continue;
                };
                let mut at = None;
                let mut rest = bound.clone();
                let mut fine = true;
                for (t, k) in &p.t.store.rows[*row as usize].terms {
                    if let Some(i) = part.vars.iter().position(|v| v == t) {
                        fine &= at.replace((i, k.clone())).is_none();
                        continue;
                    }
                    match eval.term(*t) {
                        Ok(Value::Number(x)) if !part.items.contains(&code(Item::Term(*t))) => {
                            rest = rest.sub(&x.mul(k));
                        }
                        _ => fine = false,
                    }
                }
                let (Some((i, k)), true) = (at, fine) else {
                    continue;
                };
                // k * v <= rest, or the opposite, is what has to be.
                let end = rest.div(&k);
                let upper = holds == k.is_negative();
                let slot = &mut ends[i][usize::from(upper)];
                let nearer = slot
                    .as_ref()
                    .is_none_or(|old| if upper { end < *old } else { end > *old });
                if nearer {
                    *slot = Some(end);
                }
            }
        }
        let mut sizes = Vec::with_capacity(part.vars.len());
        let mut whole: usize = 1;
        for (end, &n) in ends.iter().zip(&words) {
            let n = match end {
                _ if n > 0 => n,
                [Some(l), Some(h)] => {
                    let n = h.floor().sub(&l.ceil()).add(&Int::ONE);
                    match n.small() {
                        Some(n) => n.max(0) as usize,
                        None if n.is_negative() => 0,
                        None => return Ok(None),
                    }
                }
                _ => return Ok(None),
            };
            sizes.push(n);
            whole = whole.saturating_mul(n);
        }
        if whole > EACH {
            return Ok(None);
        }
        self.budget.charge(whole * part.nodes.len().max(1))?;
        let mut out = Vec::new();
        for mut i in 0..whole {
            let mut values = Vec::with_capacity(sizes.len());
            for ((n, end), &v) in sizes.iter().zip(&ends).zip(&part.vars) {
                let k = (i % n) as i64;
                i /= n;
                values.push(match (end, self.store.sort(v).width()) {
                    (_, Some(w)) => Value::word(&BitVec::wrapping_from_u64(w, k as u64)),
                    ([Some(l), _], None) => Value::Number(l.ceil().add(&Int::from(k)).into()),
                    _ => unreachable!("an end"),
                });
            }
            let mut eval = Evaluator::new(self.cx, self.store, self.sorts, model);
            eval.assume(&part.vars, &values);
            let mut fails = true;
            for &e in &part.any {
                match eval.expr(e) {
                    Ok(v) if v.is_zero() => {}
                    Ok(_) => {
                        fails = false;
                        break;
                    }
                    Err(Error::Unsupported(_)) => return Ok(None),
                    Err(e) => return Err(e.into()),
                }
            }
            if fails {
                out.push(values);
                if out.len() == most {
                    break;
                }
            }
        }
        Ok(Some(out))
    }

    fn with(&mut self, any: &[Expr], pairs: &[(Id, Id)]) -> Result<Vec<Expr>, Stop> {
        let none = Definitions::default();
        let mut r = Rewriter::substitution(self.terms_and_context(), &none, None, pairs)?;
        let all: Result<Vec<Expr>, Error> = any.iter().map(|&e| r.expr(e)).collect();
        Ok(all?)
    }

    /// Whether another search finds that these cannot hold together.
    fn refutes(&mut self, hard: &[Expr], work: u64) -> Result<bool, Stop> {
        let budget = Budget::new(self.budget.left().min(work), self.budget.deadline);
        let mut inner = Engine::new(self.cx, self.store, self.sorts, &[], budget, self.limits);
        inner.inner = true;
        #[cfg(test)]
        let audit = super::audit::pause();
        let outcome = inner.solve(hard, &[]);
        #[cfg(test)]
        super::audit::resume(audit);
        let used = inner.budget.used;
        self.budget.charge(used as usize)?;
        match outcome {
            Ok(Outcome::Unsat(_)) => Ok(true),
            Err(Stop(why @ crate::prove::Unknown::Deadline)) => Err(Stop(why)),
            _ => Ok(false),
        }
    }
}
