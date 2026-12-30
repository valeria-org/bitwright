//! Functions given by recursion. Where a formula says what `f(x)` is by values of `f` at less
//! than `x`, that is a definition as good as any for all `x` it speaks of, and no table of
//! values is one. A model takes the formula for what the function is ([`Rule`]). Then it needs
//! no proof, only the other formulas about the function do. What these say of all numbers
//! follows by induction if at all.

use super::big::{Int, Rat};
use super::engine::{Engine, Outcome, Relevant, Round};
use super::model::{Evaluated, Evaluator, Model, Value};
use super::quantifier::{Part, reach};
use super::read::Parts;
use super::simplify::{Definitions, Item, Rewriter, code};
use super::terms::{Atom, Id, Leaf, Op, Sort};
use super::{Budget, Stop};
use crate::hash::{IdMap, IdSet};
use crate::prove::sat::Lit;
use crate::{BinOp, BitVec, Error, Expr, UnOp};
use std::collections::{BTreeMap, HashMap, VecDeque};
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
#[derive(Clone)]
pub(super) struct Rule {
    pub(super) function: u32,
    /// In the order of its arguments.
    pub(super) vars: Box<[Id]>,
    /// How many of these are one value where the rule holds.
    fixed: usize,
    /// All of these hold where the rule does.
    pub(super) when: Box<[Expr]>,
    pub(super) value: Id,
    /// The formula and clause that say so.
    pub(super) by: Place,
    /// The functions in its conditions and value.
    pub(super) uses: Box<[u32]>,
    /// A value may rest on others of the function, by way of others or at once.
    pub(super) returns: bool,
    /// The integer argument that is less in each application this rests on, if it is one, and
    /// what it is above.
    pub(super) falls: Option<(usize, Rat)>,
    /// Where recursion has an end, if not everywhere, and what the function is elsewhere.
    pub(super) beyond: Option<(Expr, Id)>,
}

impl Rule {
    /// Whether it is about one value of some argument.
    pub(super) fn is_partial(&self) -> bool {
        self.fixed > 0
    }
}

impl Parts<'_> {
    /// Ways to read a clause as a rule for a function of its variables. Whether there is a
    /// function like that is not said.
    pub(super) fn rule(&mut self, t: Id, k: u32, part: &Part) -> Result<Vec<Rc<Rule>>, Error> {
        let mut out = Vec::new();
        for (i, &e) in part.any.iter().enumerate() {
            for (function, body) in self.heads(e, &part.vars)? {
                let mut when = Vec::with_capacity(part.any.len());
                let mut vars = body.vars;
                let mut fixed = 0;
                for x in &mut vars {
                    if !part.vars.contains(x) {
                        let sort = self.t.store.sort(*x);
                        let is = std::mem::replace(x, self.t.store.bound(sort));
                        when.push(self.t.store.same(self.cx, *x, is)?);
                        fixed += 1;
                    }
                }
                for (j, &other) in part.any.iter().enumerate() {
                    if j != i {
                        when.push(self.cx.un(UnOp::Not, other)?);
                    }
                }
                let ruled = |e: &Expr| {
                    !reach(self, [Item::Expr(e.index())]).iter().any(|i| {
                        matches!(i, Item::Term(t) if self.t.store.get(*t).op == Op::Apply(function))
                    })
                };
                if !when.iter().all(ruled) {
                    continue;
                }
                let items =
                    (when.iter().map(|e| Item::Expr(e.index()))).chain([Item::Term(body.value)]);
                let mut uses: Vec<u32> = Vec::new();
                let mut fine = true;
                // (`f(x) = 2 * (f(x) div 2)` says something of `f`, but not what it is.)
                let given = self.t.store.functions[function as usize].given;
                for i in reach(self, items) {
                    let Item::Term(t) = i else { continue };
                    let term = self.t.store.get(t);
                    match term.op {
                        Op::Forall(_) => fine = false,
                        Op::Apply(f) if f == function && term.args == vars && !given => {
                            fine = false;
                        }
                        Op::Apply(f) if !uses.contains(&f) => uses.push(f),
                        _ => {}
                    }
                }
                // (What is said of one place says little of the function, unless that is by others.)
                if fine && (fixed == 0 || uses.contains(&function)) {
                    out.push(Rc::new(Rule {
                        function,
                        vars,
                        fixed,
                        when: when.into(),
                        value: body.value,
                        by: (t, k),
                        uses: uses.into(),
                        returns: false,
                        falls: None,
                        beyond: None,
                    }));
                }
            }
        }
        Ok(out)
    }

    /// What several rules for one function say together, the first that applies.
    pub(super) fn merged(&mut self, rules: &[Rc<Rule>]) -> Result<Rc<Rule>, Error> {
        let [first, .., last] = rules else {
            return Ok(Rc::clone(&rules[0]));
        };
        let none = Definitions::default();
        let mut value = last.value;
        let mut any = self.cx.bool(false)?;
        for rule in rules.iter().rev() {
            let pairs: Vec<(Id, Id)> = (rule.vars.iter().copied())
                .zip(first.vars.iter().copied())
                .collect();
            let mut r = Rewriter::substitution(self.again(), &none, None, &pairs)?;
            let here = r.term(rule.value)?;
            let when: Result<Vec<Expr>, Error> = rule.when.iter().map(|&e| r.expr(e)).collect();
            let mut all = self.cx.bool(true)?;
            for e in when? {
                all = self.cx.bin(BinOp::And, all, e)?;
            }
            value = if Rc::ptr_eq(rule, last) {
                here
            } else {
                self.t.store.choose(self.cx, all, here, value)?
            };
            any = self.cx.bin(BinOp::Or, any, all)?;
        }
        let mut uses: Vec<u32> = rules.iter().flat_map(|r| r.uses.iter().copied()).collect();
        uses.sort_unstable();
        uses.dedup();
        Ok(Rc::new(Rule {
            when: [any].into(),
            value,
            uses: uses.into(),
            ..Rule::clone(first)
        }))
    }

    /// Whether a term is an integer variable minus a positive number.
    pub(super) fn is_less(&self, t: Id, v: Id) -> bool {
        let (sum, constant) = self.t.store.parts(t);
        self.t.store.sort(v) == Sort::Int
            && matches!(&sum[..], [(x, k)] if *x == v && k.is_one())
            && constant.is_negative()
    }

    /// The number a variable is greater than where a comparison holds.
    pub(super) fn above(&self, e: Expr, v: Id) -> Option<Rat> {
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

/// A formula and one of its clauses.
type Place = (Id, u32);

/// Rules for some functions, one for each.
type Rules = Rc<[Rc<Rule>]>;

/// Rules that rest on each other.
type Group = Vec<Rc<Rule>>;

/// A clause to prove, with where an induction may start.
type Open = (Place, Ends);

/// Those rules that rest on each other once `rule` is one of them, itself first, with the
/// places of the rest. There are none if it leads nowhere it is reached from.
pub(super) fn cycle(
    rule: &Rc<Rule>,
    others: &[Rc<Rule>],
    places: &IdMap<u32, usize>,
) -> (Vec<Rc<Rule>>, Vec<usize>) {
    let from = |start: &Rule| -> IdSet<u32> {
        let mut seen: IdSet<u32> = IdSet::default();
        let mut stack = start.uses.to_vec();
        while let Some(f) = stack.pop() {
            if seen.insert(f) {
                if f == rule.function {
                    stack.extend(&*rule.uses);
                } else if let Some(&at) = places.get(&f) {
                    stack.extend(&*others[at].uses);
                }
            }
        }
        seen
    };
    let reached = from(rule);
    if !reached.contains(&rule.function) {
        return (Vec::new(), Vec::new());
    }
    let mut at: Vec<usize> = (reached.iter())
        .filter_map(|f| places.get(f).copied())
        .filter(|&i| from(&others[i]).contains(&rule.function))
        .collect();
    at.sort_unstable();
    let all = at.iter().map(|&i| Rc::clone(&others[i]));
    (std::iter::once(Rc::clone(rule)).chain(all).collect(), at)
}

/// What has been found out about recursive functions.
#[derive(Default)]
pub(super) struct Recursion {
    /// Ways to read formulas as rules.
    rules: IdMap<Id, Rules>,
    /// The formulas last held for true, and the rules among them.
    last: Option<(Vec<Id>, Rules)>,
    /// What is known of rules that rest on each other.
    groups: HashMap<Vec<(u32, Place)>, Option<Group>>,
    pub(super) sizes: super::founded::Sizes,
    /// Clauses as formulas.
    formulas: IdMap<Id, Vec<(u32, Expr)>>,
    proven: Vec<Proven>,
    /// Arguments that a search has been asked to keep small.
    near: IdSet<Id>,
}

/// Clauses that follow from rules, and from values of their functions where these say nothing.
struct Proven {
    rules: Vec<Place>,
    values: Vec<Expr>,
    clauses: Vec<Place>,
    /// What an attempt on each clause was made with: the clauses proven by then, and work.
    tried: Vec<(Place, usize, usize)>,
}

impl Recursion {
    /// What another search about the same assertions may go on with.
    pub(super) fn kept(mut self) -> Self {
        self.near.clear();
        for p in &mut self.proven {
            p.tried.clear();
        }
        self
    }

    /// Whether any function was given by recursion.
    pub(super) fn found(&self) -> bool {
        self.groups.values().any(Option::is_some)
    }

    /// Whether induction proved anything.
    pub(super) fn helped(&self) -> bool {
        self.proven.iter().any(|p| !p.clauses.is_empty())
    }
}

impl Engine<'_, '_> {
    /// Rules for functions among the formulas an assignment holds for true, one for each
    /// function. There are functions like these.
    pub(super) fn rules(&mut self, relevant: &Relevant) -> Result<Rules, Stop> {
        let held: Vec<Id> = (self.quantified(relevant).into_iter())
            .filter_map(|(t, holds, _)| holds.then_some(t))
            .collect();
        self.rules_among(held)
    }

    /// The quantified formulas the assertions are made of, and whether rules among them give a
    /// function by recursion.
    pub(super) fn recursive(&mut self, roots: &[Expr]) -> Result<bool, Stop> {
        let p = self.terms_and_context();
        let all = reach(&p, roots.iter().map(|e| Item::Expr(e.index())));
        let formula = |i: Item| match i {
            Item::Term(t) if matches!(p.t.store.get(t).op, Op::Forall(_)) => Some(t),
            _ => None,
        };
        let held: Vec<Id> = all.into_iter().filter_map(formula).collect();
        Ok(self.rules_among(held)?.iter().any(|r| r.returns))
    }

    fn rules_among(&mut self, held: Vec<Id>) -> Result<Rules, Stop> {
        if let Some((of, rules)) = &self.recursion.last
            && *of == held
        {
            return Ok(Rc::clone(rules));
        }
        let mut all: Vec<Rc<Rule>> = Vec::new();
        for &t in &held {
            match self.recursion.rules.get(&t) {
                Some(found) => all.extend(found.iter().cloned()),
                None => {
                    let c = self.closure(t)?;
                    let mut found = Vec::new();
                    for (k, part) in (0..).zip(&c.parts) {
                        self.budget.charge(part.nodes.len())?;
                        found.extend(self.terms_and_context().rule(t, k, part)?);
                    }
                    all.extend(found.iter().cloned());
                    self.recursion.rules.insert(t, found.into());
                }
            }
        }
        // Those that say the most of a function come first.
        all.sort_by_key(|r| r.fixed);
        let mut out: Vec<Rc<Rule>> = Vec::new();
        let mut places: IdMap<u32, usize> = IdMap::default();
        for rule in &all {
            if places.contains_key(&rule.function) {
                continue;
            }
            let (mut group, places_of) = cycle(rule, &out, &places);
            if !group.is_empty() {
                let Some(all) = self.existing(&group)? else {
                    continue;
                };
                group = all;
            }
            for (r, at) in group.iter().skip(1).zip(places_of) {
                out[at] = Rc::clone(r);
            }
            places.insert(rule.function, out.len());
            out.push(group.first().map_or_else(|| Rc::clone(rule), Rc::clone));
        }
        let rules: Rules = out.into();
        self.recursion.last = Some((held, Rc::clone(&rules)));
        Ok(rules)
    }

    /// Rules that rest on each other, with how they do, if there are functions like that.
    fn existing(&mut self, group: &[Rc<Rule>]) -> Result<Option<Group>, Stop> {
        let key: Vec<(u32, Place)> = group.iter().map(|r| (r.function, r.by)).collect();
        if let Some(known) = self.recursion.groups.get(&key) {
            return Ok(known.clone());
        }
        let found = self.founded(group)?.map(|ends| {
            (group.iter().zip(ends))
                .map(|(r, end)| {
                    Rc::new(Rule {
                        returns: end.returns,
                        falls: end.falls,
                        beyond: end.beyond,
                        ..Rule::clone(r)
                    })
                })
                .collect::<Vec<_>>()
        });
        self.recursion.groups.insert(key, found.clone());
        Ok(found)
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
        let mut known = Evaluated::default();
        for &t in &relevant.terms {
            let term = self.store.get(t);
            let Op::Apply(f) = term.op else { continue };
            let Some(rule) = model.rule(f).cloned() else {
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
                continue;
            }
            let (value, values, used) = {
                let eval = Evaluator::new(self.cx, self.store, self.sorts, model);
                let mut eval = eval.with(std::mem::take(&mut known));
                let before = eval.size();
                let value = eval.term(t);
                let values: Result<Vec<Value>, Error> =
                    args.iter().map(|&a| eval.term(a)).collect();
                self.budget.charge(eval.size() - before + model.steps())?;
                known = eval.known();
                let Ok(value) = value else { continue };
                let values = values?;
                let used = model.unrolled(f, &values, TOLD);
                (value, values, used)
            };
            self.budget.charge(used.len() + 1)?;
            // (The table has what the search takes the function for.)
            if model.tabled(f, &values).is_none_or(|v| *v == value) {
                continue;
            }
            // Values say the most where there are plain ones for all arguments.
            let plain = |v: &Value| matches!(v, Value::Number(_) | Value::Word(..));
            if rule.when.is_empty() || !values.iter().all(plain) {
                self.unfold(t, model, &literals, &mut known, round)?;
            }
            if let Some((_, beyond)) = rule.beyond {
                let e = self.store.same(self.cx, t, beyond)?;
                if self.cx.as_const(e)?.is_none() && self.assigned_already(e).is_none() {
                    round.prefer.push(e);
                }
            }
            for (f, values) in used {
                let rule = model.rule(f).expect("a rule").clone();
                if !model.applies(f, &values, self.cx, self.store, self.sorts) {
                    continue;
                }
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
                    if self.cx.as_const(e)?.is_none() && self.assigned_already(e).is_none() {
                        round.prefer.push(e);
                    }
                }
            }
        }
        Ok(())
    }

    /// Adds what rules say of an application, and of those its value rests on in the model.
    fn unfold(
        &mut self,
        t: Id,
        model: &Model,
        literals: &IdMap<Id, Lit>,
        known: &mut Evaluated,
        round: &mut Round,
    ) -> Result<(), Stop> {
        let mut seen: IdSet<Id> = IdSet::default();
        let mut todo = VecDeque::from([t]);
        while let Some(t) = todo.pop_front() {
            if seen.len() == TOLD || !seen.insert(t) {
                continue;
            }
            let term = self.store.get(t);
            let Op::Apply(f) = term.op else { continue };
            let args = term.args.clone();
            let Some(rule) = model.rule(f).cloned() else {
                continue;
            };
            if !rule.when.is_empty() {
                let eval = Evaluator::new(self.cx, self.store, self.sorts, model);
                let mut eval = eval.with(std::mem::take(known));
                let before = eval.size();
                let values: Result<Vec<Value>, Error> =
                    args.iter().map(|&a| eval.term(a)).collect();
                self.budget.charge(eval.size() - before + 1)?;
                *known = eval.known();
                if !values.is_ok_and(|v| model.applies(f, &v, self.cx, self.store, self.sorts)) {
                    continue;
                }
            }
            let c = self.closure(rule.by.0)?;
            let vars = &c.parts[rule.by.1 as usize].vars;
            let place = |v: &Id| rule.vars.iter().position(|x| x == v).expect("an argument");
            let terms: Vec<Id> = vars.iter().map(|v| args[place(v)]).collect();
            self.add_instance(rule.by.0, rule.by.1, &terms, 0, literals[&rule.by.0], round)?;
            let none = Definitions::default();
            let pairs: Vec<(Id, Id)> = rule.vars.iter().copied().zip(args).collect();
            let mut r = Rewriter::substitution(self.terms_and_context(), &none, None, &pairs)?;
            let value = r.term(rule.value)?;
            let mut eval = Evaluator::new(self.cx, self.store, self.sorts, model);
            if eval.term(value).is_ok() {
                todo.extend(eval.by_rules());
            }
            self.budget.charge(eval.size() + model.steps())?;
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
    pub(super) fn known_of_rules(
        &mut self,
        model: &Model,
        about: impl Fn(&Rule) -> bool,
    ) -> Result<Vec<Expr>, Stop> {
        let mut out = Vec::new();
        let rules: Vec<Rc<Rule>> = model.rules().filter(|r| about(r)).cloned().collect();
        for rule in rules {
            out.push(self.clause(rule.by.0, rule.by.1)?);
            if let Some((inside, value)) = rule.beyond {
                let sort = self.store.functions[rule.function as usize].result;
                let t = self.store.add(Op::Apply(rule.function), &rule.vars, sort);
                let same = self.store.same(self.cx, t, value)?;
                let all = self
                    .terms_and_context()
                    .all_of(&rule.vars, &[inside, same])?;
                out.push(all);
            }
        }
        out.extend(self.values_beside(model, about)?);
        Ok(out)
    }

    fn values_beside(
        &mut self,
        model: &Model,
        about: impl Fn(&Rule) -> bool,
    ) -> Result<Vec<Expr>, Stop> {
        let mut out = Vec::new();
        let functions: Vec<u32> = (model.rules().filter(|r| about(r)))
            .map(|r| r.function)
            .collect();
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
    pub(super) fn induced(&mut self, held: &[Id], model: &Model) -> Result<Vec<Place>, Stop> {
        let rules: Vec<Place> = model.rules().map(|r| r.by).collect();
        if self.inner || rules.is_empty() {
            return Ok(Vec::new());
        }
        // Nothing but the functions that a clause rests on matters for it, and what others are
        // may change all the time.
        let mut open: BTreeMap<(usize, Vec<u32>), Vec<Open>> = BTreeMap::new();
        for &t in held {
            let c = self.closure(t)?;
            for (k, part) in (0..).zip(&c.parts) {
                let from = self.falling(part, model);
                if !rules.contains(&(t, k)) && !from.is_empty() {
                    let on = self.rests_on(part, model);
                    let clause = ((t, k), from);
                    open.entry((on.len(), on)).or_default().push(clause);
                }
            }
        }
        let mut found: Vec<(Vec<u32>, Vec<Place>)> = Vec::new();
        for ((_, on), open) in open {
            let about = |r: &Rule| on.contains(&r.function);
            let rules: Vec<Place> = (model.rules().filter(|r| about(r))).map(|r| r.by).collect();
            let values = self.values_beside(model, about)?;
            let all = &mut self.recursion.proven;
            let same = |p: &Proven| p.rules == rules && p.values == values;
            let place = match all.iter().position(same) {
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
            // (What rests on others may hold only as long as those stay what they are.)
            let part = |of: &[u32]| of.iter().all(|f| on.contains(f));
            let before: Vec<Place> = (found.iter().filter(|(of, _)| part(of)))
                .flat_map(|(_, clauses)| clauses.iter().copied())
                .collect();
            self.induce(place, &open, &before, model, about)?;
            let new = self.recursion.proven[place].clauses.clone();
            found.push((on, new));
        }
        Ok(found.into_iter().flat_map(|(_, clauses)| clauses).collect())
    }

    /// Looks for proofs of clauses about some functions, by the rules of these and `before`.
    fn induce(
        &mut self,
        place: usize,
        open: &[Open],
        before: &[Place],
        model: &Model,
        about: impl Fn(&Rule) -> bool,
    ) -> Result<(), Stop> {
        let mut turn = 0;
        while turn < WORK.len() {
            let mut more = false;
            for (at, from) in open {
                let p = &self.recursion.proven[place];
                let known: Vec<Place> = (before.iter())
                    .chain(p.clauses.iter().filter(|c| !before.contains(c)))
                    .copied()
                    .collect();
                if known.contains(at) || p.tried.contains(&(*at, known.len(), turn)) {
                    continue;
                }
                let mut hard = self.known_of_rules(model, &about)?;
                for &(t, k) in &known {
                    hard.push(self.clause(t, k)?);
                }
                let c = self.closure(at.0)?;
                let mut proven = false;
                for (v, least) in from {
                    let part = &c.parts[at.1 as usize];
                    proven =
                        proven || self.induction(&hard, part, (*v, least), WORK[turn], model)?;
                }
                let p = &mut self.recursion.proven[place];
                if proven {
                    p.clauses.push(*at);
                    more = true;
                } else {
                    p.tried.push((*at, known.len(), turn));
                }
            }
            // What is new may make the others easy.
            turn = if more { 0 } else { turn + 1 };
        }
        Ok(())
    }

    /// The functions with a rule that a clause is about, or those are by their rules.
    fn rests_on(&mut self, part: &Part, model: &Model) -> Vec<u32> {
        let p = self.terms_and_context();
        let mut out: Vec<u32> = Vec::new();
        let mut stack: Vec<u32> = Vec::new();
        for i in reach(&p, part.any.iter().map(|e| Item::Expr(e.index()))) {
            let Item::Term(t) = i else { continue };
            match p.t.store.get(t).op {
                Op::Apply(f) => stack.push(f),
                Op::Forall(q) => stack.extend(&p.t.store.quantifiers[q as usize].functions),
                _ => {}
            }
        }
        while let Some(f) = stack.pop() {
            if let Some(rule) = model.rule(f)
                && !out.contains(&f)
            {
                out.push(f);
                stack.extend(&*rule.uses);
            }
        }
        out.sort_unstable();
        out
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
            let args = term.args.clone();
            // (Nothing else has to hold for the rule.)
            if let Some(rule) = model.rule(f).cloned()
                && let Some((p, least)) = &rule.falls
                && rule.beyond.is_none()
                && match &*rule.when {
                    [] => true,
                    [e] => {
                        let above = self.terms_and_context().above(*e, rule.vars[*p]);
                        above.is_some_and(|l| l <= *least)
                    }
                    _ => false,
                }
                && let (sum, more) = self.store.parts(args[*p])
                && matches!(&sum[..], [(v, k)] if *v == x && k.is_one())
                && !more.is_negative()
                && !more.is_zero()
            {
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

    pub(super) fn with(&mut self, any: &[Expr], pairs: &[(Id, Id)]) -> Result<Vec<Expr>, Stop> {
        let none = Definitions::default();
        let mut r = Rewriter::substitution(self.terms_and_context(), &none, None, pairs)?;
        let all: Result<Vec<Expr>, Error> = any.iter().map(|&e| r.expr(e)).collect();
        Ok(all?)
    }

    /// Whether another search finds that these cannot hold together.
    pub(super) fn refutes(&mut self, hard: &[Expr], work: u64) -> Result<bool, Stop> {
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
