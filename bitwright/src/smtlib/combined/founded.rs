//! Whether functions given by recursion exist. They do if no value can rest on others forever:
//! if from each application to those in its value something gets less that cannot do so without
//! end. That is an integer, a word, the size of a value of a datatype or the length of a
//! string, or several of them in order. What to try is taken from the conditions the
//! applications are under, and that it gets less is a question to another search.

use super::Stop;
use super::big::Rat;
use super::engine::Engine;
use super::quantifier::reach;
use super::read::Parts;
use super::rules::Rule;
use super::simplify::{Definitions, Item, Rewriter, code, parts_of};
use super::terms::{Atom, Function, Id, Leaf, Op, Sort, TextOp};
use crate::expr::OpCode;
use crate::hash::{IdMap, IdSet};
use crate::{BinOp, CmpOp, Error, Expr, UnOp};
use std::collections::HashSet;
use std::rc::Rc;

/// Places in a term that are looked at for applications.
const PLACES: usize = 1 << 12;
/// Applications in the values of functions that rest on each other.
const CALLS: usize = 64;
/// What is tried for one function to get less, and for several together.
const TRIED: usize = 12;
const TOGETHER: usize = 64;
/// Work for one question.
const WORK: u64 = 1 << 14;

/// How recursion of a function ends.
#[derive(Clone, Default)]
pub(super) struct End {
    /// It is recursion after all.
    pub(super) returns: bool,
    /// The integer argument that gets less, if it is that simple, and what it is above then.
    pub(super) falls: Option<(usize, Rat)>,
    /// Where it does end if not everywhere, and a value for the function elsewhere.
    pub(super) beyond: Option<(Expr, Id)>,
}

/// An application in the value of a rule of one of the functions a group is about.
pub(super) struct Call {
    term: Id,
    pub(super) from: usize,
    pub(super) to: usize,
    pub(super) args: Box<[Id]>,
    /// The value rests on this only where all of these hold.
    pub(super) path: Vec<Expr>,
}

/// What gets less.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Measure {
    /// By one or more, and where it does it is no less than zero.
    Number(Id),
    /// By an order of the words of one width.
    Word(Id, Order),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Order {
    signed: bool,
    /// The greater word counts as less.
    up: bool,
}

/// How what is measured goes on along an application.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Goes {
    Down,
    /// It gets no greater.
    Level,
    Anywhere,
}

impl Parts<'_> {
    /// The applications of functions of the group in the value of rule `from`. `None` if a
    /// quantifier has one, or they are too many.
    pub(super) fn calls(
        &mut self,
        group: &[Rc<Rule>],
        from: usize,
    ) -> Result<Option<Vec<Call>>, Error> {
        const TOP: u32 = u32::MAX;
        let rule = &group[from];
        let place = |f: u32| group.iter().position(|r| r.function == f);
        let start = |rule: &Rule| -> Vec<Item> {
            (rule.when.iter().map(|e| Item::Expr(e.index())))
                .chain([Item::Term(rule.value)])
                .collect()
        };
        // What has such an application in it.
        let mut has: IdSet<u64> = IdSet::default();
        let mut parts = Vec::new();
        for i in reach(self, start(rule)) {
            parts.clear();
            parts_of(self.cx, self.t.store, i, &mut parts);
            let mut found = parts.iter().any(|&p| has.contains(&code(p)));
            if let Item::Term(t) = i {
                match self.t.store.get(t).op {
                    Op::Apply(f) => found |= place(f).is_some(),
                    Op::Forall(q) => {
                        let inside = &self.t.store.quantifiers[q as usize].functions;
                        if found || inside.iter().any(|&f| place(f).is_some()) {
                            return Ok(None);
                        }
                    }
                    _ => {}
                }
            }
            if found {
                has.insert(code(i));
            }
        }
        let mut out: Vec<Call> = Vec::new();
        // Each condition with the one before it.
        let mut paths: Vec<(u32, Expr)> = Vec::new();
        let mut stack: Vec<(Item, u32)> = Vec::new();
        let mut top = TOP;
        for &e in &rule.when {
            stack.push((Item::Expr(e.index()), top));
            paths.push((top, e));
            top = paths.len() as u32 - 1;
        }
        stack.push((Item::Term(rule.value), top));
        let mut seen: HashSet<(u64, u32)> = HashSet::new();
        while let Some((i, path)) = stack.pop() {
            if !has.contains(&code(i)) || !seen.insert((code(i), path)) {
                continue;
            }
            if seen.len() > PLACES || out.len() > CALLS {
                return Ok(None);
            }
            let (condition, arms) = match i {
                Item::Term(t) => {
                    let term = self.t.store.get(t);
                    match term.op {
                        Op::If(c) => (Some(c), [term.args[0], term.args[1]].map(Item::Term)),
                        ref op => {
                            if let &Op::Apply(f) = op
                                && let Some(to) = place(f)
                            {
                                let args = term.args.clone();
                                let mut all = Vec::new();
                                let mut at = path;
                                while at != TOP {
                                    let (before, e) = paths[at as usize];
                                    all.push(e);
                                    at = before;
                                }
                                out.push(Call {
                                    term: t,
                                    from,
                                    to,
                                    args,
                                    path: all,
                                });
                            }
                            (None, [i, i])
                        }
                    }
                }
                Item::Expr(e) if !self.t.store.leaves.contains_key(&e) => {
                    let n = self.cx.node(e);
                    let (a, b, c) = (n.a, n.b, n.c);
                    let one = self.cx.wid(e) == 1;
                    match n.op {
                        OpCode::Select => {
                            let arms = [b, c].map(Item::Expr);
                            (Some(self.cx.handle(a)), arms)
                        }
                        OpCode::And | OpCode::Or if one => {
                            // One side matters only if the other does not decide: that is said
                            // of the side without applications, or of the first.
                            let open = |s: &mut Self, x: u32| -> Result<Expr, Error> {
                                let x = s.cx.handle(x);
                                if n.op == OpCode::And {
                                    Ok(x)
                                } else {
                                    s.cx.un(UnOp::Not, x)
                                }
                            };
                            let (first, second) = if has.contains(&code(Item::Expr(b))) {
                                (a, b)
                            } else {
                                (b, a)
                            };
                            paths.push((path, open(self, first)?));
                            stack.push((Item::Expr(first), path));
                            stack.push((Item::Expr(second), paths.len() as u32 - 1));
                            continue;
                        }
                        _ => (None, [i, i]),
                    }
                }
                Item::Expr(_) => (None, [i, i]),
            };
            match condition {
                Some(c) => {
                    stack.push((Item::Expr(c.index()), path));
                    for (arm, e) in arms.into_iter().zip([c, self.cx.un(UnOp::Not, c)?]) {
                        paths.push((path, e));
                        stack.push((arm, paths.len() as u32 - 1));
                    }
                }
                None => {
                    parts.clear();
                    parts_of(self.cx, self.t.store, i, &mut parts);
                    stack.extend(parts.iter().map(|&p| (p, path)));
                }
            }
        }
        for call in &mut out {
            let mut whole = std::mem::take(&mut call.path);
            while let Some(e) = whole.pop() {
                match self.conjunction(e)? {
                    Some((a, b)) => whole.extend([b, a]),
                    None if call.path.contains(&e) => {}
                    None => call.path.push(e),
                }
            }
        }
        Ok(Some(out))
    }

    /// The argument that is an integer less by a number in every one of these applications a
    /// function has of itself, with the greatest number it is above wherever there is one.
    pub(super) fn falls(&self, rule: &Rule, calls: &[Call]) -> Option<(usize, Rat)> {
        (0..rule.vars.len()).find_map(|p| {
            let v = rule.vars[p];
            let mut least: Option<Rat> = None;
            for call in calls {
                if !self.is_less(call.args[p], v) {
                    return None;
                }
                let above = call.path.iter().filter_map(|&e| self.above(e, v)).max()?;
                if least.as_ref().is_none_or(|l| above < *l) {
                    least = Some(above);
                }
            }
            least.map(|l| (p, l))
        })
    }

    /// A number that is not below zero where a comparison holds.
    fn left_by(&mut self, e: Expr) -> Option<Id> {
        let (atom, holds) = self.literal(e);
        let &Leaf::Atom(a) = self.t.store.leaves.get(&atom.index())? else {
            return None;
        };
        let Atom::Below { row, bound, .. } = &self.t.store.atoms[a as usize].0 else {
            return None;
        };
        let (row, bound) = (*row, bound.clone());
        let sign = if holds { Rat::MINUS_ONE } else { Rat::ONE };
        let terms: Vec<(Id, Rat)> = (self.t.store.rows[row as usize].terms.iter())
            .map(|(t, k)| (*t, k.mul(&sign)))
            .collect();
        let whole = terms
            .iter()
            .all(|(t, k)| self.t.store.sort(*t) == Sort::Int && k.is_int());
        let sort = if whole && bound.is_int() {
            Sort::Int
        } else {
            Sort::Real
        };
        let constant = bound.mul(&sign).neg();
        Some(self.t.store.sum(&terms, constant, sort))
    }

    /// The sides of a comparison of words, and whether signs count in it.
    fn compared(&mut self, e: Expr) -> Option<(Expr, Expr, bool)> {
        let (atom, holds) = self.literal(e);
        if self.t.store.leaves.contains_key(&atom.index()) {
            return None;
        }
        let n = self.cx.node(atom.index());
        let (a, b) = (self.cx.handle(n.a), self.cx.handle(n.b));
        let signed = matches!(n.op, OpCode::Slt | OpCode::Sle);
        let ordered = signed || matches!(n.op, OpCode::Ult | OpCode::Ule);
        ordered.then_some(if holds {
            (a, b, signed)
        } else {
            (b, a, signed)
        })
    }
}

/// The functions that give sizes of values, by the sort of these.
#[derive(Default)]
pub(super) struct Sizes(IdMap<Sort, u32>);

/// Questions about one group of rules.
struct Descent {
    /// What stands for the variables of each rule.
    names: Vec<Vec<(Id, Id)>>,
    calls: Vec<Call>,
}

impl Engine<'_, '_> {
    /// Whether these functions, which rest on each other or on themselves, exist: then how
    /// their recursion ends.
    pub(super) fn founded(&mut self, group: &[Rc<Rule>]) -> Result<Option<Vec<End>>, Stop> {
        let mut calls = Vec::new();
        for from in 0..group.len() {
            let Some(more) = self.terms_and_context().calls(group, from)? else {
                return Ok(None);
            };
            for call in more {
                if !self.leaves(group, &call)? {
                    calls.push(call);
                }
            }
        }
        self.budget.charge(calls.len() + 1)?;
        if calls.is_empty() {
            return Ok(Some(vec![End::default(); group.len()]));
        }
        if let [rule] = group
            && let Some(found) = self.terms_and_context().falls(rule, &calls)
        {
            let falls = Some(found);
            return Ok(Some(vec![End {
                returns: true,
                falls,
                beyond: None,
            }]));
        }
        if calls.len() > CALLS {
            return Ok(None);
        }
        let mut choices: Vec<Vec<Measure>> = Vec::with_capacity(group.len());
        for (k, rule) in group.iter().enumerate() {
            choices.push(self.measures(rule, k, &calls)?);
        }
        // Constants take the place of variables.
        let mut names = Vec::with_capacity(group.len());
        for rule in group {
            let mut pairs = Vec::with_capacity(rule.vars.len());
            for &v in &rule.vars {
                let sort = self.store.sort(v);
                pairs.push((v, self.store.witness(sort)));
            }
            names.push(pairs);
        }
        for call in &mut calls {
            let none = Definitions::default();
            let pairs = &names[call.from];
            let mut r = Rewriter::substitution(self.terms_and_context(), &none, None, pairs)?;
            call.term = r.term(call.term)?;
            for t in &mut call.args {
                *t = r.term(*t)?;
            }
            for e in &mut call.path {
                *e = r.expr(*e)?;
            }
        }
        let d = Descent { names, calls };
        let mut tuples: Vec<Vec<Measure>> = vec![Vec::new()];
        for list in &choices {
            let mut next = Vec::new();
            for tuple in &tuples {
                for &m in list {
                    let same = tuple.first().is_none_or(|&f| self.comparable(f, m));
                    if same && next.len() < TOGETHER {
                        let mut tuple = tuple.clone();
                        tuple.push(m);
                        next.push(tuple);
                    }
                }
            }
            tuples = next;
        }
        // The first that is no greater in any application and less in some settles these.
        let mut open: Vec<usize> = (0..d.calls.len()).collect();
        let mut simple = None;
        while !open.is_empty() {
            let mut found = None;
            'tuples: for tuple in &tuples {
                let mut level = Vec::new();
                for &i in &open {
                    match self.goes(&d, i, tuple)? {
                        Goes::Down => {}
                        Goes::Level => level.push(i),
                        Goes::Anywhere => continue 'tuples,
                    }
                }
                if level.len() < open.len() {
                    found = Some((tuple.clone(), level));
                    break;
                }
            }
            let Some((tuple, level)) = found else {
                // (That a function is the same for others, as `f(c, x, y) = f(c, y, x)` says, has a
                // solution as well, but is no way to find its values.)
                let [rule] = group else { return Ok(None) };
                if rule.is_partial() {
                    return Ok(None);
                }
                return Ok(self.ends(rule, &d, &choices[0])?.map(|end| vec![end]));
            };
            if open.len() == d.calls.len() && level.is_empty() {
                simple = Some(tuple);
            }
            open = level;
        }
        let end = End {
            returns: true,
            ..End::default()
        };
        let mut out = vec![end; group.len()];
        if let Some(tuple) = simple {
            for ((m, rule), end) in tuple.iter().zip(group).zip(&mut out) {
                end.falls = self.argument(*m, rule);
            }
        }
        Ok(Some(out))
    }

    /// Whether an application is always one that the rule of its function says nothing of. That
    /// is asked where a rule is about one value of an argument.
    fn leaves(&mut self, group: &[Rc<Rule>], call: &Call) -> Result<bool, Stop> {
        let rule = &group[call.to];
        if !rule.is_partial() {
            return Ok(false);
        }
        let mut hard = call.path.clone();
        hard.extend(self.when_for(rule, &call.args)?);
        let mut names = Vec::new();
        for &v in &group[call.from].vars {
            let sort = self.store.sort(v);
            names.push((v, self.store.witness(sort)));
        }
        let hard = self.with(&hard, &names)?;
        self.refutes(&hard, WORK)
    }

    /// How recursion ends that does so only where something is not below zero: from there it
    /// leads to no other place, and elsewhere the function may be the same everywhere.
    fn ends(&mut self, rule: &Rule, d: &Descent, choices: &[Measure]) -> Result<Option<End>, Stop> {
        // (What it is elsewhere would have to be known for the arguments of others.)
        let p = self.terms_and_context();
        let nested = d.calls.iter().any(|c| {
            (reach(&p, c.args.iter().map(|&a| Item::Term(a))).iter()).any(
                |i| matches!(i, Item::Term(t) if p.t.store.get(*t).op == Op::Apply(rule.function)),
            )
        });
        if nested {
            return Ok(None);
        }
        let mut numbers: Vec<Id> = Vec::new();
        for &v in &rule.vars {
            if self.store.sort(v) == Sort::Int {
                numbers.extend([v, self.store.scale(v, Rat::MINUS_ONE)]);
            }
        }
        for m in choices {
            if let Measure::Number(t) = *m {
                numbers.push(t);
            }
        }
        let names = &d.names[0];
        let result = self.store.functions[rule.function as usize].result;
        let none = Definitions::default();
        // The rule is about an application where its conditions hold for the arguments. What it
        // is otherwise is not up to the rule.
        let mut ruled: Vec<Expr> = Vec::with_capacity(d.calls.len());
        for call in &d.calls {
            let mut all = self.cx.bool(true)?;
            for e in self.when_for(rule, &call.args)? {
                all = self.cx.bin(BinOp::And, all, e)?;
            }
            ruled.push(all);
        }
        'numbers: for (i, &m) in numbers.iter().enumerate() {
            if numbers[..i].contains(&m) {
                continue;
            }
            let own =
                Rewriter::substitution(self.terms_and_context(), &none, None, names)?.term(m)?;
            // (Where an application is out of there, its value is the one for elsewhere.)
            let mut apart: Vec<(Id, Expr)> = Vec::with_capacity(d.calls.len());
            for call in &d.calls {
                let args: Vec<(Id, Id)> = (rule.vars.iter().copied())
                    .zip(call.args.iter().copied())
                    .collect();
                let new = Rewriter::substitution(self.terms_and_context(), &none, None, &args)?
                    .term(m)?;
                let step = [(own, Rat::ONE), (new, Rat::MINUS_ONE)];
                let step = self.store.sum(&step, Rat::ZERO, Sort::Real);
                let less = self.at_least(step, &Rat::ONE, false)?;
                let stays = self.at_least(new, &Rat::ZERO, false)?;
                let good = self.cx.bin(BinOp::And, less, stays)?;
                let mut hard = call.path.clone();
                hard.push(self.at_least(own, &Rat::ZERO, false)?);
                hard.push(self.cx.un(UnOp::Not, good)?);
                self.sizes(&[own, new], &mut hard)?;
                if !self.refutes(&hard, WORK)? {
                    continue 'numbers;
                }
                apart.push((call.term, stays));
            }
            // What is said of the function elsewhere.
            let mut hard = vec![self.at_most(own, &Rat::ZERO, true)?];
            let whole = {
                let mut r = Rewriter::substitution(self.terms_and_context(), &none, None, names)?;
                for &e in &rule.when {
                    hard.push(r.expr(e)?);
                }
                r.term(rule.value)?
            };
            let mut found = None;
            let mut values = self.simple_values(result)?;
            if let [call] = &d.calls[..] {
                values.extend(self.returning(whole, call.term, result)?);
            }
            for value in values {
                let mut pairs = Vec::with_capacity(apart.len());
                for (&(t, stays), &ruled) in apart.iter().zip(&ruled) {
                    let any = self.store.witness(result);
                    let known = self.store.choose(self.cx, ruled, value, any)?;
                    pairs.push((t, self.store.choose(self.cx, stays, any, known)?));
                }
                if self.solves(&hard, whole, &pairs, value)? {
                    found = Some(value);
                    break;
                }
            }
            if found.is_none() {
                // Any of these values rests on the next, so none may be up to something else.
                let mut all = ruled.clone();
                for &(_, stays) in &apart {
                    all.push(self.cx.un(UnOp::Not, stays)?);
                }
                if self.all_follow(&hard, &all)? {
                    found = self.upwards(rule, d, (m, own), whole, &hard)?;
                }
            }
            if let Some(value) = found {
                let inside = self.at_least(m, &Rat::ZERO, false)?;
                return Ok(Some(End {
                    returns: true,
                    falls: self.argument(Measure::Number(m), rule),
                    beyond: Some((inside, value)),
                }));
            }
        }
        Ok(None)
    }

    /// The conditions of a rule for some arguments.
    fn when_for(&mut self, rule: &Rule, args: &[Id]) -> Result<Vec<Expr>, Stop> {
        let args: Vec<(Id, Id)> = (rule.vars.iter().copied())
            .zip(args.iter().copied())
            .collect();
        self.with(&rule.when, &args)
    }

    /// Whether all of these follow from what holds.
    fn all_follow(&mut self, hard: &[Expr], these: &[Expr]) -> Result<bool, Stop> {
        let mut all = self.cx.bool(true)?;
        for &e in these {
            all = self.cx.bin(BinOp::And, all, e)?;
        }
        if self.cx.as_const(all)?.is_some_and(|v| !v.is_zero()) {
            return Ok(true);
        }
        let mut hard = hard.to_vec();
        hard.push(self.cx.un(UnOp::Not, all)?);
        self.refutes(&hard, WORK)
    }

    /// Whether a term is `value` with others in the place of applications, where these hold.
    fn solves(
        &mut self,
        hard: &[Expr],
        term: Id,
        pairs: &[(Id, Id)],
        value: Id,
    ) -> Result<bool, Stop> {
        let none = Definitions::default();
        let t = Rewriter::substitution(self.terms_and_context(), &none, None, pairs)?.term(term)?;
        let same = self.store.same(self.cx, t, value)?;
        let mut hard = hard.to_vec();
        hard.push(self.cx.un(UnOp::Not, same)?);
        self.refutes(&hard, WORK)
    }

    /// The value of a function that has no end this way, by one that goes the other way: if
    /// `f(x) = 3 - f(x - 1)`, then `f(x) = 3 - f(x + 1)`. Where that starts it may be anything.
    fn upwards(
        &mut self,
        rule: &Rule,
        d: &Descent,
        (m, own): (Id, Id),
        whole: Id,
        hard: &[Expr],
    ) -> Result<Option<Id>, Stop> {
        let result = self.store.functions[rule.function as usize].result;
        let Some(call) = d.calls.first() else {
            return Ok(None);
        };
        if !result.is_number() || d.calls.iter().any(|c| c.term != call.term) {
            return Ok(None);
        }
        // Each argument is its variable and a number, so there is a way back.
        let mut back: Vec<(Id, Id)> = Vec::with_capacity(rule.vars.len());
        for ((&v, &(_, name)), &a) in rule.vars.iter().zip(&d.names[0]).zip(&call.args) {
            if a == name {
                back.push((name, v));
                continue;
            }
            let (sum, more) = self.store.parts(a);
            let sort = self.store.sort(v);
            if !sort.is_number() || !matches!(&sum[..], [(x, k)] if *x == name && k.is_one()) {
                return Ok(None);
            }
            back.push((name, self.store.sum(&[(v, Rat::ONE)], more.neg(), sort)));
        }
        let value = self.store.witness(result);
        let Some(inner) = self.solved_for(whole, call.term, value)? else {
            return Ok(None);
        };
        if !self.solves(hard, whole, &[(call.term, inner)], value)? {
            return Ok(None);
        }
        let args: Vec<Id> = back.iter().map(|p| p.1).collect();
        let above = self.store.add(Op::Apply(rule.function), &args, result);
        back.push((value, above));
        let none = Definitions::default();
        let mut r = Rewriter::substitution(self.terms_and_context(), &none, None, &back)?;
        let (inner, before) = (r.term(inner)?, r.term(own)?);
        debug_assert!(before != m, "a way back that stays");
        let start = self.at_least(before, &Rat::ZERO, false)?;
        let any = self.store.number(Rat::ZERO, result);
        Ok(Some(self.store.choose(self.cx, start, any, inner)?))
    }

    /// What a part of sums and arms of conditionals has to be for the whole to have some value.
    fn solved_for(&mut self, whole: Id, part: Id, value: Id) -> Result<Option<Id>, Stop> {
        enum Step {
            Solve(Id, Id),
            /// Joins what the two arms ask for.
            Choose(Expr),
        }
        let sort = self.store.sort(part);
        let mut steps = vec![Step::Solve(whole, value)];
        let mut out: Vec<Id> = Vec::new();
        let mut arms = 0;
        while let Some(step) = steps.pop() {
            let (t, value) = match step {
                Step::Solve(t, value) => (t, value),
                Step::Choose(c) => {
                    let no = out.pop().expect("two arms");
                    let yes = out.pop().expect("two arms");
                    out.push(self.store.choose(self.cx, c, yes, no)?);
                    continue;
                }
            };
            if t == part {
                out.push(value);
                continue;
            }
            let term = self.store.get(t);
            if let Op::If(c) = term.op {
                let (yes, no) = (term.args[0], term.args[1]);
                arms += 1;
                if arms > CALLS {
                    return Ok(None);
                }
                steps.extend([
                    Step::Choose(c),
                    Step::Solve(no, value),
                    Step::Solve(yes, value),
                ]);
                continue;
            }
            let (terms, constant) = self.store.parts(t);
            let mut with = None;
            let mut rest: Vec<(Id, Rat)> = vec![(value, Rat::ONE)];
            for (x, k) in terms {
                let p = self.terms_and_context();
                if !reach(&p, [Item::Term(x)]).contains(&Item::Term(part)) {
                    rest.push((x, k.neg()));
                } else if x == t || with.replace((x, k)).is_some() {
                    return Ok(None);
                }
            }
            let Some((x, k)) = with else {
                // (That this arm does not count is seen later.)
                out.push(self.store.number(Rat::ZERO, sort));
                continue;
            };
            if sort == Sort::Int && !k.is_one() && !k.neg().is_one() {
                return Ok(None);
            }
            let by = k.recip();
            for r in &mut rest {
                r.1 = r.1.mul(&by);
            }
            let value = self.store.sum(&rest, constant.neg().mul(&by), sort);
            steps.push(Step::Solve(x, value));
        }
        Ok(out.pop())
    }

    /// The number that a sum with an application is if that is the same number.
    fn returning(&mut self, whole: Id, part: Id, sort: Sort) -> Result<Option<Id>, Stop> {
        if !sort.is_number() {
            return Ok(None);
        }
        let p = self.terms_and_context();
        for i in reach(&p, [Item::Term(whole)]) {
            let Item::Term(t) = i else { continue };
            let (terms, constant) = p.t.store.parts(t);
            if let [(x, k)] = &terms[..]
                && *x == part
                && !k.is_one()
            {
                let value = constant.div(&Rat::ONE.sub(k));
                if sort == Sort::Real || value.is_int() {
                    return Ok(Some(self.store.number(value, sort)));
                }
            }
        }
        Ok(None)
    }

    /// A few values of a sort, as terms.
    fn simple_values(&mut self, sort: Sort) -> Result<Vec<Id>, Stop> {
        Ok(match sort {
            Sort::Int | Sort::Real => [Rat::ZERO, Rat::ONE]
                .map(|k| self.store.number(k, sort))
                .into(),
            Sort::Bool => self.store.truths.into(),
            _ => {
                let none = &mut |_: &mut super::terms::Store, _, _| {
                    Err(Error::Unsupported("an element without a name".into()))
                };
                let v = super::model::default(self.sorts, sort)?;
                let t = self.terms_and_context().written(&v, sort, none);
                t.into_iter().collect()
            }
        })
    }

    /// The argument of a rule that a measure is, up to a number.
    fn argument(&self, m: Measure, rule: &Rule) -> Option<(usize, Rat)> {
        let Measure::Number(t) = m else { return None };
        let (sum, constant) = self.store.parts(t);
        let [(v, k)] = &sum[..] else { return None };
        let p = rule.vars.iter().position(|x| x == v)?;
        (self.store.sort(*v) == Sort::Int && k.is_one()).then(|| (p, constant.neg().sub(&Rat::ONE)))
    }

    fn comparable(&self, a: Measure, b: Measure) -> bool {
        match (a, b) {
            (Measure::Number(_), Measure::Number(_)) => true,
            (Measure::Word(x, o), Measure::Word(y, p)) => {
                o == p && self.store.sort(x) == self.store.sort(y)
            }
            _ => false,
        }
    }

    /// What may get less for one function, of its variables.
    fn measures(&mut self, rule: &Rule, k: usize, calls: &[Call]) -> Result<Vec<Measure>, Stop> {
        let mut out: Vec<Measure> = Vec::new();
        let mut sizes = Vec::new();
        for &v in &rule.vars {
            match self.store.sort(v) {
                Sort::Data(_) => sizes.push(self.size(v)),
                Sort::Text => {
                    let length = Op::Text(TextOp::Length);
                    out.push(Measure::Number(self.store.add(length, &[v], Sort::Int)));
                }
                _ => {}
            }
        }
        out.extend(sizes.iter().map(|&t| Measure::Number(t)));
        if sizes.len() > 1 {
            let all: Vec<(Id, Rat)> = sizes.iter().map(|&t| (t, Rat::ONE)).collect();
            out.push(Measure::Number(self.store.sum(&all, Rat::ZERO, Sort::Int)));
        }
        let mut sum: Vec<(Id, Rat)> = Vec::new();
        for &e in calls.iter().filter(|c| c.from == k).flat_map(|c| &c.path) {
            let left = self.terms_and_context().left_by(e);
            if let Some(t) = left
                && self.is_plain(t)
                && !out.contains(&Measure::Number(t))
            {
                out.push(Measure::Number(t));
                sum.push((t, Rat::ONE));
            }
            let words = self.terms_and_context().compared(e);
            if let Some((a, b, _)) = words {
                let left = self.cx.bin(BinOp::Sub, b, a)?;
                let t = self.store.word(left, Sort::Word(self.cx.width(left)?));
                if self.is_plain(t) {
                    let order = Order {
                        signed: false,
                        up: false,
                    };
                    out.push(Measure::Word(t, order));
                }
            }
        }
        if (2..=TRIED / 2).contains(&sum.len()) {
            out.push(Measure::Number(self.store.sum(&sum, Rat::ZERO, Sort::Real)));
        }
        for &v in &rule.vars {
            if let Sort::Word(_) = self.store.sort(v) {
                for (signed, up) in [(false, false), (true, false), (false, true), (true, true)] {
                    out.push(Measure::Word(v, Order { signed, up }));
                }
            }
        }
        let mut kept: Vec<Measure> = Vec::with_capacity(TRIED);
        for m in out {
            if kept.len() < TRIED && !kept.contains(&m) {
                kept.push(m);
            }
        }
        Ok(kept)
    }

    /// Whether a term has no application of a declared function, and no quantifier.
    fn is_plain(&mut self, t: Id) -> bool {
        let p = self.terms_and_context();
        !(reach(&p, [Item::Term(t)]).iter()).any(|i| match i {
            Item::Term(t) => match p.t.store.get(*t).op {
                Op::Apply(f) => p.t.store.functions[f as usize].declared,
                Op::Forall(_) => true,
                _ => false,
            },
            Item::Expr(_) => false,
        })
    }

    /// The size of a value of a datatype: how many constructors make it.
    fn size(&mut self, t: Id) -> Id {
        let sort = self.store.sort(t);
        let f = match self.recursion.sizes.0.get(&sort) {
            Some(&f) => f,
            None => {
                let f = self.store.function(Function {
                    name: "size".into(),
                    params: vec![sort],
                    result: Sort::Int,
                    declared: false,
                    given: false,
                });
                self.recursion.sizes.0.insert(sort, f);
                f
            }
        };
        self.store.add(Op::Apply(f), &[t], Sort::Int)
    }

    /// What is known of the sizes in these terms.
    fn sizes(&mut self, of: &[Id], out: &mut Vec<Expr>) -> Result<(), Stop> {
        let mut seen: IdSet<Id> = IdSet::default();
        let mut stack: Vec<Id> = Vec::new();
        for i in reach(&self.terms_and_context(), of.iter().map(|&t| Item::Term(t))) {
            if let Item::Term(t) = i
                && let Op::Apply(f) = self.store.get(t).op
                && self.recursion.sizes.0.values().any(|&g| g == f)
            {
                stack.push(self.store.get(t).args[0]);
            }
        }
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            self.budget.charge(1)?;
            let term = self.store.get(t).clone();
            let own = self.size(t);
            out.push(self.at_least(own, &Rat::ONE, false)?);
            // The size of a value by a constructor is one more than those of its parts.
            let (c, of) = match term.op {
                Op::Construct(c) => (c, t),
                Op::Field(c, _) => (c, term.args[0]),
                Op::If(c) => {
                    for (arm, holds) in [(term.args[0], true), (term.args[1], false)] {
                        let other = self.size(arm);
                        let same = self.store.same(self.cx, own, other)?;
                        let unless = if holds { self.cx.un(UnOp::Not, c)? } else { c };
                        out.push(self.cx.bin(BinOp::Or, unless, same)?);
                        stack.push(arm);
                    }
                    continue;
                }
                _ => continue,
            };
            let whole = self.size(of);
            let fields = self.sorts.constructors[c as usize].fields.len();
            let mut sum = Vec::with_capacity(fields);
            for i in 0..fields as u32 {
                let x = self.terms_and_context().field(c, i, of);
                if let Sort::Data(_) = self.store.sort(x) {
                    sum.push((self.size(x), Rat::ONE));
                    stack.push(x);
                }
            }
            stack.push(of);
            let sum = self.store.sum(&sum, Rat::ONE, Sort::Int);
            let same = self.store.same(self.cx, whole, sum)?;
            let is = self.terms_and_context().test(c, of)?;
            let not = self.cx.un(UnOp::Not, is)?;
            out.push(self.cx.bin(BinOp::Or, not, same)?);
        }
        Ok(())
    }

    /// How a measure goes on along an application.
    fn goes(&mut self, d: &Descent, call: usize, tuple: &[Measure]) -> Result<Goes, Stop> {
        let call = &d.calls[call];
        // What the measures are before and after.
        let mut at = [tuple[call.from], tuple[call.to]];
        let after: Vec<(Id, Id)> = (d.names[call.to].iter().map(|p| p.0))
            .zip(call.args.iter().copied())
            .collect();
        for (m, pairs) in at.iter_mut().zip([&d.names[call.from], &after]) {
            let none = Definitions::default();
            let mut r = Rewriter::substitution(self.terms_and_context(), &none, None, pairs)?;
            match m {
                Measure::Number(t) | Measure::Word(t, _) => *t = r.term(*t)?,
            }
        }
        let mut hard = call.path.clone();
        let (down, level) = match at {
            [Measure::Number(old), Measure::Number(new)] => {
                self.sizes(&[old, new], &mut hard)?;
                let sort = Sort::Real;
                let (a, b) = (self.store.real(old), self.store.real(new));
                let step = [(a, Rat::ONE), (b, Rat::MINUS_ONE)];
                let step = self.store.sum(&step, Rat::ZERO, sort);
                let less = self.at_least(step, &Rat::ONE, false)?;
                let above = self.at_least(old, &Rat::ZERO, false)?;
                let down = self.cx.bin(BinOp::And, less, above)?;
                (down, self.at_least(step, &Rat::ZERO, false)?)
            }
            [Measure::Word(old, order), Measure::Word(new, _)] => {
                let old = self.store.expr(self.cx, old)?;
                let new = self.store.expr(self.cx, new)?;
                let (a, b) = if order.up { (old, new) } else { (new, old) };
                let less = if order.signed { CmpOp::Slt } else { CmpOp::Ult };
                let down = self.cx.cmp(less, a, b)?;
                let greater = self.cx.cmp(less, b, a)?;
                (down, self.cx.un(UnOp::Not, greater)?)
            }
            _ => unreachable!("measures of one kind"),
        };
        for (claim, goes) in [(down, Goes::Down), (level, Goes::Level)] {
            hard.push(self.cx.un(UnOp::Not, claim)?);
            if self.refutes(&hard, WORK)? {
                return Ok(goes);
            }
            hard.pop();
        }
        Ok(Goes::Anywhere)
    }
}
