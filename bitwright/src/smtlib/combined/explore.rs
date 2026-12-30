//! Facts about recursive functions that a script does not state. Induction often fails for a
//! claim as long as others are not known: `x + y = y + x` rests on `x + 0 = x`. So small terms
//! are built from the functions a claim is about, and computed for some values of their
//! variables. Where two of them never differ, that they are equal is a conjecture. It counts
//! once induction proves it from the assertions. What follows from the others by rewriting
//! ([`Equations`]) is of no interest.

use super::engine::{Engine, Outcome};
use super::least::Descents;
use super::model::{Evaluator, Model, Value, nth};
use super::quantifier::reach;
use super::read::Parts;
use super::rules::Rule;
use super::simplify::Item;
use super::sorts::Sorts;
use super::terms::{Atom, Id, Leaf, Op, Sort, Store};
use super::trees::{Equations, Head, Symbol, System, Trees, VARIABLES, agree, without_implied};
use super::{Budget, Run, Stop};
use crate::hash::IdMap;
use crate::prove::Unknown;
use crate::{BinOp, Error, Expr, UnOp};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// How many values each term is computed for.
const TESTS: usize = 96;
/// The most that terms which are built may weigh.
const HEAVIEST: usize = 11;
/// What it weighs that a function has an argument it never gets from the assertions.
const FOREIGN: usize = 1;
/// Terms with different values.
const MOST: usize = 1 << 15;
/// Rules one application of a function may take.
const STEPS: usize = 256;
/// How often something has to happen in tests to be no accident.
const OFTEN: u32 = 6;
/// How deep values of datatypes are.
const DEPTH: u64 = 5;
/// Work for an attempt at a conjecture. All that need little come before those that need more.
const WORK: [u64; 4] = [1 << 14, 1 << 16, 1 << 18, 1 << 20];
/// How much lighter one is that gets the next of these at the same time.
const STEP: usize = 2;
/// Values tried for the constants of a claim.
const EXAMPLES: u64 = 500;
/// Constants that induction is tried on.
const TRIED: usize = 3;

/// Two terms that may be equal for all values of their variables.
struct Conjecture {
    sides: (u32, u32),
    weight: usize,
    /// How much was known when it was tried last, and what work that took.
    tried: Option<(usize, usize)>,
}

/// An equation that follows from the assertions.
struct Known {
    sides: (u32, u32),
    formula: Expr,
}

pub(super) struct Explorer {
    trees: Trees,
    /// The functions as their rules say.
    model: Model,
    /// A constant and a variable of a quantifier for each variable.
    names: Vec<[Id; 2]>,
    values: Vec<Value>,
    places: HashMap<Value, u32>,
    /// Applications to values.
    computed: HashMap<(u32, Box<[u32]>), Option<u32>>,
    /// The values of terms, by test.
    columns: IdMap<u32, Rc<[u32]>>,
    /// The first term with these values.
    classes: HashMap<(Sort, Rc<[u32]>), u32>,
    /// Those by weight.
    all: Vec<Vec<u32>>,
    /// Those that are true or false, with the tests they are true in.
    truths: Vec<(u32, u128)>,
    /// The next weight to build.
    next: usize,
    weights: IdMap<u32, usize>,
    /// Arguments that functions get where the assertions are unfolded: the symbol, the place
    /// and the symbol of the argument.
    usual: HashSet<(u32, usize, u32)>,
    /// Equations to rewrite with. These can be more than what there is to know.
    system: System,
    known: Vec<Known>,
    /// How many were found so far.
    pub(super) found: usize,
    /// How many of them the claim was last tried with.
    pub(super) tried: usize,
    open: Vec<Conjecture>,
    seen: HashSet<(u32, u32)>,
    /// The formulas everything rests on.
    axioms: Vec<Expr>,
    /// Those with constants, until examples were tried for these.
    claims: Vec<Expr>,
    /// Work for conjectures and for the claim.
    pub(super) spent: [u64; 2],
    descents: Descents,
    /// How many more kinds of attempts are worth it by now.
    levels: usize,
}

/// Numbers that look like chance, always the same.
struct Dice(u64);

impl Dice {
    fn below(&mut self, n: u64) -> u64 {
        const FACTOR: u64 = 0x5851_f42d_4c95_7f2d;
        self.0 = self.0.wrapping_mul(FACTOR).wrapping_add(1);
        (self.0 >> 33) % n
    }

    /// A value of a sort. Most of those of datatypes are as deep as asked.
    fn value(&mut self, sorts: &Sorts, sort: Sort, depth: u64) -> Option<Value> {
        const NUMBERS: [i64; 10] = [0, 0, 1, 1, 2, 3, 4, 5, -1, -2];
        const OTHERS: u64 = 4;
        let Sort::Data(d) = sort else {
            return match sort {
                Sort::Int => {
                    let k = NUMBERS[self.below(NUMBERS.len() as u64) as usize];
                    Some(Value::Number(k.into()))
                }
                _ => {
                    let n = sorts.count(sort).unwrap_or(OTHERS).min(OTHERS);
                    nth(sorts, sort, self.below(n))
                }
            };
        };
        let leads = |c: &u32| {
            let fields = &sorts.constructors[*c as usize].fields;
            fields.iter().any(|f| leads_to(sorts, f.1, sort))
        };
        let (deep, flat): (Vec<u32>, Vec<u32>) =
            sorts.data[d as usize].constructors.clone().partition(leads);
        let more = !deep.is_empty() && depth > 0 && self.below(5) > 0;
        let from = if more || flat.is_empty() {
            &deep
        } else {
            &flat
        };
        if depth == 0 && flat.is_empty() {
            return None;
        }
        let c = from[self.below(from.len() as u64) as usize];
        let fields = sorts.constructors[c as usize].fields.iter();
        let args: Option<Vec<Value>> = fields
            .map(|f| self.value(sorts, f.1, depth.saturating_sub(1)))
            .collect();
        Some(Value::data(c, args?))
    }
}

/// Whether values of one sort can be inside those of another.
fn leads_to(sorts: &Sorts, from: Sort, to: Sort) -> bool {
    let mut seen = vec![from];
    let mut i = 0;
    while let Some(&s) = seen.get(i) {
        i += 1;
        if s == to {
            return true;
        }
        let Sort::Data(d) = s else { continue };
        for c in sorts.data[d as usize].constructors.clone() {
            for f in &sorts.constructors[c as usize].fields {
                if !seen.contains(&f.1) {
                    seen.push(f.1);
                }
            }
        }
    }
    false
}

impl Explorer {
    /// Prepares for looking into the functions that formulas with constants are about, if any
    /// of these is given by recursion.
    pub(super) fn new(
        p: &mut Parts<'_>,
        hard: &[Expr],
        soft: &[Expr],
    ) -> Result<Option<Self>, Error> {
        let (mut axioms, mut roots) = (Vec::new(), soft.to_vec());
        for e in p.conjuncts(hard)? {
            let closed = p.constants(e)?.0.is_empty();
            if closed { &mut axioms } else { &mut roots }.push(e);
        }
        let descents = p.descents(&axioms)?;
        if roots.is_empty() || descents.is_empty() {
            return Ok(None);
        }
        let rules = Self::rules(p, &axioms)?;
        // The functions those formulas are about, and what these rest on.
        let mut functions: Vec<u32> = Vec::new();
        let mut stack: Vec<u32> = Vec::new();
        for i in reach(p, roots.iter().map(|e| Item::Expr(e.index()))) {
            let Item::Term(t) = i else { continue };
            match p.t.store.get(t).op {
                Op::Apply(f) => stack.push(f),
                Op::Forall(q) => stack.extend(&p.t.store.quantifiers[q as usize].functions),
                _ => {}
            }
        }
        while let Some(f) = stack.pop() {
            if let Some(rule) = rules.get(&f)
                && !functions.contains(&f)
            {
                functions.push(f);
                stack.extend(&*rule.uses);
            }
        }
        if functions.iter().all(|f| !descents.contains_key(f)) {
            return Ok(None);
        }
        functions.sort_unstable();
        let mut model = Model::default();
        let all: Vec<Rc<Rule>> = functions.iter().map(|f| Rc::clone(&rules[f])).collect();
        model.set_rules(&all);
        model.most = Some(STEPS);
        let mut out = Self {
            trees: Trees::default(),
            model,
            names: Vec::new(),
            values: Vec::new(),
            places: HashMap::new(),
            computed: HashMap::new(),
            columns: IdMap::default(),
            classes: HashMap::new(),
            all: Vec::new(),
            truths: Vec::new(),
            next: 1,
            weights: IdMap::default(),
            usual: HashSet::new(),
            system: System::new(),
            known: Vec::new(),
            found: 0,
            tried: 0,
            open: Vec::new(),
            seen: HashSet::new(),
            axioms,
            claims: roots.clone(),
            spent: [0; 2],
            descents,
            levels: 0,
        };
        if !out.symbols(p, &functions) {
            return Ok(None);
        }
        out.flows(p, &roots, &all);
        Ok(Some(out))
    }

    /// Small values for the constants of the claim that make all of it true, as equations, if
    /// some of those tried do. It is for a search to say what they are worth.
    pub(super) fn example(
        &mut self,
        p: &mut Parts<'_>,
        budget: &mut Budget<'_>,
    ) -> Result<Option<Vec<Expr>>, Stop> {
        let claims = std::mem::take(&mut self.claims);
        let mut constants = Vec::new();
        for &e in &claims {
            constants.extend(p.constants(e)?.0);
        }
        constants.sort_unstable();
        constants.dedup();
        // (A word is no constant of these theories.)
        let named = |&t: &Id| matches!(p.t.store.get(t).op, Op::Variable(_) | Op::Witness(_));
        if constants.is_empty() || !constants.iter().all(named) {
            return Ok(None);
        }
        let mut dice = Dice(11);
        for i in 0..EXAMPLES {
            let depth = i * DEPTH / EXAMPLES;
            let mut values = Vec::with_capacity(constants.len());
            for &t in &constants {
                let Some(v) = dice.value(p.t.sorts, p.t.store.sort(t), depth) else {
                    break;
                };
                self.model.suppose(t, v.clone());
                values.push(v);
            }
            if values.len() < constants.len() {
                continue;
            }
            let mut eval = Evaluator::new(p.cx, p.t.store, p.t.sorts, &self.model);
            let holds = |e: &Expr| eval.expr(*e).is_ok_and(|v| !v.is_zero());
            let all = claims.iter().all(holds);
            budget.charge(eval.size() + self.model.steps() + 1)?;
            if !all {
                continue;
            }
            let mut out = Vec::with_capacity(constants.len());
            for (&t, v) in constants.iter().zip(&values) {
                // (An element without a name can be any.)
                let none = &mut |_: &mut Store, _, _| Err(Error::Unsupported("no name".into()));
                if let Ok(v) = p.written(v, p.t.store.sort(t), none) {
                    out.push(p.t.store.same(p.cx, t, v)?);
                }
            }
            return Ok(Some(out));
        }
        Ok(None)
    }

    /// What the formulas say functions are.
    fn rules(p: &mut Parts<'_>, axioms: &[Expr]) -> Result<IdMap<u32, Rc<Rule>>, Error> {
        let mut found: IdMap<u32, Vec<Rc<Rule>>> = IdMap::default();
        for e in axioms {
            let Some(&Leaf::Atom(a)) = p.t.store.leaves.get(&e.index()) else {
                continue;
            };
            let Atom::Truth(t) = p.t.store.atoms[a as usize].0 else {
                continue;
            };
            if !matches!(p.t.store.get(t).op, Op::Forall(_)) {
                continue;
            }
            let c = p.closure(t)?;
            for (k, part) in (0..).zip(&c.parts) {
                for rule in p.rule(t, k, part)? {
                    found.entry(rule.function).or_default().push(rule);
                }
            }
        }
        let mut out = IdMap::default();
        for (f, mut rules) in found {
            // One that holds everywhere is enough.
            if let Some(i) = rules.iter().position(|r| r.when.is_empty()) {
                rules = vec![rules.swap_remove(i)];
            }
            out.insert(f, p.merged(&rules)?);
        }
        Ok(out)
    }

    /// Sets up the variables, constructors and functions of terms, and values for the first.
    fn symbols(&mut self, p: &mut Parts<'_>, functions: &[u32]) -> bool {
        let mut declared: Vec<Symbol> = Vec::with_capacity(functions.len());
        let mut sorts: Vec<Sort> = Vec::new();
        for &f in functions {
            let of = &p.t.store.functions[f as usize];
            for &s in of.params.iter().chain([&of.result]) {
                if !sorts.contains(&s) {
                    sorts.push(s);
                }
            }
            declared.push(Symbol {
                head: Head::Apply(f),
                args: of.params.as_slice().into(),
                sort: of.result,
            });
        }
        let counted = declared.iter().any(|f| f.sort == Sort::Int);
        let mut made: Vec<Symbol> = Vec::new();
        let mut i = 0;
        while let Some(&sort) = sorts.get(i) {
            i += 1;
            let Sort::Data(d) = sort else { continue };
            for c in p.t.sorts.data[d as usize].constructors.clone() {
                let fields = &p.t.sorts.constructors[c as usize].fields;
                let args: Box<[Sort]> = fields.iter().map(|f| f.1).collect();
                for &s in &args {
                    if !sorts.contains(&s) {
                        sorts.push(s);
                    }
                }
                let head = Head::Construct(c);
                made.push(Symbol { head, args, sort });
            }
        }
        let mut dice = Dice(7);
        let depths: Vec<u64> = (0..TESTS).map(|_| dice.below(DEPTH)).collect();
        for &sort in sorts.iter().filter(|&&s| s != Sort::Bool) {
            for _ in 0..VARIABLES {
                let mut column = Vec::with_capacity(TESTS);
                for &depth in &depths {
                    let Some(v) = dice.value(p.t.sorts, sort, depth) else {
                        return false;
                    };
                    column.push(self.place(v));
                }
                let head = Head::Variable(self.names.len() as u32);
                self.names
                    .push([p.t.store.witness(sort), p.t.store.bound(sort)]);
                let args = [].into();
                let symbol = self.trees.symbol(Symbol { head, args, sort });
                let t = self.trees.add(symbol, &[]);
                self.class(t, sort, column.into());
            }
        }
        if sorts.contains(&Sort::Bool) {
            let sort = Sort::Bool;
            for v in [true, false] {
                let (head, args) = (Head::Truth(v), [].into());
                made.push(Symbol { head, args, sort });
            }
            for (head, count) in [(Head::Not, 1), (Head::Or, 2)] {
                let args = vec![sort; count].into();
                made.push(Symbol { head, args, sort });
            }
            for &of in sorts.iter().filter(|&&s| s != sort) {
                let heads = [Some(Head::Same), (of == Sort::Int).then_some(Head::AtMost)];
                for head in heads.into_iter().flatten() {
                    let args = [of; 2].into();
                    made.push(Symbol { head, args, sort });
                }
            }
        }
        if counted {
            let sort = Sort::Int;
            for k in [0, 1] {
                let (head, args) = (Head::Number(k), [].into());
                made.push(Symbol { head, args, sort });
            }
            let (head, args) = (Head::Sum, [sort; 2].into());
            made.push(Symbol { head, args, sort });
        }
        for symbol in made.into_iter().chain(declared) {
            self.trees.symbol(symbol);
        }
        true
    }

    /// Finds out which arguments functions get in some formulas, and where rules are put in for
    /// what these say.
    fn flows(&mut self, p: &Parts<'_>, roots: &[Expr], rules: &[Rc<Rule>]) {
        let heads: Vec<Head> = self.trees.symbols.iter().map(|s| s.head).collect();
        let place = |head: Head| heads.iter().position(|&h| h == head).map(|i| i as u32);
        // The symbols a term can have at its root, and the variables it can be a part of.
        let ends = |t: Id| {
            let (mut out, mut vars) = (Vec::new(), Vec::new());
            let mut stack = vec![t];
            while let Some(t) = stack.pop() {
                let term = p.t.store.get(t);
                match &term.op {
                    Op::If(_) => stack.extend(&*term.args),
                    Op::Field(..) => stack.push(term.args[0]),
                    Op::Bound(_) => vars.push(t),
                    Op::Construct(c) => out.extend(place(Head::Construct(*c))),
                    Op::Apply(f) => out.extend(place(Head::Apply(*f))),
                    Op::Sum(..) => out.extend(place(Head::Sum)),
                    Op::Number(x) => out.extend(
                        [0, 1]
                            .into_iter()
                            .filter(|&k| *x == k.into())
                            .filter_map(|k| place(Head::Number(k))),
                    ),
                    _ => {}
                }
            }
            (out, vars)
        };
        // What the value of a function can have at its root, and where its arguments go.
        let mut values: IdMap<u32, Vec<u32>> = IdMap::default();
        let mut passed: HashMap<(u32, usize), Vec<(u32, usize)>> = HashMap::new();
        let mut from: Vec<(Vec<Id>, Option<&Rc<Rule>>)> = Vec::new();
        let within = |items: Vec<Item>| -> Vec<Id> {
            let term = |i: Item| match i {
                Item::Term(t) => Some(t),
                Item::Expr(_) => None,
            };
            items.into_iter().filter_map(term).collect()
        };
        let mut formulas: Vec<Item> = roots.iter().map(|e| Item::Expr(e.index())).collect();
        let mut i = 0;
        while let Some(&item) = formulas.get(i) {
            i += 1;
            let all = within(reach(p, [item]));
            for &t in &all {
                if let Op::Forall(q) = p.t.store.get(t).op {
                    let body = Item::Expr(p.t.store.quantifiers[q as usize].body.index());
                    if !formulas.contains(&body) {
                        formulas.push(body);
                    }
                }
            }
            from.push((all, None));
        }
        for rule in rules {
            let whole =
                (rule.when.iter().map(|e| Item::Expr(e.index()))).chain([Item::Term(rule.value)]);
            from.push((within(reach(p, whole)), Some(rule)));
            if let Some(f) = place(Head::Apply(rule.function)) {
                values.insert(f, ends(rule.value).0);
            }
        }
        let mut open: Vec<(u32, usize, u32)> = Vec::new();
        for (terms, rule) in &from {
            for &t in terms {
                let term = p.t.store.get(t);
                let symbol = match term.op {
                    Op::Apply(f) => place(Head::Apply(f)),
                    Op::Construct(c) => place(Head::Construct(c)),
                    Op::Sum(..) => place(Head::Sum),
                    _ => None,
                };
                let Some(symbol) = symbol else { continue };
                let sum = matches!(term.op, Op::Sum(..));
                for (i, &a) in term.args.iter().enumerate() {
                    let (heads, vars) = ends(a);
                    for at in if sum { 0..2 } else { i..i + 1 } {
                        open.extend(heads.iter().map(|&h| (symbol, at, h)));
                        for v in &vars {
                            if let Some(rule) = rule
                                && let Some(k) = rule.vars.iter().position(|x| x == v)
                                && let Some(f) = place(Head::Apply(rule.function))
                            {
                                passed.entry((f, k)).or_default().push((symbol, at));
                            }
                        }
                    }
                }
            }
        }
        while let Some(new @ (f, i, h)) = open.pop() {
            if self.usual.insert(new) {
                let inner = values.get(&h).into_iter().flatten();
                open.extend(inner.map(|&h| (f, i, h)));
                let on = passed.get(&(f, i)).into_iter().flatten();
                open.extend(on.map(|&(g, k)| (g, k, h)));
            }
        }
    }

    /// The first terms of this weight.
    fn with_weight(&mut self, weight: usize) -> &mut Vec<u32> {
        if self.all.len() <= weight {
            self.all.resize_with(weight + 1, Vec::new);
        }
        &mut self.all[weight]
    }

    /// Whether a function never gets such an argument there.
    fn is_foreign(&self, symbol: u32, place: usize, arg: u32) -> bool {
        let inner = self.trees.get(arg).0;
        let anywhere = matches!(
            self.trees.symbols[inner as usize].head,
            Head::Variable(_) | Head::Construct(_) | Head::Truth(_) | Head::Same | Head::AtMost
        );
        let of = self.trees.symbols[symbol as usize].head;
        !anywhere
            && !matches!(of, Head::Not | Head::Or | Head::Same | Head::AtMost)
            && !self.usual.contains(&(symbol, place, inner))
    }

    /// The symbols of a term, with more for arguments that functions never get.
    fn weight(&mut self, t: u32) -> usize {
        if let Some(&w) = self.weights.get(&t) {
            return w;
        }
        for t in self.trees.below([t]) {
            if self.weights.contains_key(&t) {
                continue;
            }
            let (symbol, args) = self.trees.get(t);
            let of = |(i, a): (usize, &u32)| {
                let foreign = self.is_foreign(symbol, i, *a);
                self.weights[a] + if foreign { FOREIGN } else { 0 }
            };
            let w = 1 + args.iter().enumerate().map(of).sum::<usize>();
            self.weights.insert(t, w);
        }
        self.weights[&t]
    }

    fn place(&mut self, v: Value) -> u32 {
        let next = self.values.len() as u32;
        let at = *self.places.entry(v.clone()).or_insert(next);
        if at == next {
            self.values.push(v);
        }
        at
    }

    /// Whether nothing is left to find.
    pub(super) fn is_done(&self) -> bool {
        self.levels >= WORK.len()
    }

    fn is_built(&self) -> bool {
        self.next > HEAVIEST || self.classes.len() >= MOST
    }

    /// Whether it is time to look at the claim again.
    pub(super) fn is_ready(&self) -> bool {
        self.tried < self.found && (self.spent[1] <= self.spent[0] / 2 || self.is_done())
    }

    /// What was found, for another look at the claim.
    pub(super) fn known(&mut self) -> Vec<Expr> {
        self.tried = self.found;
        self.known.iter().map(|k| k.formula).collect()
    }

    /// Goes on until there is something new to know, or nothing left to find.
    pub(super) fn go_on(&mut self, p: &mut Parts<'_>, run: &mut Run<'_, '_>) -> Result<(), Stop> {
        let before = self.found;
        loop {
            self.prove(p, run)?;
            if self.found > before || self.is_done() {
                return Ok(());
            }
            if self.is_built() {
                self.levels += 1;
            } else {
                self.build(p, run.budget)?;
            }
        }
    }

    /// Builds the terms of the next weight.
    fn build(&mut self, p: &mut Parts<'_>, budget: &mut Budget<'_>) -> Result<(), Stop> {
        let size = self.next;
        for symbol in 0..self.trees.symbols.len() as u32 {
            let Symbol { head, args, .. } = &self.trees.symbols[symbol as usize];
            let args = args.clone();
            match head {
                // (Conditions are only put together where one follows from another.)
                Head::Not | Head::Or => continue,
                Head::Same | Head::AtMost => {
                    if size == args.len() + 1 {
                        let of = self.trees.symbols.iter().position(|s| s.sort == args[0]);
                        let first = of.expect("a variable") as u32;
                        let [a, b] = [first, first + 1].map(|v| self.trees.add(v, &[]));
                        let t = self.trees.add(symbol, &[a, b]);
                        self.compute(p, t, budget)?;
                    }
                    continue;
                }
                _ => {}
            }
            if args.is_empty() {
                if size == 1 {
                    let t = self.trees.add(symbol, &[]);
                    self.compute(p, t, budget)?;
                }
                continue;
            }
            if args.len() >= size {
                continue;
            }
            // The weights of the arguments.
            let mut sizes = vec![1; args.len()];
            loop {
                let rest = size - 1 - sizes[1..].iter().sum::<usize>();
                sizes[0] = rest;
                self.applications(p, symbol, &args, &sizes, budget)?;
                // The next way to share them, if there is one.
                let mut free = rest - 1;
                let Some(i) = (1..sizes.len()).find(|&i| {
                    let more = free > 0;
                    if !more {
                        free += sizes[i] - 1;
                        sizes[i] = 1;
                    }
                    more
                }) else {
                    break;
                };
                sizes[i] += 1;
            }
        }
        self.next += 1;
        Ok(())
    }

    /// Applies a symbol to all terms of some weights in its places.
    fn applications(
        &mut self,
        p: &mut Parts<'_>,
        symbol: u32,
        args: &[Sort],
        sizes: &[usize],
        budget: &mut Budget<'_>,
    ) -> Result<(), Stop> {
        let of = |(i, s): (usize, &Sort)| -> Vec<u32> {
            let with = |weight: Option<usize>| {
                let all = weight.and_then(|w| self.all.get(w));
                all.into_iter().flatten().copied()
            };
            let usual = with(Some(sizes[i])).filter(|&t| !self.is_foreign(symbol, i, t));
            let foreign = with(sizes[i].checked_sub(FOREIGN));
            let foreign = foreign.filter(|&t| self.is_foreign(symbol, i, t));
            let all = usual.chain(foreign);
            all.filter(|&t| self.trees.sort(t) == *s).collect()
        };
        let pools: Vec<Vec<u32>> = args.iter().enumerate().map(of).collect();
        if pools.iter().any(Vec::is_empty) {
            return Ok(());
        }
        let mut at = vec![0; pools.len()];
        loop {
            if self.classes.len() >= MOST {
                return Ok(());
            }
            let args: Vec<u32> = pools.iter().zip(&at).map(|(p, &i)| p[i]).collect();
            let t = self.trees.add(symbol, &args);
            budget.charge(1)?;
            let n = self.system.normal(&mut self.trees, t, budget)?;
            if n == t {
                self.compute(p, t, budget)?;
            } else if self.trees.is_greater(t, n) {
                self.system.add(&mut self.trees, (t, n), budget)?;
            }
            let next = at.iter_mut().zip(&pools).rev().any(|(i, pool)| {
                *i += 1;
                let more = *i < pool.len();
                if !more {
                    *i = 0;
                }
                more
            });
            if !next {
                return Ok(());
            }
        }
    }

    /// Computes a term for all tests, and compares it with the others.
    fn compute(&mut self, p: &mut Parts<'_>, t: u32, budget: &mut Budget<'_>) -> Result<(), Stop> {
        if self.columns.contains_key(&t) {
            return Ok(());
        }
        budget.charge(TESTS)?;
        let (symbol, args) = self.trees.get(t);
        let args: Vec<Rc<[u32]>> = args.iter().map(|a| Rc::clone(&self.columns[a])).collect();
        let mut column = Vec::with_capacity(TESTS);
        for test in 0..TESTS {
            let key: Box<[u32]> = args.iter().map(|c| c[test]).collect();
            let v = match self.computed.get(&(symbol, key.clone())) {
                Some(&v) => v,
                None => {
                    let v = self.apply(p, symbol, &key);
                    budget.charge(self.model.steps() + 1)?;
                    let v = v.map(|v| self.place(v));
                    self.computed.insert((symbol, key), v);
                    v
                }
            };
            // (What takes too long to compute is of no use.)
            let Some(v) = v else { return Ok(()) };
            column.push(v);
        }
        let sort = self.trees.sort(t);
        let column: Rc<[u32]> = column.into();
        if let Some(r) = self.class(t, sort, Rc::clone(&column)) {
            self.conjecture((t, r));
        } else if sort == Sort::Bool {
            self.implications(t, &column, budget)?;
        }
        Ok(())
    }

    fn conjecture(&mut self, sides: (u32, u32)) {
        let sides = self.trees.renamed(sides);
        if self.seen.insert(sides) {
            let weight = self.weight(sides.0) + self.weight(sides.1);
            self.open.push(Conjecture {
                sides,
                weight,
                tried: None,
            });
        }
    }

    /// Compares when a condition holds with when others do.
    fn implications(
        &mut self,
        t: u32,
        column: &[u32],
        budget: &mut Budget<'_>,
    ) -> Result<(), Stop> {
        let bit =
            |(i, &v): (usize, &u32)| u128::from(self.values[v as usize] == Value::truth(true)) << i;
        let mask = column.iter().enumerate().map(bit).fold(0, |a, b| a | b);
        const ALL: u128 = (1 << TESTS) - 1;
        let often = |m: u128| m.count_ones() >= OFTEN;
        if !often(mask) || !often(ALL & !mask) {
            return Ok(());
        }
        let own = self.trees.variables(t);
        budget.charge(self.truths.len())?;
        let symbol = |head: Head| {
            let place = self.trees.symbols.iter().position(|s| s.head == head);
            place.expect("a symbol of conditions") as u32
        };
        let [not, or, yes] = [Head::Not, Head::Or, Head::Truth(true)].map(symbol);
        for i in 0..self.truths.len() {
            let (u, other) = self.truths[i];
            // One of two conditions holds, or fails, in each test.
            let ways = [(false, false), (false, true), (true, false), (true, true)];
            let holds = |&(x, y): &(bool, bool)| {
                let a = if x { ALL & !mask } else { mask };
                let b = if y { ALL & !other } else { other };
                a | b == ALL
            };
            let Some(&(x, y)) = ways.iter().find(|w| holds(w)) else {
                continue;
            };
            let others = self.trees.variables(u);
            let within = |a: &[u32], b: &[u32]| a.iter().all(|v| b.contains(v));
            if !within(&own, &others) && !within(&others, &own) {
                continue;
            }
            let [a, b] = [(t, x), (u, y)].map(|(t, negated)| {
                if negated {
                    self.trees.add(not, &[t])
                } else {
                    t
                }
            });
            let either = self.trees.add(or, &[a.min(b), a.max(b)]);
            let yes = self.trees.add(yes, &[]);
            self.conjecture((either, yes));
        }
        self.truths.push((t, mask));
        Ok(())
    }

    /// Notes the values of a term. If another one has them already, that is returned.
    fn class(&mut self, t: u32, sort: Sort, column: Rc<[u32]>) -> Option<u32> {
        let weight = self.weight(t);
        self.columns.insert(t, Rc::clone(&column));
        let first = *self.classes.entry((sort, column)).or_insert(t);
        if first != t {
            return Some(first);
        }
        self.with_weight(weight).push(t);
        None
    }

    fn apply(&self, p: &Parts<'_>, symbol: u32, args: &[u32]) -> Option<Value> {
        let values = args.iter().map(|&a| self.values[a as usize].clone());
        match self.trees.symbols[symbol as usize].head {
            Head::Variable(_) | Head::Not | Head::Or => None,
            Head::Truth(v) => Some(Value::truth(v)),
            Head::Number(k) => Some(Value::Number(k.into())),
            Head::Construct(c) => Some(Value::data(c, values.collect())),
            Head::Sum => {
                let [a, b] = [0, 1].map(|i| self.values[args[i] as usize].number());
                Some(Value::Number(a?.add(b?)))
            }
            Head::Same => Some(Value::truth(args[0] == args[1])),
            Head::AtMost => {
                let [a, b] = [0, 1].map(|i| self.values[args[i] as usize].number());
                Some(Value::truth(a? <= b?))
            }
            Head::Apply(f) => Evaluator::new(p.cx, p.t.store, p.t.sorts, &self.model)
                .by_rule(f, values.collect())
                .ok(),
        }
    }

    /// Looks for a proof of one of the conjectures there are, with all that is known.
    fn prove(&mut self, p: &mut Parts<'_>, run: &mut Run<'_, '_>) -> Result<(), Stop> {
        let mut level = 0;
        let order = self.order(run.budget)?;
        let most = 2 * self.next + STEP * self.levels;
        while level < WORK.len() {
            let now = (self.found, level);
            // What was tried before may need more than one thing that is new by now.
            let light = |i: &&usize| self.open[**i].weight + STEP * level <= most;
            let new = |i: &&usize| self.open[**i].tried.is_none();
            let again = |i: &&usize| {
                let tried = self.open[**i].tried;
                tried.is_none_or(|(found, level)| found < now.0 || level < now.1)
            };
            let next = (order.iter().filter(light).find(new))
                .or_else(|| order.iter().filter(light).find(again))
                .copied();
            let Some(i) = next else {
                level += 1;
                continue;
            };
            let sides = self.open[i].sides;
            let holds = self.attempt(p, sides, WORK[level], run)?;
            self.open[i].tried = Some(now);
            if holds {
                self.open.swap_remove(i);
                return self.learn(p, sides, run.budget);
            }
        }
        Ok(())
    }

    /// Conjectures in the order of their weight, those last that others would imply. What is
    /// implied by now goes, and nothing else is tried that is a case of another one.
    fn order(&mut self, budget: &mut Budget<'_>) -> Result<Vec<usize>, Stop> {
        let mut i = 0;
        while let Some(c) = self.open.get(i) {
            let sides = c.sides;
            if agree(&mut self.trees, &mut self.system.equations, sides, budget)? {
                self.open.swap_remove(i);
                self.system.add(&mut self.trees, sides, budget)?;
            } else {
                i += 1;
            }
        }
        let mut open = std::mem::take(&mut self.open);
        open.sort_by_cached_key(|c| {
            let (a, b) = c.sides;
            let variables = self.trees.variables(a).len();
            (c.weight, std::cmp::Reverse(variables), a, b)
        });
        self.open = open;
        let mut supposed = Equations::default();
        for &r in &self.system.rules {
            supposed.add(&self.trees, r);
        }
        let (mut first, mut last): (Vec<usize>, Vec<usize>) = (Vec::new(), Vec::new());
        for i in 0..self.open.len() {
            let sides = self.open[i].sides;
            let case = |&k: &usize| self.trees.is_instance(sides, self.open[k].sides);
            if first.iter().any(case) {
                continue;
            }
            if agree(&mut self.trees, &mut supposed, sides, budget)? {
                last.push(i);
            } else {
                first.push(i);
                supposed.add(&self.trees, sides);
            }
        }
        first.extend(last);
        Ok(first)
    }

    /// Adds what was proven, and drops what it says better.
    fn learn(
        &mut self,
        p: &mut Parts<'_>,
        sides: (u32, u32),
        budget: &mut Budget<'_>,
    ) -> Result<(), Stop> {
        self.found += 1;
        let vars: Vec<Id> = self.names.iter().map(|n| n[1]).collect();
        let body = self.equation(p, sides, 1)?;
        let formula = p.forall(&vars, body, Vec::new())?;
        self.known.push(Known { sides, formula });
        without_implied(
            &mut self.trees,
            &mut self.known,
            Equations::default,
            |k| k.sides,
            budget,
        )?;
        self.system.add(&mut self.trees, sides, budget)?;
        // Terms that can be written shorter by now leave their place to that.
        for weight in 0..self.all.len() {
            let mut kept = Vec::with_capacity(self.all[weight].len());
            for t in std::mem::take(&mut self.all[weight]) {
                let n = self.system.normal(&mut self.trees, t, budget)?;
                if n == t {
                    kept.push(t);
                } else {
                    let column = Rc::clone(&self.columns[&t]);
                    let class = (self.trees.sort(t), Rc::clone(&column));
                    if self.classes.get(&class) == Some(&t) {
                        self.classes.insert(class, n);
                        self.columns.insert(n, column);
                        let place = self.weight(n);
                        if place == weight {
                            kept.push(n);
                        } else {
                            self.with_weight(place).push(n);
                        }
                    }
                }
            }
            self.all[weight] = kept;
        }
        Ok(())
    }

    /// That two terms are equal, of constants or of variables of a quantifier.
    fn equation(&self, p: &mut Parts<'_>, (a, b): (u32, u32), names: usize) -> Result<Expr, Error> {
        let built = self.terms(p, [a, b], names)?;
        p.t.store.same(p.cx, built[&a], built[&b])
    }

    /// The terms of trees and all their parts.
    fn terms(
        &self,
        p: &mut Parts<'_>,
        roots: impl IntoIterator<Item = u32>,
        names: usize,
    ) -> Result<IdMap<u32, Id>, Error> {
        let mut built: IdMap<u32, Id> = IdMap::default();
        for t in self.trees.below(roots) {
            let (symbol, args) = self.trees.get(t);
            let args: Vec<Id> = args.iter().map(|a| built[a]).collect();
            let symbol = &self.trees.symbols[symbol as usize];
            let store = &mut *p.t.store;
            let id = match symbol.head {
                Head::Variable(i) => self.names[i as usize][names],
                Head::Truth(v) => store.truths[usize::from(!v)],
                Head::Not => {
                    let e = store.expr(p.cx, args[0])?;
                    store.word(p.cx.un(UnOp::Not, e)?, Sort::Bool)
                }
                Head::Same => {
                    let e = store.same(p.cx, args[0], args[1])?;
                    store.word(e, Sort::Bool)
                }
                Head::AtMost => {
                    let e = store.compare(p.cx, args[0], args[1], false)?;
                    store.word(e, Sort::Bool)
                }
                Head::Or => {
                    let (a, b) = (store.expr(p.cx, args[0])?, store.expr(p.cx, args[1])?);
                    store.word(p.cx.bin(BinOp::Or, a, b)?, Sort::Bool)
                }
                Head::Number(k) => store.number(k.into(), symbol.sort),
                Head::Sum => {
                    let one = super::big::Rat::ONE;
                    let items = [(args[0], one.clone()), (args[1], one)];
                    store.sum(&items, super::big::Rat::ZERO, symbol.sort)
                }
                Head::Construct(c) => store.add(Op::Construct(c), &args, symbol.sort),
                Head::Apply(f) => store.add(Op::Apply(f), &args, symbol.sort),
            };
            built.insert(t, id);
        }
        Ok(built)
    }

    /// Whether induction proves that two terms are equal.
    fn attempt(
        &self,
        p: &mut Parts<'_>,
        sides: (u32, u32),
        work: u64,
        run: &mut Run<'_, '_>,
    ) -> Result<bool, Stop> {
        let same = self.equation(p, sides, 0)?;
        let fails = p.cx.un(UnOp::Not, same)?;
        if let Some(v) = p.cx.as_const(fails)? {
            return Ok(v.is_zero());
        }
        let constants = p.constants(fails)?.0;
        let mut ways: Vec<Vec<Expr>> = Vec::new();
        for (x, least) in p.inductive([fails].into_iter(), &self.descents) {
            let more = p.hypotheses(x, &constants, &[fails], &least)?;
            if !more.is_empty() && ways.len() < TRIED {
                ways.push(more);
            }
        }
        if ways.is_empty() {
            ways.push(Vec::new());
        }
        for more in ways {
            let hard: Vec<Expr> = (self.axioms.iter().copied())
                .chain(self.known.iter().map(|k| k.formula))
                .chain([fails])
                .chain(more)
                .collect();
            let own = Budget::new(run.budget.left().min(work), run.budget.deadline);
            let mut engine = Engine::new(p.cx, p.t.store, p.t.sorts, &[], own, *run.limits);
            engine.instances.closures = std::mem::take(run.closures);
            #[cfg(test)]
            let audit = super::audit::pause();
            let outcome = engine.solve(&hard, &[]);
            #[cfg(test)]
            super::audit::resume(audit);
            *run.closures = std::mem::take(&mut engine.instances.closures);
            let used = engine.budget.used;
            run.limits.1 = engine.limits.1;
            run.budget.charge(used as usize)?;
            match outcome {
                Ok(Outcome::Unsat(_)) => return Ok(true),
                Err(Stop(Unknown::Deadline)) => return Err(Stop(Unknown::Deadline)),
                _ => {}
            }
        }
        Ok(false)
    }
}
