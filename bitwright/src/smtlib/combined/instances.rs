//! What the search learns of quantified formulas: witnesses for those that fail, and for those
//! that hold instances the assignment at hand does not satisfy already.

use super::Stop;
use super::arrays::Shapes;
use super::engine::{Engine, Lemma, Relevant, Round};
use super::model::Model;
use super::quantifier::Closure;
use super::read::{Parts, Terms};
use super::terms::{Id, Op, Sort};
use super::world::{Match, NO, OPEN, Source, World, YES};
use crate::UnOp;
use crate::hash::{IdBuild, IdMap};
use crate::prove::sat::Lit;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// Instances added in one round if none of them is false now.
const BATCH: usize = 256;
/// Instances added in one round that are false now.
const FALSE: usize = 256;
/// Matches of one trigger looked at in one round.
const MATCHES: usize = 1 << 14;
/// Choices of terms for the variables of one clause tried where no trigger finds any.
const TUPLES: usize = 1 << 10;

/// Instances of terms this many instances led to do not wait.
const LEVEL: u32 = 6;
/// How many times as long proofs in a model may take where nothing else is left to do.
const LONGER: u64 = 8;

/// Quantified formulas as they are used.
pub(super) type Closures = IdMap<Id, Rc<Closure>>;

/// What is known of quantified formulas so far.
pub(super) struct Instances {
    pub(super) closures: Closures,
    /// The witnesses of those that fail.
    pub(super) witnesses: IdMap<Id, Box<[Id]>>,
    /// Instances added: formula, clause and terms.
    done: HashSet<(Id, u32, Box<[Id]>), IdBuild>,
    /// How many instances in a row led to a term. Those without an entry are of the script.
    ages: IdMap<Id, u32>,
    /// A term for sorts that have no other.
    defaults: HashMap<Sort, Id, IdBuild>,
    /// Instances of older terms wait until nothing else is left.
    level: u32,
    /// Work a proof of one clause in a model may take, and whether one has stopped there.
    pub(super) work: u64,
    pub(super) stopped: bool,
}

impl Instances {
    pub(super) fn is_empty(&self) -> bool {
        self.done.is_empty()
    }
}

impl Default for Instances {
    fn default() -> Self {
        Self {
            closures: IdMap::default(),
            witnesses: IdMap::default(),
            done: HashSet::default(),
            ages: IdMap::default(),
            defaults: HashMap::default(),
            level: LEVEL,
            work: super::counterexample::WORK,
            stopped: false,
        }
    }
}

/// An instance that could be added.
struct Candidate {
    formula: Id,
    clause: u32,
    terms: Box<[Source]>,
    age: u32,
    /// Lower ones first.
    cost: (u32, usize),
    /// Among those of its formula with the same first cost.
    place: usize,
}

impl Engine<'_, '_> {
    pub(super) fn terms_and_context(&mut self) -> Parts<'_> {
        Parts {
            cx: self.cx,
            t: Terms {
                store: self.store,
                sorts: self.sorts,
            },
        }
    }

    /// The quantified formulas the assignment rests on, with their truth and its literal.
    pub(super) fn quantified(&self, relevant: &Relevant) -> Vec<(Id, bool, Lit)> {
        let mut out = Vec::new();
        for &t in &relevant.terms {
            if matches!(self.store.get(t).op, Op::Forall(_))
                && let Some(e) = self.store.known_expr(t)
                && let Some(l) = self.known_literal(e.index())
                && let Some(v) = self.value(l)
            {
                out.push((t, v, if v { l } else { !l }));
            }
        }
        out
    }

    pub(super) fn closure(&mut self, t: Id) -> Result<Rc<Closure>, Stop> {
        if let Some(c) = self.instances.closures.get(&t) {
            return Ok(Rc::clone(c));
        }
        let c = Rc::new(self.terms_and_context().closure(t)?);
        self.budget
            .charge(c.parts.iter().map(|p| p.nodes.len()).sum())?;
        self.instances.closures.insert(t, Rc::clone(&c));
        Ok(c)
    }

    pub(super) fn age(&self, t: Id) -> u32 {
        self.instances.ages.get(&t).copied().unwrap_or(0)
    }

    /// Notes the age of all terms from `first` on.
    fn set_ages(&mut self, first: Id, age: u32) {
        if age > 0 {
            let new = first..self.store.terms.len() as Id;
            self.instances.ages.extend(new.map(|t| (t, age)));
        }
    }

    /// A term that others made is as old as they are.
    pub(super) fn inherit_age(&mut self, t: Id) {
        if self.instances.ages.is_empty() || self.instances.ages.contains_key(&t) {
            return;
        }
        let args = self.store.get(t).args.iter();
        let age = args.map(|&a| self.age(a)).max().unwrap_or(0);
        if age > 0 {
            self.instances.ages.insert(t, age);
        }
    }

    /// Adds witnesses and instances. `settled` says that the other theories have no more to
    /// ask about the assignment.
    pub(super) fn quantify(
        &mut self,
        relevant: &Relevant,
        shapes: &Shapes,
        settled: bool,
        round: &mut Round,
    ) -> Result<(), Stop> {
        let all = self.quantified(relevant);
        for &(t, holds, _) in &all {
            if !holds && !self.instances.witnesses.contains_key(&t) {
                self.witness(t, round)?;
            }
        }
        let held: Vec<(Id, Lit)> = (all.into_iter())
            .filter_map(|(t, holds, l)| holds.then_some((t, l)))
            .collect();
        // (Where functions are given by rules, instances come from models only.)
        if !round.is_empty() || held.is_empty() || self.way.ruled {
            return Ok(());
        }
        let every = self.way.every.then(|| self.everything(relevant));
        let mut world = self.world(every.as_ref().unwrap_or(relevant), shapes);
        self.budget.charge(relevant.terms.len())?;
        let mut found = Vec::new();
        for &(t, _) in &held {
            self.matches(t, &mut world, &mut found)?;
        }
        let level = self.instances.level;
        found.retain(|c| c.cost.0 <= level + 1);
        self.select(found, &held, round)?;
        if round.is_empty() && settled {
            let mut found = Vec::new();
            for &(t, _) in &held {
                self.tuples(t, &mut world, &mut found)?;
            }
            found.retain(|c| c.cost.0 == 0);
            self.select(found, &held, round)?;
        }
        Ok(())
    }

    /// All terms, not only those the assignment rests on.
    fn everything(&self, relevant: &Relevant) -> Relevant {
        let known = self.terms.iter().copied();
        Relevant {
            terms: known.filter(|&t| t != super::graph::NONE).collect(),
            atoms: relevant.atoms.clone(),
        }
    }

    /// Adds the best of the instances found.
    fn select(
        &mut self,
        mut found: Vec<Candidate>,
        held: &[(Id, Lit)],
        round: &mut Round,
    ) -> Result<(), Stop> {
        // Each formula has its turn before any has the next.
        found.sort_by_key(|c: &Candidate| (c.cost.0, c.formula, c.cost.1));
        let mut place = 0;
        for i in 0..found.len() {
            let same =
                |a: &Candidate, b: &Candidate| (a.cost.0, a.formula) == (b.cost.0, b.formula);
            place = if i > 0 && same(&found[i - 1], &found[i]) {
                place + 1
            } else {
                0
            };
            found[i].place = place;
        }
        found.sort_by_key(|c| (c.cost.0, c.place, c.cost.1));
        let literals: IdMap<Id, Lit> = held.iter().copied().collect();
        let (mut added, mut ruled) = (0, false);
        let batch = if self.way.eager { MATCHES } else { BATCH };
        for c in found {
            // Those that are false now rule this assignment out by themselves.
            if added >= batch || ruled && (added >= FALSE || c.cost.0 > 0) {
                break;
            }
            let closure = self.closure(c.formula)?;
            let vars = &closure.parts[c.clause as usize].vars;
            let mut terms = Vec::with_capacity(c.terms.len());
            for (s, &v) in c.terms.iter().zip(vars) {
                terms.push(match s {
                    Source::Term(t) => *t,
                    Source::Sum(s) => {
                        let int = |t: Id| self.store.sort(t) == Sort::Int;
                        let whole = int(v)
                            && s.1.is_int()
                            && s.0.iter().all(|(t, k)| int(*t) && k.is_int());
                        let sort = if whole { Sort::Int } else { Sort::Real };
                        self.store.sum(&s.0, s.1.clone(), sort)
                    }
                });
            }
            let l = literals[&c.formula];
            let new = self.add_instance(c.formula, c.clause, &terms, c.age, l, round)?;
            added += usize::from(new);
            ruled |= new && c.cost.0 == 0 && !self.way.eager;
        }
        Ok(())
    }

    /// Checks the quantified formulas in a model of everything else. If they do not hold in
    /// it, the round gets instances.
    pub(super) fn confirm(
        &mut self,
        relevant: &Relevant,
        shapes: &Shapes,
        model: &mut Model,
        round: &mut Round,
    ) -> Result<bool, Stop> {
        self.instances.stopped = false;
        let mut stop = match self.confirm_all(relevant, model, round) {
            Ok(done) => return Ok(done),
            Err(stop) => stop,
        };
        // Nothing says that the model is wrong, or that it is right.
        let held: Vec<(Id, Lit)> = (self.quantified(relevant).into_iter())
            .filter_map(|(t, holds, l)| holds.then_some((t, l)))
            .collect();
        let mut world = self.world(relevant, shapes);
        let mut found = Vec::new();
        for &(t, _) in &held {
            self.matches(t, &mut world, &mut found)?;
        }
        if found.is_empty() {
            for &(t, _) in &held {
                self.tuples(t, &mut world, &mut found)?;
            }
        }
        self.instances.level += 1;
        while !found.is_empty() {
            let level = self.instances.level + 1;
            let (now, later) = found.into_iter().partition(|c| c.cost.0 <= level);
            found = later;
            self.select(now, &held, round)?;
            if !round.is_empty() {
                return Ok(false);
            }
            self.instances.level += 1;
        }
        // Nothing is left but to look longer.
        while self.instances.stopped && self.budget.left() > self.instances.work {
            self.instances.work = self.instances.work.saturating_mul(LONGER);
            self.instances.stopped = false;
            match self.confirm_all(relevant, model, round) {
                Ok(done) => return Ok(done),
                Err(longer) => stop = longer,
            }
        }
        if self.budget.left() == 0 {
            stop = self.budget.spent();
        }
        Err(stop)
    }

    /// If a formula fails, it does for some values, which get names.
    fn witness(&mut self, t: Id, round: &mut Round) -> Result<(), Stop> {
        let c = self.closure(t)?;
        let before = self.store.terms.len() as Id;
        let names: Box<[Id]> = (c.vars.iter())
            .map(|&v| {
                let sort = self.store.sort(v);
                self.store.witness(sort)
            })
            .collect();
        let body = self.terms_and_context().body_at(&c, &names)?;
        // Of a formula that is an instance itself they are no younger than that.
        self.set_ages(before, self.age(t));
        let not = self.cx.un(UnOp::Not, body)?;
        let e = self.store.known_expr(t).expect("a formula");
        round.lemma(vec![e, not]);
        self.instances.witnesses.insert(t, names);
        Ok(())
    }

    /// Finds instances by the triggers of a formula.
    fn matches(&mut self, t: Id, w: &mut World, found: &mut Vec<Candidate>) -> Result<(), Stop> {
        let c = self.closure(t)?;
        let mut scratch = Vec::new();
        for (k, part) in c.parts.iter().enumerate() {
            if part.vars.is_empty() {
                // Nothing to choose.
                let none = Match {
                    age: 0,
                    values: Box::new([]),
                    terms: Box::new([]),
                };
                self.weigh(t, k as u32, &c, none, w, &mut scratch, found)?;
                continue;
            }
            let mut out = Vec::new();
            let mut work = 0;
            for trigger in &part.triggers {
                w.find(self, trigger, &part.vars, MATCHES, &mut work, &mut out);
            }
            self.budget.charge(work)?;
            let mut seen: HashSet<Box<[u32]>, IdBuild> = HashSet::default();
            for m in out {
                if seen.insert(m.values.clone()) {
                    self.weigh(t, k as u32, &c, m, w, &mut scratch, found)?;
                }
            }
        }
        Ok(())
    }

    /// Keeps an instance if it is not true already.
    #[expect(clippy::too_many_arguments)]
    fn weigh(
        &mut self,
        t: Id,
        k: u32,
        c: &Closure,
        m: Match,
        w: &mut World,
        scratch: &mut Vec<u32>,
        found: &mut Vec<Candidate>,
    ) -> Result<(), Stop> {
        let part = &c.parts[k as usize];
        self.budget.charge(part.nodes.len())?;
        let (truth, open) = w.holds(self, part, &m.values, scratch);
        if truth == YES {
            return Ok(());
        }
        let age = |s: &Source| match s {
            Source::Term(t) => self.age(*t),
            Source::Sum(s) => s.0.iter().map(|&(t, _)| self.age(t)).max().unwrap_or(0),
        };
        let age = m.terms.iter().map(age).max().unwrap_or(0).max(m.age);
        found.push(Candidate {
            formula: t,
            clause: k,
            terms: m.terms,
            age,
            place: 0,
            cost: if truth == NO {
                (0, age as usize)
            } else {
                (1 + age, open)
            },
        });
        Ok(())
    }

    /// Tries the terms there are for the variables of each clause.
    fn tuples(&mut self, t: Id, w: &mut World, found: &mut Vec<Candidate>) -> Result<(), Stop> {
        let c = self.closure(t)?;
        let mut scratch = Vec::new();
        for (k, part) in c.parts.iter().enumerate() {
            let mut lists: Vec<Vec<(u32, Id)>> = Vec::with_capacity(part.vars.len());
            for &v in &part.vars {
                let sort = self.store.sort(v);
                let mut list = w.by_sort.get(&sort).cloned().unwrap_or_default();
                if list.is_empty() {
                    let t = self.default(sort)?;
                    let v = w.known(self, super::simplify::Item::Term(t));
                    list.push((v, t));
                }
                list.sort_by_key(|&(_, t)| self.age(t));
                lists.push(list);
            }
            // Tuples by the largest place in any list, then in order.
            let longest = lists.iter().map(Vec::len).max().unwrap_or(0);
            let mut tried = 0;
            let before = found.len();
            'sizes: for size in 0..longest {
                let mut at = vec![0usize; lists.len()];
                loop {
                    if at.contains(&size) {
                        tried += 1;
                        if tried > TUPLES || found.len() > before + 8 {
                            break 'sizes;
                        }
                        let m = Match {
                            age: 0,
                            values: at.iter().zip(&lists).map(|(&i, l)| l[i].0).collect(),
                            terms: (at.iter().zip(&lists))
                                .map(|(&i, l)| Source::Term(l[i].1))
                                .collect(),
                        };
                        let new = m.values.contains(&OPEN) || !self.is_done(t, k as u32, &m.terms);
                        if new {
                            self.weigh(t, k as u32, &c, m, w, &mut scratch, found)?;
                        }
                    }
                    let next = (0..at.len())
                        .rev()
                        .find(|&i| at[i] < size && at[i] + 1 < lists[i].len());
                    let Some(i) = next else { break };
                    at[i] += 1;
                    at[i + 1..].fill(0);
                }
            }
        }
        Ok(())
    }

    fn is_done(&self, t: Id, k: u32, terms: &[Source]) -> bool {
        let ids: Option<Box<[Id]>> = (terms.iter())
            .map(|s| match s {
                Source::Term(t) => Some(*t),
                Source::Sum(_) => None,
            })
            .collect();
        ids.is_some_and(|ids| self.instances.done.contains(&(t, k, ids)))
    }

    /// A term of a sort nothing else has.
    pub(super) fn default(&mut self, sort: Sort) -> Result<Id, Stop> {
        if let Some(&t) = self.instances.defaults.get(&sort) {
            return Ok(t);
        }
        let t = match sort {
            Sort::Int | Sort::Real => self.store.number(super::big::Rat::ZERO, sort),
            Sort::Word(w) => {
                let e = self.cx.constant(&crate::BitVec::zero(w))?;
                self.store.word(e, sort)
            }
            _ => self.store.witness(sort),
        };
        self.instances.defaults.insert(sort, t);
        Ok(t)
    }

    /// Adds an instance of a formula, unless it was before. `age` is that of what led to it.
    /// For an integer variable a real term counts as its floor.
    pub(super) fn add_instance(
        &mut self,
        t: Id,
        clause: u32,
        terms: &[Id],
        age: u32,
        l: Lit,
        round: &mut Round,
    ) -> Result<bool, Stop> {
        let closure = self.closure(t)?;
        let part = &closure.parts[clause as usize];
        let before = self.store.terms.len() as Id;
        let terms: Box<[Id]> = (part.vars.iter().zip(terms))
            .map(|(&v, &t)| match (self.store.sort(v), self.store.sort(t)) {
                (Sort::Int, Sort::Real) => self.terms_and_context().floor(t),
                (Sort::Real, Sort::Int) => self.store.real(t),
                (v, t_sort) => {
                    assert_eq!(v, t_sort, "an instance of another sort");
                    t
                }
            })
            .collect();
        if !self.instances.done.insert((t, clause, terms.clone())) {
            return Ok(false);
        }
        let any = self.terms_and_context().instance(part, &terms)?;
        self.set_ages(before, age + 1);
        self.budget.charge(part.nodes.len())?;
        round.lemmas.push(Lemma {
            any,
            unless: vec![l],
        });
        Ok(true)
    }
}
