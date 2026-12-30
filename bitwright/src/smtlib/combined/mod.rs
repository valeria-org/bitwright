//! All theories in one search: integers and reals of any size, uninterpreted
//! functions and sorts, arrays, datatypes, strings, words and floats, in any mixture.
//!
//! The reader around this module turns formulas, words and floats into expressions of
//! the context. Terms of other sorts live in a [`Store`]. A check assigns the atoms of
//! all of them in one SAT search ([`engine`]), with equality classes ([`graph`]) and
//! exact linear arithmetic ([`simplex`]) following each step, and the other theories
//! judging complete assignments. A model counts only after the assertions evaluate to
//! true in it ([`model`]).
//!
//! A quantified formula ([`quantifier`]) is one more atom. Its instances and witnesses are
//! lemmas ([`instances`]), chosen by what an assignment says of the terms there are
//! ([`world`]), so a contradiction needs no other trust. A model counts only once each formula
//! it relies on is proven in it ([`counterexample`]). Terms that a clause is about go before the
//! values it fails for ([`interest`]). Functions with a definition need neither ([`define`]).
//! One given by recursion is in a model what the formula says, once it is clear that there is
//! such a function ([`founded`]), and other claims about it follow by induction ([`rules`]).
//! Where there is no model, constants can be taken to be the least ones with what is said of
//! them ([`least`]). What else that takes to know of the functions is looked for among small
//! equations between their values ([`explore`]).
//!
//! Where only arithmetic stands between the quantifiers, two players ([`player`]) choose the
//! values of `exists` and `forall` in turn ([`game`]). Who loses learns from the position,
//! without the other's choices ([`project`]).
//!
//! Products get lemmas from the values they have ([`numbers`]). If all variables are real, that
//! is no more than a shortcut: whether comparisons of polynomials ([`poly`]) can hold together
//! is decided by covering one coordinate after the other with intervals ([`cells`]), at points
//! whose coordinates are exact, roots of polynomials included ([`place`], [`reals`]).

// (Values are keys, and an irrational one refers to a point that is worked out further when
// needed. That changes neither its hash nor what it is equal to.)
#![allow(clippy::mutable_key_type)]

mod agenda;
mod arrays;
#[cfg(test)]
mod audit;
mod big;
mod cells;
mod counterexample;
mod data;
mod define;
mod engine;
mod explore;
mod floats;
mod founded;
mod game;
mod graph;
mod instances;
mod interest;
mod least;
mod model;
mod numbers;
mod place;
mod player;
mod poly;
mod print;
mod project;
mod quantifier;
#[cfg(test)]
mod quantifier_tests;
mod read;
mod reals;
#[cfg(test)]
mod recursion_tests;
mod rules;
mod simplex;
mod simplify;
mod sorts;
mod strings;
mod terms;
#[cfg(test)]
mod tests;
mod text;
mod trees;
mod world;

use super::Val;
use crate::engine::Deadline;
use crate::hash::IdMap;
use crate::prove::Unknown;
use crate::solve::{DecidedBy, Solver, Status};
use crate::{BitVec, Context, Error, Expr};
use engine::Way;
use std::collections::{HashMap, VecDeque};
use std::fmt::Write;
pub(super) use terms::Sort;
use terms::{Op, Store};

/// Work of the shortest try, about ten milliseconds'.
const SHORT: u64 = 1 << 18;
/// So many of these are the usual one.
const TRY: u64 = 32;

const NEEDED: Way = Way {
    own: false,
    every: false,
    eager: false,
    defined: false,
    ruled: false,
    hasty: false,
    guessed: false,
};

/// How to go about a check with quantifiers.
#[derive(Clone, Copy)]
enum Plan {
    /// By instances, with this share of the work.
    Search(Way, u64),
    /// As a game about linear arithmetic.
    Game(u64),
    /// By instances, with constants that are least.
    Least(u64),
    /// The same, with facts that are found on the way.
    Explore(u64),
}

/// The share of whatever is left.
const REST: u64 = u64::MAX;

const OWN: Way = Way {
    own: true,
    ..NEEDED
};
const EAGER: Way = Way {
    eager: true,
    ..NEEDED
};
const HASTY: Way = Way {
    eager: true,
    hasty: true,
    ..OWN
};

/// Which instances turn up when is much of what decides how long a check with quantifiers
/// takes, and no order is best for all. So each gets a short try, and the two that together
/// find most take turns from there. (What the tries take is time these do not have.)
const TRIES: [Plan; 8] = [
    Plan::Search(NEEDED, TRY / 4),
    Plan::Search(OWN, TRY),
    Plan::Search(HASTY, TRY / 4),
    Plan::Search(
        Way {
            defined: true,
            ..NEEDED
        },
        TRY / 4,
    ),
    Plan::Search(
        Way {
            every: true,
            ..EAGER
        },
        TRY / 4,
    ),
    Plan::Search(EAGER, 16 * TRY),
    Plan::Search(OWN, 16 * TRY),
    Plan::Search(EAGER, REST),
];

/// Plans to put before the first of others, after it, and before the last.
type Between = [&'static [Plan]; 3];

fn ordered(plans: &[Plan], [start, short, long]: Between) -> VecDeque<Plan> {
    let (first, rest) = plans.split_at(1);
    let (rest, last) = rest.split_at(rest.len().saturating_sub(1));
    let all = [start, first, short, rest, long, last];
    all.into_iter().flatten().copied().collect()
}

const RULED: Way = Way {
    ruled: true,
    ..NEEDED
};

/// Where functions are given by recursion, short tries go to models of these and to induction
/// before anything else but the contradictions that are found at once. There is a last turn for
/// models only if some claim was proven in one.
const RECURSIVE: Between = [
    &[
        Plan::Least(1),
        Plan::Explore(4),
        Plan::Search(RULED, 4),
        Plan::Explore(16),
    ],
    &[
        Plan::Explore(4 * TRY),
        Plan::Search(RULED, 2 * TRY),
        Plan::Least(TRY),
    ],
    &[
        Plan::Explore(16 * TRY),
        Plan::Search(RULED, 16 * TRY),
        Plan::Least(4 * TRY),
        Plan::Explore(64 * TRY),
    ],
];

/// The least and the most work for a claim each time that more is known, and the share of what
/// that took.
const CLAIM: (u64, u64, u64) = (1 << 14, 1 << 21, 4);

const GUESS: Way = Way {
    guessed: true,
    ..RULED
};

/// The same with rules that are only a guess.
const GUESSED: Between = [
    &[Plan::Search(GUESS, 4)],
    &[Plan::Search(GUESS, 2 * TRY)],
    &[Plan::Search(GUESS, 16 * TRY)],
];

/// Fractions between two numbers need no case for each: the game is best to the end.
const FRACTIONS: [Plan; 1] = [Plan::Game(REST)];

/// Roots can take the game long.
const ROOTS: [Plan; 3] = [
    Plan::Game(4 * TRY),
    Plan::Search(NEEDED, TRY),
    Plan::Game(REST),
];

/// With integers the game may have to tell many remainders apart.
const INTEGERS: [Plan; 9] = [
    Plan::Game(TRY),
    Plan::Search(NEEDED, TRY),
    Plan::Search(HASTY, TRY),
    Plan::Search(EAGER, TRY),
    Plan::Game(4 * TRY),
    Plan::Search(OWN, 4 * TRY),
    Plan::Game(16 * TRY),
    Plan::Search(OWN, 16 * TRY),
    Plan::Game(REST),
];

/// Why a check ends without an answer.
#[derive(Debug)]
struct Stop(Unknown);

impl From<Error> for Stop {
    fn from(e: Error) -> Self {
        Self(Unknown::Unsupported(match e {
            Error::Unsupported(why) => why,
            e => e.to_string(),
        }))
    }
}

impl From<Unknown> for Stop {
    fn from(why: Unknown) -> Self {
        Self(why)
    }
}

/// The work a check may still do.
struct Budget<'a> {
    limit: u64,
    used: u64,
    deadline: Option<Deadline<'a>>,
}

impl<'a> Budget<'a> {
    fn new(limit: u64, deadline: Option<Deadline<'a>>) -> Self {
        Self {
            limit,
            used: 0,
            deadline,
        }
    }

    #[cfg(test)]
    fn unlimited() -> Self {
        Self::new(u64::MAX, None)
    }

    fn left(&self) -> u64 {
        self.limit - self.used
    }

    fn spent(&self) -> Stop {
        Stop(Unknown::Budget {
            conflicts: 0,
            propagations: self.used,
        })
    }

    fn charge(&mut self, n: usize) -> Result<(), Stop> {
        const PERIOD: u64 = 4096;
        let n = n as u64;
        if n > self.left() {
            return Err(self.spent());
        }
        let turn = self.used % PERIOD + n >= PERIOD;
        self.used += n;
        if turn && self.deadline.is_some_and(|d| d.clock.now_ticks() >= d.at) {
            return Err(Stop(Unknown::Deadline));
        }
        Ok(())
    }
}

/// What searches one after the other have in common.
struct Run<'r, 'a> {
    budget: &'r mut Budget<'a>,
    limits: &'r mut (usize, u64),
    closures: &'r mut instances::Closures,
}

#[derive(Clone, Copy)]
pub(super) struct Mark {
    sorts: usize,
    functions: usize,
}

pub(in crate::smtlib) struct Theory {
    store: Store,
    sorts: sorts::Sorts,
    functions: HashMap<String, u32>,
    function_journal: Vec<String>,
    /// Words the script compares, with the comparison.
    words: Vec<(Expr, Expr, Expr)>,
    model: Option<Box<model::Model>>,
}

impl Theory {
    pub(in crate::smtlib) fn new(cx: &mut Context) -> Result<Self, Error> {
        let mut store = Store::default();
        let mut truth = |v| Ok::<_, Error>(store.word(cx.bool(v)?, Sort::Bool));
        let truths = [truth(true)?, truth(false)?];
        store.truths = truths;
        Ok(Self {
            store,
            sorts: sorts::Sorts::default(),
            functions: HashMap::new(),
            function_journal: Vec::new(),
            words: Vec::new(),
            model: None,
        })
    }

    fn terms(&mut self) -> read::Terms<'_> {
        read::Terms {
            store: &mut self.store,
            sorts: &mut self.sorts,
        }
    }

    pub(super) fn mark(&self) -> Mark {
        Mark {
            sorts: self.sorts.mark(),
            functions: self.function_journal.len(),
        }
    }

    /// Forgets the names declared since. Terms are shared by content, and stay.
    pub(super) fn forget(&mut self, mark: Mark) {
        self.sorts.forget(mark.sorts);
        for name in self.function_journal.drain(mark.functions..) {
            self.functions.remove(&name);
        }
    }

    /// Whether the name is taken by something declared here.
    pub(super) fn taken(&self, name: &str) -> bool {
        self.functions.contains_key(name) || self.sorts.member(name).is_some()
    }

    pub(super) fn sort_of(&self, v: Val) -> Option<Sort> {
        match v {
            Val::Term(t) => Some(self.store.sort(t)),
            _ => None,
        }
    }

    /// Replaces what the assertions define in them and in the assumptions.
    fn solve_definitions(
        &mut self,
        cx: &mut Context,
        hard: &mut Vec<Expr>,
        soft: &mut [Expr],
        all: bool,
    ) -> Result<simplify::Solved, Error> {
        let mut words = std::mem::take(&mut self.words);
        let mut parts = read::Parts {
            cx,
            t: self.terms(),
        };
        let solved = parts.solve_definitions(&mut words, hard, soft, all);
        self.words = words;
        solved
    }

    /// Decides the assertions under assumptions. `named` tells which assertions a core
    /// has to tell apart.
    pub(in crate::smtlib) fn check(
        &mut self,
        cx: &mut Context,
        solver: &mut Solver,
        assumptions: &[Expr],
        named: &[bool],
        trial: Option<u64>,
        deadline: Option<Deadline<'_>>,
    ) -> Result<Status, Error> {
        #[cfg(test)]
        audit::begin(&mut self.model);
        self.model = None;
        let assertions = solver.assertions().to_vec();
        let is_named = |i: usize| named.get(i).copied().unwrap_or(false);
        let (mut hard, mut soft, mut places) = (Vec::new(), Vec::new(), Vec::new());
        let mut core: Vec<usize> = Vec::new();
        for (i, &e) in assertions.iter().enumerate() {
            if is_named(i) {
                soft.push(e);
                places.push(i);
            } else {
                hard.push(e);
                core.push(i);
            }
        }
        soft.extend_from_slice(assumptions);
        places.extend(assertions.len()..assertions.len() + assumptions.len());
        let mut ps = assertions;
        ps.extend_from_slice(assumptions);
        let mut solved = self.solve_definitions(cx, &mut hard, &mut soft, false)?;
        let cfg = solver.config().prove;
        let work = cfg.max_propagations.min(trial.unwrap_or(u64::MAX));
        let whole = (hard, soft);
        let plans: &'static [Plan] = if self.store.quantifiers.is_empty() {
            // There is little to choose.
            &[Plan::Search(NEEDED, REST)]
        } else {
            let roots: Vec<Expr> = whole.0.iter().chain(&whole.1).copied().collect();
            let parts = read::Parts {
                cx,
                t: self.terms(),
            };
            match game::fits(&parts, &roots) {
                None => &TRIES,
                Some(game::Numbers::Fractions) => &FRACTIONS,
                Some(game::Numbers::Integers) => &INTEGERS,
                Some(game::Numbers::Roots) => &ROOTS,
            }
        };
        let (mut used, mut conflicts) = (0, 0);
        let mut outcome = Err(Stop(Unknown::Unsupported("nothing tried".into())));
        let mut guessed = Vec::new();
        // What the searches find out about the formulas themselves.
        let mut closures = instances::Closures::default();
        let mut recursion = rules::Recursion::default();
        // Where functions could be given by recursion, that is looked into after a short try.
        let about = |q: &terms::Quantifier| !q.functions.is_empty();
        let mut later = self.store.quantifiers.iter().any(about).then_some(plans);
        let mut plans: VecDeque<Plan> = match later {
            #[cfg(test)]
            Some(_) if recursion_tests::RULES_FIRST.get() => VecDeque::new(),
            Some(_) => VecDeque::from([Plan::Search(NEEDED, 2)]),
            None => plans.iter().copied().collect(),
        };
        let mut least: Option<Vec<Vec<Expr>>> = None;
        let mut explorer: Option<Option<explore::Explorer>> = None;
        // The share up to which turns for recursion are worth their time.
        let mut most_ruled = 2 * TRY;
        while !plans.is_empty() || later.is_some() {
            let Some(plan) = plans.pop_front() else {
                let limits = (cfg.max_nodes, cfg.max_conflicts);
                let budget = Budget::new((work - used).min(SHORT), deadline);
                let (store, sorts) = (&mut self.store, &mut self.sorts);
                let mut engine = engine::Engine::new(cx, store, sorts, &[], budget, limits);
                engine.instances.closures = std::mem::take(&mut closures);
                let recursive = engine.recursive(&whole.0);
                closures = std::mem::take(&mut engine.instances.closures);
                recursion = std::mem::take(&mut engine.recursion);
                used += engine.budget.used;
                let mut between: Between = [&[]; 3];
                if matches!(recursive, Ok(true)) {
                    between = RECURSIVE;
                } else {
                    let mut parts = read::Parts {
                        cx,
                        t: self.terms(),
                    };
                    guessed = parts.guessed(&whole.0)?;
                    if !guessed.is_empty() {
                        between = GUESSED;
                    }
                }
                plans = ordered(later.take().expect("some are left"), between);
                continue;
            };
            let left = work - used;
            let (Plan::Search(_, share)
            | Plan::Game(share)
            | Plan::Least(share)
            | Plan::Explore(share)) = plan;
            let mut budget = Budget::new(left.min(share.saturating_mul(SHORT)), deadline);
            let mut limits = (cfg.max_nodes, cfg.max_conflicts.saturating_sub(conflicts));
            let mut more = simplify::Solved::default();
            outcome = match plan {
                Plan::Game(_) => {
                    let (hard, soft) = &whole;
                    self.play(cx, hard, soft, &mut budget, &mut limits.1)
                }
                Plan::Least(_) | Plan::Explore(_) => {
                    let mut parts = read::Parts {
                        cx,
                        t: self.terms(),
                    };
                    let mut run = Run {
                        budget: &mut budget,
                        limits: &mut limits,
                        closures: &mut closures,
                    };
                    if least.is_none() {
                        let found = parts.least(&whole.0, &whole.1)?;
                        if found.is_empty() {
                            // What is claimed is not about recursion then: a short try is enough.
                            most_ruled = 4;
                        }
                        least = Some(found);
                    }
                    // Without anything to do induction by, what could be found is no help either.
                    let all = least.as_ref().expect("made before");
                    if all.is_empty() {
                        continue;
                    }
                    if matches!(plan, Plan::Least(_)) {
                        let share = run.budget.left() / all.len() as u64;
                        self.by_least(cx, &whole, all, share, &mut run)
                    } else {
                        if explorer.is_none() {
                            explorer =
                                Some(explore::Explorer::new(&mut parts, &whole.0, &whole.1)?);
                        }
                        let Some(Some(e)) = &mut explorer else {
                            continue;
                        };
                        self.explore(cx, e, &whole, &mut run)
                    }
                }
                Plan::Search(way, _) if way.ruled && share > most_ruled => continue,
                Plan::Search(way, _) => {
                    let mut defined = None;
                    if way.defined {
                        let (mut hard, mut soft) = whole.clone();
                        more = self.solve_definitions(cx, &mut hard, &mut soft, true)?;
                        if more.is_empty() {
                            continue;
                        }
                        defined = Some((hard, soft));
                    }
                    if way.guessed {
                        let hard = whole.0.iter().chain(&guessed).copied().collect();
                        defined = Some((hard, whole.1.clone()));
                    }
                    let (hard, soft) = defined.as_ref().unwrap_or(&whole);
                    let words = &self.words;
                    let (store, sorts) = (&mut self.store, &mut self.sorts);
                    let mut engine = engine::Engine::new(cx, store, sorts, words, budget, limits);
                    engine.way = way;
                    engine.instances.closures = std::mem::take(&mut closures);
                    engine.recursion = std::mem::take(&mut recursion);
                    let outcome = engine.solve(hard, soft);
                    if way.ruled && engine.recursion.helped() {
                        most_ruled = REST;
                    } else if way.ruled && !engine.recursion.found() {
                        most_ruled = 0;
                    }
                    closures = std::mem::take(&mut engine.instances.closures);
                    recursion = std::mem::take(&mut engine.recursion).kept();
                    (budget, limits) = (engine.budget, engine.limits);
                    match outcome {
                        Ok(engine::Outcome::Unsat(_)) if way.guessed => Err(engine::incomplete()),
                        outcome => outcome,
                    }
                }
            };
            if matches!(
                (plan, &outcome),
                (Plan::Game(_), Err(Stop(Unknown::Unsupported(_))))
            ) {
                plans = TRIES.into();
            }
            used += budget.used;
            conflicts = cfg.max_conflicts.saturating_sub(limits.1);
            if !matches!(&outcome, Err(Stop(why)) if !matches!(why, Unknown::Deadline)) {
                solved.append(more);
                break;
            }
        }
        let decision = match outcome {
            Err(Stop(why)) => return Ok(solver.arithmetic_unknown(why)),
            Ok(engine::Outcome::Unsat(failed)) => {
                core.extend(failed.into_iter().map(|i| places[i]));
                core.sort_unstable();
                Err(core)
            }
            Ok(engine::Outcome::Sat(mut m)) => {
                solved.complete(cx, &self.store, &self.sorts, &mut m)?;
                let symbols = m.symbols(cx, &self.store, &self.sorts, &ps)?;
                self.model = Some(m);
                Ok(symbols)
            }
        };
        let status = solver.arithmetic_decision(cx, &ps, decision, DecidedBy::Theories)?;
        Ok(status.unwrap_or_else(|| {
            self.model = None;
            let why = "a combined model that does not replay".into();
            solver.arithmetic_unknown(Unknown::Unsupported(why))
        }))
    }

    /// Decides the assertions with each of these more, which would not matter if they had a
    /// model.
    fn by_least(
        &mut self,
        cx: &mut Context,
        (hard, soft): &(Vec<Expr>, Vec<Expr>),
        least: &[Vec<Expr>],
        share: u64,
        run: &mut Run<'_, '_>,
    ) -> Result<engine::Outcome, Stop> {
        let mut outcome = Err(engine::incomplete());
        for more in least {
            let hard: Vec<Expr> = hard.iter().chain(more).copied().collect();
            let own = Budget::new(share.min(run.budget.left()), run.budget.deadline);
            let (store, sorts) = (&mut self.store, &mut self.sorts);
            let mut engine = engine::Engine::new(cx, store, sorts, &self.words, own, *run.limits);
            engine.instances.closures = std::mem::take(run.closures);
            outcome = engine.solve(&hard, soft);
            *run.closures = std::mem::take(&mut engine.instances.closures);
            run.budget.used += engine.budget.used;
            *run.limits = engine.limits;
            if matches!(&outcome, Ok(_) | Err(Stop(Unknown::Deadline))) {
                break;
            }
        }
        outcome
    }

    /// Decides the assertions with what can be found out about their functions.
    fn explore(
        &mut self,
        cx: &mut Context,
        explorer: &mut explore::Explorer,
        whole: &(Vec<Expr>, Vec<Expr>),
        run: &mut Run<'_, '_>,
    ) -> Result<engine::Outcome, Stop> {
        let mut parts = read::Parts {
            cx,
            t: self.terms(),
        };
        if let Some(values) = explorer.example(&mut parts, run.budget)? {
            let hard: Vec<Expr> = whole.0.iter().chain(&values).copied().collect();
            let own = Budget::new(run.budget.left() / 2, run.budget.deadline);
            let (store, sorts) = (&mut self.store, &mut self.sorts);
            let mut engine = engine::Engine::new(cx, store, sorts, &self.words, own, *run.limits);
            engine.way = RULED;
            let outcome = engine.solve(&hard, &whole.1);
            run.budget.used += engine.budget.used;
            *run.limits = engine.limits;
            // That these values do not fit says nothing about others.
            if matches!(
                &outcome,
                Ok(engine::Outcome::Sat(_)) | Err(Stop(Unknown::Deadline))
            ) {
                return outcome;
            }
        }
        loop {
            let start = run.budget.used;
            let mut parts = read::Parts {
                cx,
                t: self.terms(),
            };
            if explorer.is_ready() {
                let mut whole = whole.clone();
                whole.0.extend(explorer.known());
                let mut least = parts.least(&whole.0, &whole.1)?;
                if least.is_empty() {
                    least.push(Vec::new());
                }
                let share = if explorer.is_done() {
                    REST
                } else {
                    let share = explorer.spent[0] / (CLAIM.2 * least.len() as u64);
                    share.clamp(CLAIM.0, CLAIM.1)
                };
                let outcome = self.by_least(cx, &whole, &least, share, run);
                explorer.spent[1] += run.budget.used - start;
                if matches!(&outcome, Ok(_) | Err(Stop(Unknown::Deadline))) {
                    return outcome;
                }
            } else if explorer.is_done() {
                return Err(engine::incomplete());
            } else {
                let more = explorer.go_on(&mut parts, run);
                explorer.spent[0] += run.budget.used - start;
                more?;
            }
        }
    }

    /// Decides formulas with nothing but linear arithmetic between their quantifiers.
    fn play(
        &mut self,
        cx: &mut Context,
        hard: &[Expr],
        soft: &[Expr],
        budget: &mut Budget<'_>,
        conflicts: &mut u64,
    ) -> Result<engine::Outcome, Stop> {
        let mut parts = read::Parts {
            cx,
            t: self.terms(),
        };
        let mut outcome = game::play(parts.again(), hard, soft, budget, conflicts)?;
        if let engine::Outcome::Sat(model) = &mut outcome {
            let roots: Vec<Expr> = hard.iter().chain(soft).copied().collect();
            game::settle(parts, &roots, model, budget, conflicts)?;
        }
        Ok(outcome)
    }

    /// Expressions with every symbol of this module replaced by its value in the model.
    pub(in crate::smtlib) fn instantiate(
        &self,
        cx: &mut Context,
        roots: &[Expr],
    ) -> Result<Vec<Expr>, Error> {
        let model = self.model.as_ref().ok_or_else(no_model)?;
        let mut values = Vec::with_capacity(roots.len());
        {
            let mut eval = model::Evaluator::new(cx, &self.store, &self.sorts, model);
            for &e in roots {
                values.push(eval.expr(e)?);
            }
        }
        values.iter().map(|v| cx.constant(v)).collect()
    }

    /// The value of a term in the model, as a term.
    pub(in crate::smtlib) fn value(&self, cx: &Context, v: Val) -> Result<String, Error> {
        let Val::Term(t) = v else {
            return Err(no_model());
        };
        let model = self.model.as_ref().ok_or_else(no_model)?;
        let v = model::Evaluator::new(cx, &self.store, &self.sorts, model).term(t)?;
        let mut out = String::new();
        model::write(&self.sorts, self.store.sort(t), &v, &mut out);
        Ok(out)
    }

    /// The sort of a declared constant of this name, if `v` is one.
    pub(in crate::smtlib) fn declared_sort(&self, v: Val, name: &str) -> Option<Sort> {
        let Val::Term(t) = v else { return None };
        match self.store.get(t).op {
            Op::Variable(i) if self.store.names[i as usize] == name => Some(self.store.sort(t)),
            _ => None,
        }
    }

    pub(in crate::smtlib) fn sort_text(&self, sort: Sort) -> String {
        self.sorts.text(sort)
    }

    /// The declared functions of the model.
    pub(in crate::smtlib) fn functions(
        &mut self,
        cx: &mut Context,
        out: &mut String,
    ) -> Result<(), Error> {
        let model = self.model.take().ok_or_else(no_model)?;
        let done = self.write_functions(cx, &model, out);
        self.model = Some(model);
        done
    }

    fn write_functions(
        &mut self,
        cx: &mut Context,
        model: &model::Model,
        out: &mut String,
    ) -> Result<(), Error> {
        let mut all: Vec<(String, Vec<u32>)> = Vec::new();
        let mut places: IdMap<u32, usize> = IdMap::default();
        for name in self.function_journal.clone() {
            let f = self.functions[&name];
            if !self.store.functions[f as usize].given {
                places.insert(f, all.len());
                all.push(self.write_function(cx, model, &name)?);
            }
        }
        // What a function rests on comes before it. (Rules do not lead back to it.)
        let mut done = vec![false; all.len()];
        let mut stack: Vec<usize> = (0..all.len()).rev().collect();
        while let Some(&i) = stack.last() {
            let (text, uses) = &all[i];
            let mut others = uses.iter().filter_map(|f| places.get(f)).copied();
            match others.find(|&k| k != i && !done[k] && !done[i]) {
                Some(k) => stack.push(k),
                None => {
                    if !std::mem::replace(&mut done[i], true) {
                        out.push_str(text);
                    }
                    stack.pop();
                }
            }
        }
        Ok(())
    }

    /// The definition of a function in a model, and the functions in that.
    fn write_function(
        &mut self,
        cx: &mut Context,
        model: &model::Model,
        name: &str,
    ) -> Result<(String, Vec<u32>), Error> {
        let f = self.functions[name];
        let (params, result) = {
            let declared = &self.store.functions[f as usize];
            (declared.params.clone(), declared.result)
        };
        let rule = model.rule(f).cloned();
        let recursive = (rule.as_ref()).is_some_and(|r| r.returns || r.uses.contains(&f));
        let define = if recursive {
            "define-fun-rec"
        } else {
            "define-fun"
        };
        let mut out = format!("\n  ({define} {} (", quoted(name));
        for (i, &p) in params.iter().enumerate() {
            let space = if i == 0 { "" } else { " " };
            let _ = write!(out, "{space}(x{i} {})", self.sorts.text(p));
        }
        let _ = write!(out, ") {} ", self.sorts.text(result));
        let mut uses = Vec::new();
        let mut written = |s: &mut Self, cx: &mut Context, vars: &[terms::Id], t| {
            let mut parts = read::Parts { cx, t: s.terms() };
            let t = parts.in_model(t, model)?;
            for i in quantifier::reach(&parts, [simplify::Item::Term(t)]) {
                if let simplify::Item::Term(t) = i
                    && let Op::Apply(f) = parts.t.store.get(t).op
                {
                    uses.push(f);
                }
            }
            let names = (vars.iter().enumerate())
                .map(|(i, &v)| (v, format!("x{i}")))
                .collect();
            parts.print(t, &names, 0)
        };
        let mut rows: Vec<(Vec<model::Value>, model::Value)> = Vec::new();
        if let Some(body) = model.definition(f) {
            out.push_str(&written(self, cx, &body.vars, body.value)?);
            out.push(')');
            return Ok((out, uses));
        } else if let Some(rule) = &rule {
            let mut when = cx.bool(true)?;
            for &e in &rule.when {
                when = cx.bin(crate::BinOp::And, when, e)?;
            }
            let when = self.store.word(when, Sort::Bool);
            let value = match rule.beyond {
                Some((inside, value)) => self.store.choose(cx, inside, rule.value, value)?,
                None => rule.value,
            };
            for t in [when, value] {
                let text = written(self, cx, &rule.vars, t)?;
                let _ = write!(out, "{}{text} ", if t == when { "(ite " } else { "" });
            }
            rows.extend(model.beside(f, cx, &self.store, &self.sorts));
        } else {
            rows.extend(model.function(f).map(|(k, v)| (k.clone(), v.clone())));
        }
        rows.sort_unstable();
        for (args, v) in &rows {
            out.push_str("(ite ");
            if args.len() > 1 {
                out.push_str("(and ");
            }
            for (i, (a, &p)) in args.iter().zip(&params).enumerate() {
                let space = if i == 0 { "" } else { " " };
                let _ = write!(out, "{space}(= x{i} ");
                model::write(&self.sorts, p, a, &mut out);
                out.push(')');
            }
            if args.len() > 1 {
                out.push(')');
            }
            out.push(' ');
            model::write(&self.sorts, result, v, &mut out);
            out.push(' ');
        }
        let rest = model.otherwise(&self.sorts, f, result)?;
        model::write(&self.sorts, result, &rest, &mut out);
        let open = rows.len() + usize::from(rule.is_some());
        out.push_str(&")".repeat(open + 1));
        Ok((out, uses))
    }
}

fn no_model() -> Error {
    Error::Unsupported("no combined model".into())
}

fn quoted(name: &str) -> String {
    super::super::session::Symbol(name).to_string()
}

/// A Boolean, word, float or rounding mode as a term.
fn word_text(sort: Sort, v: &BitVec) -> String {
    let outer = match sort {
        Sort::Bool => super::Sort::Bool,
        Sort::Float(f) => super::Sort::Fp(f),
        Sort::Rounding => super::Sort::Rm,
        _ => super::Sort::Bv(v.width()),
    };
    super::super::session::word_text(outer, v)
}
