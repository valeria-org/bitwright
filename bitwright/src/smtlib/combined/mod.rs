//! All theories in one search: integers and reals of any size, uninterpreted
//! functions and sorts, arrays, datatypes, strings, words and floats, in any mixture.
//!
//! The reader around this module turns formulas, words and floats into expressions of
//! the context. Terms of other sorts live in a [`Store`]. A check assigns the atoms of
//! all of them in one SAT search ([`engine`]), with equality classes ([`graph`]) and
//! exact linear arithmetic ([`simplex`]) following each step, and the other theories
//! judging complete assignments. A model counts only after the assertions evaluate to
//! true in it ([`model`]).

mod agenda;
mod arrays;
#[cfg(test)]
mod audit;
mod big;
mod data;
mod engine;
mod floats;
mod graph;
mod model;
mod numbers;
mod read;
mod simplex;
mod simplify;
mod sorts;
mod strings;
mod terms;
#[cfg(test)]
mod tests;
mod text;

use super::Val;
use crate::engine::Deadline;
use crate::prove::Unknown;
use crate::solve::{DecidedBy, Solver, Status};
use crate::{BitVec, Context, Error, Expr};
use std::collections::HashMap;
use std::fmt::Write;
pub(super) use terms::Sort;
use terms::{Id, Op, Store};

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
    vague: u32,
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
            vague: 0,
            model: None,
        })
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

    /// A term no theory here has a meaning for. A check can only refute without it.
    fn vague(&mut self, sort: Sort) -> Id {
        self.vague += 1;
        self.store.add(Op::Vague(self.vague), &[], sort)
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
        let solved = {
            let mut parts = read::Parts { cx, t: self };
            parts.solve_definitions(&mut hard, &mut soft)?
        };
        let cfg = solver.config().prove;
        let work = cfg.max_propagations.min(trial.unwrap_or(u64::MAX));
        let budget = Budget::new(work, deadline);
        let limits = (cfg.max_nodes, cfg.max_conflicts);
        let mut engine = engine::Engine::new(
            cx,
            &mut self.store,
            &mut self.sorts,
            &self.words,
            budget,
            limits,
        );
        let outcome = engine.solve(&hard, &soft);
        let decision = match outcome {
            Err(Stop(why)) => return Ok(solver.arithmetic_unknown(why)),
            Ok(engine::Outcome::Unsat(failed)) => {
                core.extend(failed.into_iter().map(|i| places[i]));
                core.sort_unstable();
                Err(core)
            }
            Ok(engine::Outcome::Sat(mut m)) => {
                solved.complete(cx, self, &mut m)?;
                let symbols = m.symbols(cx, &self.store, &self.sorts, &ps)?;
                self.model = Some(Box::new(m));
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
    pub(in crate::smtlib) fn functions(&self, out: &mut String) -> Result<(), Error> {
        let model = self.model.as_ref().ok_or_else(no_model)?;
        for name in &self.function_journal {
            let f = self.functions[name];
            let declared = &self.store.functions[f as usize];
            let _ = write!(out, "\n  (define-fun {} (", quoted(name));
            for (i, &p) in declared.params.iter().enumerate() {
                let space = if i == 0 { "" } else { " " };
                let _ = write!(out, "{space}(x{i} {})", self.sorts.text(p));
            }
            let _ = write!(out, ") {} ", self.sorts.text(declared.result));
            let mut rows: Vec<_> = model.function(f).collect();
            rows.sort_unstable();
            for (args, v) in &rows {
                out.push_str("(ite ");
                if args.len() > 1 {
                    out.push_str("(and ");
                }
                for (i, (a, &p)) in args.iter().zip(&declared.params).enumerate() {
                    let space = if i == 0 { "" } else { " " };
                    let _ = write!(out, "{space}(= x{i} ");
                    model::write(&self.sorts, p, a, out);
                    out.push(')');
                }
                if args.len() > 1 {
                    out.push(')');
                }
                out.push(' ');
                model::write(&self.sorts, declared.result, v, out);
                out.push(' ');
            }
            let rest = model::default(&self.sorts, declared.result)?;
            model::write(&self.sorts, declared.result, &rest, out);
            out.push_str(&")".repeat(rows.len() + 1));
        }
        Ok(())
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
