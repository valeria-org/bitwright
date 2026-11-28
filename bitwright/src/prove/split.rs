//! The prover's stages that read a question by its terms and by its cases.
//!
//! **Terms first.** The engine simplifies a predicate as one root, and the passes that would
//! fold a word-level value on its own (the linear-MBA signature of a sum, the demanded bits of
//! a mask) see it under a comparison whose rewrites run first. [`simplify_terms`] simplifies
//! the values the predicate compares before the predicate: a 461-node address that folds to
//! `select(x != 0x4f470000, 56, 432) + base` alone in 5 ms left a 17,022-gate circuit when it
//! was simplified as `address == k`.
//!
//! **By cases** ([`Config::case_splits`]). A question the search leaves open, or whose circuit
//! is too large, is split on the small 1-bit conditions of its simplified goal
//! ([`crate::cases`]), and each case is a question of its own: the goal under a path of
//! conditions. A case whose goal folds to `true` holds; one that folds to `false` refutes the
//! question wherever its path can hold, which a search of the path's few conditions finds
//! (a needle `x == 0x4f470000` that no sample meets); the others are searched alone. The cases
//! partition the inputs, so the question holds when every case does.

use super::{Config, Model};
use crate::engine::{Engine, Run};
use crate::error::Error;
use crate::expr::{Context, OpCode};
use crate::hash::IdMap;
use crate::{BinOp, Expr, UnOp};

/// The most terms [`simplify_terms`] collects from one predicate.
const MAX_TERMS: usize = 64;

/// Divide every simplification counter so child calls share the parent's allowance.
fn share(b: &crate::engine::Budget, n: u64) -> crate::engine::Budget {
    let h = |v: u64| v / n;
    crate::engine::Budget {
        node_visits: h(b.node_visits),
        candidates: h(b.candidates),
        match_steps: h(b.match_steps),
        rewrites: h(b.rewrites),
        new_nodes: h(b.new_nodes),
        fact_work: h(b.fact_work),
        pass_work: h(b.pass_work),
        mba_calls: h(b.mba_calls),
        mba_steps: h(b.mba_steps),
        eqsat_nodes: h(b.eqsat_nodes),
        eqsat_work: h(b.eqsat_work),
    }
}

pub(super) fn half(b: &crate::engine::Budget) -> crate::engine::Budget {
    share(b, 2)
}

/// The most nodes of the Boolean spine [`simplify_terms`] walks.
const MAX_SPINE: usize = 4096;

/// `goal` with the word-level operands of the comparisons on its Boolean spine (its `!`, `&`,
/// `|`, `^` and 1-bit selects) simplified as one call of `engine` under `run`. Exact where
/// `run`'s assumptions hold, as every simplification of the question is.
pub(super) fn simplify_terms(
    cx: &mut Context,
    engine: &Engine,
    goal: u32,
    run: Run<'_>,
) -> Result<u32, Error> {
    let mut terms: Vec<u32> = Vec::new();
    let mut seen: IdMap<u32, ()> = IdMap::default();
    let mut stack = vec![goal];
    while let Some(i) = stack.pop() {
        if seen.len() >= MAX_SPINE || seen.insert(i, ()).is_some() {
            continue;
        }
        let n = cx.node(i);
        match n.op {
            OpCode::Not if cx.wid(i) == 1 => stack.push(n.a),
            OpCode::And | OpCode::Or | OpCode::Xor if cx.wid(i) == 1 => {
                stack.extend([n.a, n.b]);
            }
            OpCode::Select if cx.wid(i) == 1 => stack.extend([n.a, n.b, n.c]),
            OpCode::Eq | OpCode::Ne | OpCode::Ult | OpCode::Ule | OpCode::Slt | OpCode::Sle => {
                if cx.wid(n.a) == 1 {
                    stack.extend([n.a, n.b]);
                    continue;
                }
                for side in [n.a, n.b] {
                    if terms.len() < MAX_TERMS
                        && cx.const_val(side).is_none()
                        && cx.node(side).op != OpCode::Sym
                        && !terms.contains(&side)
                    {
                        terms.push(side);
                    }
                }
            }
            _ => {}
        }
    }
    if terms.is_empty() {
        return Ok(goal);
    }
    let roots: Vec<_> = terms.iter().map(|&t| cx.handle(t)).collect();
    let out = engine.run(cx, &roots, run)?;
    let mut repl: IdMap<u32, u32> = IdMap::default();
    for (&t, r) in terms.iter().zip(&out.roots) {
        let s = cx.id(r.expr)?;
        if s != t {
            repl.insert(t, s);
        }
    }
    if repl.is_empty() {
        return Ok(goal);
    }
    Ok(cx.substitute_ids(&[goal], &repl)?[0])
}

/// What the case stage needs, kept from building a question until its search runs out or its
/// circuit is too large ([`Config::case_splits`]).
pub(super) struct CaseStage {
    pub(super) engine: Engine,
    /// The goal as simplification left it.
    pub(super) goal: u32,
    /// The constraints the goal is asked under.
    pub(super) cons: Vec<u32>,
    /// The prefix supplied by the caller. Later constraints were lifted out of the
    /// predicate and must be part of any guard returned for that predicate.
    pub(super) external_constraints: usize,
    pub(super) cfg: Config,
}

/// What the cases decided.
pub(super) enum Verdict {
    Deadline,
    /// Every case holds.
    Proved,
    /// A case fails at this assignment (to be checked on the question as asked).
    Refuted(Model),
    /// Not every case was decided: the condition under which the undecided ones fail (the
    /// negated goal, where nothing split), and whether each of those fails wherever its path
    /// holds (see [`super::Unknown::Guarded`]).
    Open(Option<(Expr, bool)>),
}

/// The work of the case stage ([`Stats::cases`](super::Stats::cases)).
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct CaseSplits {
    /// Whether the stage ran.
    pub ran: bool,
    /// The cases of the goal (1 when nothing split).
    pub cases: u32,
    /// Cases whose goal holds: folded to `true`, or proved by their own search.
    pub held: u32,
    /// Cases whose path no input meets.
    pub empty: u32,
    /// Cases left undecided.
    pub open: u32,
}

impl CaseStage {
    /// The cases decided within `limits`, shared among the cases searched. `large` where the
    /// question's circuit passed its cap: a case whose conditions are half its goal or more
    /// would pass it again, and stays open unsearched.
    pub(super) fn run(
        self,
        cx: &mut Context,
        limits: super::Limits,
        stats: &mut CaseSplits,
        large: bool,
        deadline: Option<crate::engine::Deadline<'_>>,
    ) -> Result<Verdict, Error> {
        let stopped = || deadline.is_some_and(|d| d.clock.now_ticks() >= d.at);
        if stopped() {
            return Ok(Verdict::Deadline);
        }
        let guarded = |cx: &mut Context, mut g: Expr, exact| -> Result<Verdict, Error> {
            for &unit in &self.cons[self.external_constraints..] {
                g = cx.bin(BinOp::And, g, cx.handle(unit))?;
            }
            Ok(Verdict::Open(Some((g, exact))))
        };
        stats.ran = true;
        // At most what simplifying the question may spend, and a sixteenth of it a side: the
        // splits of a question asked under a small budget are as cheap as its simplification.
        let budget = self.cfg.case_budget.min(&self.cfg.simplify_budget);
        let ccfg = crate::cases::Config::default()
            .with_max_depth(self.cfg.case_splits)
            .with_max_leaves(1 << self.cfg.case_splits.min(6))
            .with_per_side(
                crate::cases::Config::default()
                    .per_side
                    .min(&share(&budget, 16)),
            )
            .with_budget(budget);
        let goal = cx.handle(self.goal);
        let d = crate::cases::decompose_simplified_until(
            cx,
            &self.engine,
            goal,
            None,
            &ccfg,
            deadline,
        )?;
        if stopped() {
            return Ok(Verdict::Deadline);
        }
        let mut leaves = d.cases.leaves();
        stats.cases = leaves.len() as u32;
        if let [(_, leaf)] = leaves[..] {
            return Ok(match cx.as_const(leaf)? {
                Some(v) if !v.is_zero() => {
                    stats.held = 1;
                    Verdict::Proved
                }
                // Nothing split: the original predicate fails exactly where the lifted
                // constraints hold and the remaining goal is false.
                _ => {
                    stats.open = 1;
                    let fails = cx.un(UnOp::Not, leaf)?;
                    return guarded(cx, fails, true);
                }
            });
        }
        // The cases that fail outright first: their paths are all there is to search.
        leaves.sort_by_key(|(_, l)| match cx.as_const(*l) {
            Ok(Some(v)) if v.is_zero() => 0,
            Ok(Some(_)) => 2,
            _ => 1,
        });
        let searched = leaves
            .iter()
            .filter(|(_, l)| !matches!(cx.as_const(*l), Ok(Some(v)) if !v.is_zero()))
            .count()
            .max(1) as u64;
        // Each case's search gets an equal share of the limits, through the solver's front
        // end: word-level repair solves a path's `t == x` for `x`, and its equation solving
        // and quick search take the path's few conditions first.
        let sub = Config {
            case_splits: 0,
            escalation: false,
            certificate: false,
            max_conflicts: limits.conflicts / searched,
            max_propagations: limits.propagations / searched,
            simplify_budget: share(&budget, searched),
            ..self.cfg
        };
        // A single-use solver has no reason to allow a quick circuit larger than its
        // parent, or to give both SAT attempts the full share independently.
        let mut quick = crate::solve::Config::quick_default();
        quick.max_nodes = quick.max_nodes.min(sub.max_nodes);
        quick.max_conflicts = quick.max_conflicts.min(sub.max_conflicts / 2);
        quick.max_propagations = sub.max_propagations / 2;
        let scfg = crate::solve::Config::default()
            .with_prove(Config {
                max_conflicts: sub.max_conflicts - quick.max_conflicts,
                max_propagations: sub.max_propagations - quick.max_propagations,
                ..sub
            })
            // No second check will reuse a circuit or answer. Search the equations
            // after substitution instead of retaining a circuit of the original path.
            .with_incremental(false)
            .with_cache_entries(0)
            .with_quick(Some(quick));
        // The undecided cases, each the conjunction of its path and (unless it is `false`)
        // its negated goal, and whether every one is `false`.
        let mut unless: Option<Expr> = None;
        let mut exact = true;
        let half = match large {
            true => match cx.dag_size(&[goal], u32::MAX)? {
                crate::Bounded::Exact(n) | crate::Bounded::AtLeast(n) => n / 2,
            },
            false => 0,
        };
        for (path, leaf) in leaves {
            if stopped() {
                return Ok(Verdict::Deadline);
            }
            let value = cx.as_const(leaf)?;
            if value.is_some_and(|v| !v.is_zero()) {
                stats.held += 1;
                continue;
            }
            // The case fails where its path, the constraints and (unless it is `false`) the
            // negated goal hold together.
            let mut fails: Vec<Expr> = Vec::with_capacity(path.len() + 1);
            for (guard, holds) in path {
                fails.push(if holds {
                    guard
                } else {
                    cx.un(UnOp::Not, guard)?
                });
            }
            let on_path = fails.len();
            if value.is_none() {
                fails.push(cx.un(UnOp::Not, leaf)?);
            }
            let searched = !large
                || matches!(cx.dag_size(&fails, half)?, crate::Bounded::Exact(n) if n < half);
            let status = if searched {
                let mut solver = crate::solve::Solver::new(scfg.clone());
                for &f in &fails[..on_path] {
                    solver.assert(cx, f)?;
                }
                for &c in &self.cons {
                    solver.assert(cx, cx.handle(c))?;
                }
                for &f in &fails[on_path..] {
                    solver.assert(cx, f)?;
                }
                match solver.check_within(cx, &[], deadline)? {
                    crate::solve::Status::Sat => {
                        let model = solver.model().cloned().unwrap_or_default();
                        return Ok(Verdict::Refuted(model));
                    }
                    s => Some(s),
                }
            } else {
                None
            };
            match status {
                Some(crate::solve::Status::Unsat) if value.is_some() => stats.empty += 1,
                Some(crate::solve::Status::Unsat) => stats.held += 1,
                _ => {
                    stats.open += 1;
                    exact &= value.is_some();
                    let mut parts = fails.into_iter();
                    if let Some(first) = parts.next() {
                        let mut f = first;
                        for g in parts {
                            f = cx.bin(BinOp::And, f, g)?;
                        }
                        unless = Some(match unless {
                            Some(u) => cx.bin(BinOp::Or, u, f)?,
                            None => f,
                        });
                    }
                }
            }
        }
        Ok(match unless {
            Some(u) => return guarded(cx, u, exact),
            None if stats.open > 0 => Verdict::Open(None),
            None => Verdict::Proved,
        })
    }
}
