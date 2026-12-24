//! A Boolean formula already in conjunctive normal form needs neither
//! word simplification nor gates for the disjunctions. The clauses live
//! in a private SAT instance, so popped assertions and assumptions cannot
//! become permanent facts of the kept circuit.

mod allocation;

use super::{
    Context, Deadline, Error, Expr, Model, SLICE_CONFLICTS, SLICE_PROPAGATIONS, Tier, Unknown,
    holds,
};
use crate::expr::OpCode;
use crate::hash::{IdMap, IdSet};
use crate::prove::relay::{Handover, Relay};
use crate::prove::{Backend, Config, IncrementalAnswer, Limits, sat};
use crate::{BitVec, SymbolId};

struct Clauses {
    sat: sat::Solver,
    /// SAT variable index to original symbol.
    symbols: Vec<SymbolId>,
}

impl Clauses {
    fn read(cx: &Context, es: &[Expr], cap: usize, deadline: Option<Deadline<'_>>) -> Option<Self> {
        // Small slices benefit from the regular incremental path. A large
        // conjunction may also have been passed as one assertion.
        const MIN: usize = 32;
        const OPS: u128 = (1 << OpCode::Sym as u8)
            | (1 << OpCode::Not as u8)
            | (1 << OpCode::Or as u8)
            | (1 << OpCode::And as u8);
        if es.len() > cap
            || es.len() < MIN
                && !es
                    .iter()
                    .any(|e| cx.meta[e.index() as usize].tree >= MIN as u32)
            || es
                .iter()
                .any(|e| cx.meta[e.index() as usize].ops & !OPS != 0)
        {
            return None;
        }
        let mut sat = sat::Solver::new();
        let mut variables = IdMap::default();
        let mut symbols = Vec::new();
        let mut roots = IdSet::default();
        let mut parts = Vec::new();
        let mut stack = Vec::new();
        let mut clauses = 0;
        let mut lits = Vec::new();
        let mut last_clause = IdMap::default();
        // Limit visits, not just unique nodes. Expanding a DAG of shared
        // prefixes into a clause per root can otherwise be quadratic.
        let mut left = cap.min(1 << 24);
        let mut visit = || {
            left = left.checked_sub(1)?;
            if left.is_multiple_of(2048) && deadline.is_some_and(|d| d.clock.now_ticks() >= d.at) {
                return None;
            }
            Some(())
        };
        for e in es {
            parts.push(e.index());
            while let Some(p) = parts.pop() {
                visit()?;
                if !roots.insert(p) {
                    continue;
                }
                let n = cx.node(p);
                if n.op == OpCode::And {
                    parts.extend([n.b, n.a]);
                    continue;
                }
                clauses += 1;
                stack.push(p);
                lits.clear();
                while let Some(id) = stack.pop() {
                    visit()?;
                    let n = cx.node(id);
                    if n.op == OpCode::Or {
                        if last_clause.insert(id, clauses) != Some(clauses) {
                            stack.extend([n.b, n.a]);
                        }
                        continue;
                    }
                    let positive = n.op != OpCode::Not;
                    let leaf = if positive { id } else { n.a };
                    let sym = cx.node(leaf);
                    if sym.op != OpCode::Sym || sym.width != 1 {
                        return None;
                    }
                    let v = *variables.entry(leaf).or_insert_with(|| {
                        let v = sat.new_var();
                        symbols.push(SymbolId(sym.a));
                        if let Some(bits) = cx.declared_at(leaf) {
                            // A nonempty declaration on a one-bit symbol fixes it.
                            sat.add_clause(&[sat::Lit::new(v, !bits.known_one().is_zero())]);
                        }
                        v
                    });
                    lits.push(sat::Lit::new(v, positive));
                }
                sat.add_clause(&lits);
            }
        }
        (clauses >= MIN).then_some(Self { sat, symbols })
    }
}

pub(crate) fn search(
    sat: &mut Relay,
    total: Limits,
    deadline: Option<Deadline<'_>>,
) -> sat::Answer {
    let Some(d) = deadline else {
        return sat.solve_within(total);
    };
    let start = sat.propagations();
    let initial_conflicts = sat.conflicts();
    loop {
        let limits = Limits {
            conflicts: total
                .conflicts
                .saturating_sub(sat.conflicts() - initial_conflicts)
                .min(SLICE_CONFLICTS),
            propagations: total
                .propagations
                .saturating_sub(sat.propagations() - start)
                .min(SLICE_PROPAGATIONS),
        };
        if limits.conflicts == 0 || limits.propagations == 0 || d.clock.now_ticks() >= d.at {
            return sat::Answer::Unknown;
        }
        match sat.solve_within(limits) {
            sat::Answer::Unknown => {}
            done => return done,
        }
    }
}

pub(super) fn attempt(
    cx: &mut Context,
    es: &[Expr],
    cfg: &Config,
    handover: Option<Handover>,
    deadline: Option<Deadline<'_>>,
) -> Result<Option<(IncrementalAnswer, Tier)>, Error> {
    if cfg.certificate || cfg.max_conflicts == 0 || cfg.max_propagations == 0 {
        return Ok(None);
    }
    let Some(cnf) = Clauses::read(cx, es, cfg.max_nodes, deadline) else {
        return Ok(None);
    };
    let answer = if cfg.simplify {
        let mut meter = crate::engine::budget::Meter::new(cfg.simplify_budget, deadline);
        allocation::trial(&cnf.sat, &mut meter, cfg.limits())
    } else {
        None
    };
    let tier = if answer.is_some() {
        Tier::Simplifier
    } else {
        Tier::Search
    };
    let mut sat = Relay::new(cnf.sat, handover);
    Ok(Some((
        match answer.unwrap_or_else(|| search(&mut sat, cfg.limits(), deadline)) {
            sat::Answer::Sat(values) => {
                let model: Model = cnf
                    .symbols
                    .into_iter()
                    .zip(values)
                    .map(|(id, b)| {
                        (
                            cx.symbol_key(id).expect("active symbol").clone(),
                            BitVec::from_bool(b),
                        )
                    })
                    .collect();
                if !holds(cx, es, &model)? {
                    return Ok(None);
                }
                IncrementalAnswer::Sat(model)
            }
            sat::Answer::Unsat => IncrementalAnswer::Unsat((0..es.len()).collect()),
            sat::Answer::Unknown => {
                let why = if deadline.is_some_and(|d| d.clock.now_ticks() >= d.at) {
                    Unknown::Deadline
                } else {
                    Unknown::Budget {
                        conflicts: sat.conflicts(),
                        propagations: sat.propagations(),
                    }
                };
                IncrementalAnswer::Unknown(why)
            }
        },
        tier,
    )))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solve::{DecidedBy, Solver, Status};
    use crate::{BinOp, KnownBits, UnOp, Width};

    #[test]
    fn clausal_search_agrees_with_full_boolean_tables() -> Result<(), Error> {
        let mut cx = Context::new();
        let vars: Vec<_> = (0..7)
            .map(|k| cx.symbol(k as u64, Width::W1))
            .collect::<Result<_, _>>()?;
        let mut rng = crate::testutil::Rng(900);
        for case in 0..192 {
            let mut es = Vec::new();
            while es.len() < 48 {
                let mut ids = [0, 1, 2, 3, 4, 5, 6];
                for i in 0..3 {
                    ids.swap(i, i + rng.below(7 - i as u64) as usize);
                }
                let mut clause = cx.bool(false)?;
                for &j in &ids[..3] {
                    let mut lit = vars[j];
                    if rng.chance(1, 2) {
                        lit = cx.un(UnOp::Not, lit)?;
                    }
                    clause = cx.bin(BinOp::Or, clause, lit)?;
                }
                if !es.contains(&clause) {
                    es.push(clause);
                }
            }
            let mut sat = false;
            for bits in 0..128 {
                let env: Model = (0..7)
                    .map(|k| ((k as u64).into(), BitVec::from_bool(bits & (1 << k) != 0)))
                    .collect();
                if cx.eval(&es, &env[..])?.iter().all(|v| !v.is_zero()) {
                    sat = true;
                    break;
                }
            }
            if case % 2 == 0 {
                es = vec![super::super::conjunction(&mut cx, &es)?];
            }
            match attempt(&mut cx, &es, &Config::default(), None, None)? {
                Some((IncrementalAnswer::Sat(m), _)) => {
                    assert!(sat, "case {case}");
                    assert!(cx.eval(&es, &m[..])?.iter().all(|v| !v.is_zero()));
                }
                Some((IncrementalAnswer::Unsat(_), _)) => assert!(!sat, "case {case}"),
                other => panic!("missing clausal answer for {case}: {other:?}"),
            }
        }
        Ok(())
    }

    #[test]
    fn assumptions_declarations_and_shared_clause_prefixes_are_local() -> Result<(), Error> {
        let mut cx = Context::new();
        let mut solver = Solver::new(super::super::Config::default().with_probes(0));
        let x = cx.symbol("x", Width::W1)?;
        let y = cx.symbol("y", Width::W1)?;
        let either = cx.bin(BinOp::Or, x, y)?;
        for k in 0..48u64 {
            let z = cx.symbol(k, Width::W1)?;
            let clause = cx.bin(BinOp::Or, either, z)?;
            solver.assert(&cx, clause)?;
            let neg = cx.un(UnOp::Not, z)?;
            solver.assert(&cx, neg)?;
        }
        let nx = cx.un(UnOp::Not, x)?;
        let ny = cx.un(UnOp::Not, y)?;
        assert_eq!(solver.check_assuming(&mut cx, &[nx, ny])?, Status::Unsat);
        assert_eq!(solver.decided_by(), Some(DecidedBy::Clauses));
        assert_eq!(solver.check_assuming(&mut cx, &[nx])?, Status::Sat);
        assert_eq!(solver.value(&mut cx, y)?, Some(BitVec::from_bool(true)));
        cx.declare_known(y, KnownBits::constant(&BitVec::from_bool(false)))?;
        assert_eq!(solver.check_assuming(&mut cx, &[nx])?, Status::Unsat);
        assert_eq!(solver.check(&mut cx)?, Status::Sat);
        assert_eq!(solver.value(&mut cx, x)?, Some(BitVec::from_bool(true)));
        let mut es = solver.assertions().to_vec();
        assert!(Clauses::read(&cx, &es, 3, None).is_none());
        let both = cx.bin(BinOp::And, x, y)?;
        let z = cx.symbol(0u64, Width::W1)?;
        es.push(cx.bin(BinOp::Or, both, z)?);
        assert!(Clauses::read(&cx, &es, 10000, None).is_none());
        Ok(())
    }

    #[test]
    fn overlapping_allocations_are_local_to_one_check() -> Result<(), Error> {
        let mut cx = Context::new();
        let vars: Vec<_> = (0..24u64)
            .map(|k| cx.symbol(k, Width::W1))
            .collect::<Result<_, _>>()?;
        let mut es = Vec::new();
        for &[x, y] in vars.as_chunks::<2>().0 {
            es.push(cx.bin(BinOp::Or, x, y)?);
        }
        // Two independent pairs of resource components exceed the direct
        // clause threshold, with a choice of two assignments for each pair.
        for start in [0, 12] {
            for side in 0..2 {
                for i in 0..3 {
                    for j in 3..6 {
                        let a = cx.un(UnOp::Not, vars[start + 2 * i + side])?;
                        let b = cx.un(UnOp::Not, vars[start + 2 * j + side])?;
                        es.push(cx.bin(BinOp::Or, a, b)?);
                    }
                }
            }
        }
        let cfg = Config::default();
        assert!(matches!(
            attempt(&mut cx, &es, &cfg, None, None)?,
            Some((IncrementalAnswer::Sat(_), Tier::Simplifier))
        ));
        assert!(attempt(&mut cx, &es, &cfg.with_certificate(true), None, None)?.is_none());
        let tiny = cfg.with_simplify_budget(crate::engine::Budget::ZERO);
        assert!(matches!(
            attempt(&mut cx, &es, &tiny, None, None)?,
            Some((IncrementalAnswer::Sat(_), Tier::Search))
        ));
        let mut solver = Solver::new(
            super::super::Config::default()
                .with_probes(0)
                .with_slice(false),
        );
        for &e in &es {
            solver.assert(&cx, e)?;
        }
        assert_eq!(solver.check(&mut cx)?, Status::Sat);
        let x = vars[0];
        let nx = cx.un(UnOp::Not, x)?;
        let ny = cx.un(UnOp::Not, vars[1])?;
        assert_eq!(solver.check_assuming(&mut cx, &[nx, ny])?, Status::Unsat);
        for (lit, expected) in [(x, true), (nx, false)] {
            assert_eq!(solver.check_assuming(&mut cx, &[lit])?, Status::Sat);
            assert_eq!(solver.value(&mut cx, x)?, Some(BitVec::from_bool(expected)));
        }
        solver.push();
        solver.assert(&cx, nx)?;
        assert_eq!(solver.check_assuming(&mut cx, &[x])?, Status::Unsat);
        solver.pop(1)?;
        assert_eq!(solver.check_assuming(&mut cx, &[x])?, Status::Sat);
        Ok(())
    }
}
