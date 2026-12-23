//! A small word-level trial before building a search circuit or linking the
//! full simplifier. On a miss, keep the original goal, including its scope.
use super::{Config, Context, Error, Expr, OpCode, split};

mod arithmetic;
mod counts;
mod division;
mod identity;
mod product;

fn bit(op: OpCode) -> u128 {
    1u128 << op as u8
}

/// One round can recover counts and rotations from SMT-LIB encodings and
/// fold their comparisons. Accept only complete unconditional constants.
pub(crate) fn constant(
    cx: &mut Context,
    id: u32,
    cfg: &Config,
    allowance: &mut crate::engine::Allowance,
    deadline: Option<crate::engine::Deadline<'_>>,
) -> Result<Option<bool>, Error> {
    use crate::engine::{Budget, End, Engine, Phase, Run, Sharing, Strategy};
    use OpCode::*;
    const FUEL: u64 = 2048;
    const MAX_TREE: u32 = 1024;
    const SHARE: u64 = 16;
    // A partial allowance already covers small native predicates.
    // Reserve the full trial only for larger, lowered SMT terms.
    const MIN_FUEL: u64 = 256;
    let input = cx.meta[id as usize];
    if cfg.certificate
        || !cfg.simplify
        || allowance.remaining().node_visits < MIN_FUEL * SHARE
        || input.tree > MAX_TREE && input.ops & bit(Select) == 0
        // The core bit-vector operations precede extension calls, floats
        // and arrays in the operator mask.
        || input.ops >= bit(Ext1o0)
    {
        return Ok(None);
    }
    // A conservative profitability test on cached op sets. Only the passes
    // determine whether a reduction applies.
    let candidate = |i, nested| {
        let n = cx.node(i);
        let ops = cx.meta[i as usize].ops;
        let has = |op| ops & bit(op) != 0;
        if nested
            && (has(UDiv) && has(URem) || has(SDiv) && has(SRem))
            && (matches!(n.op, And | Or)
                || matches!(n.op, Eq | Ne) && matches!(cx.node(n.a).op, Or | Concat))
        {
            return true;
        }
        if !matches!(n.op, Eq | Ne | Ule | Ult | Slt | Sle) || cx.wid(n.a) <= 1 {
            return false;
        }
        let count = |x: u32| {
            let set = cx.meta[x as usize].ops;
            let fields = bit(Add) | bit(Extract) | bit(Zext);
            let term = |i| {
                let t = cx.node(i);
                t.op == Add || t.op == Zext && cx.wid(t.a) == 1
            };
            let sum = cx.node(x);
            set & bit(Popcnt) != 0
                || set & fields == fields && sum.op == Add && term(sum.a) && term(sum.b)
        };
        count(n.a) && count(n.b)
            || nested
                && matches!(n.op, Eq | Ne)
                && (has(Xor) && (has(RotL) || has(RotR) || has(Shl) && has(LShr))
                    || has(Mul)
                        && cx.node(n.a).op != Sym
                        && cx.node(n.b).op != Sym
                        && (has(Add) || has(Sub) || has(And) || has(Or) || has(Xor)))
    };
    let n = cx.node(id);
    let p = if n.op == Not { n.a } else { id };
    let n = cx.node(p);
    if input.ops & (bit(UDiv) | bit(URem)) != 0
        && let Some(answer) = division::constant(cx, p, allowance)
    {
        return Ok(Some(answer ^ (p != id)));
    }
    if input.tree <= MAX_TREE
        && input.ops & bit(Mul) != 0
        && (arithmetic::reconstructed(cx, p, allowance)
            || product::same(cx, p, allowance)
            || crate::engine::pass::polynomial_identity(cx, p, allowance))
    {
        return Ok(Some(matches!(n.op, Eq | Ule | Sle) ^ (p != id)));
    }
    let worth_it = match n.op {
        Or | And => crate::engine::pass::directed_zero_pair(cx, p),
        Eq | Ne if cx.wid(n.a) == 1 => candidate(n.a, true) || candidate(n.b, true),
        Eq | Ne if input.ops & bit(Ctz) != 0 => {
            // A word-valued count compared with another count, a clipped
            // sum, or a sum limited by its remaining headroom.
            let observed = |i, other| {
                let t = cx.node(i);
                t.op == Ctz
                    && matches!(cx.node(t.a).op, Neg | Mul | Shl | Sub | Xor | Or)
                    && matches!(cx.node(other).op, Ctz | Select | Add)
            };
            observed(n.a, n.b) || observed(n.b, n.a)
        }
        Ule | Ult | Slt | Sle => candidate(p, false),
        _ => false,
    };
    // Only the read-only scan gets a larger tree cap. The compact predicate
    // and the usual trial share the original work limits. Never substitute
    // a partly recovered goal into the caller's assertions.
    let lowered = input.ops & bit(Select) != 0 && counts::candidate(cx, n, input.tree);
    let ordinary = worth_it && input.tree <= MAX_TREE;
    let proposed = if input.ops & bit(Mul) != 0 && input.tree <= counts::MAX_TREE {
        identity::Trial::candidate(cx, n)
    } else {
        None
    };
    if !ordinary && !lowered && proposed.is_none() {
        return Ok(None);
    }
    let mut budget = split::share(&allowance.remaining(), SHARE).min(&Budget::fuel(FUEL));
    if ordinary && matches!(n.op, Or | And) && cx.wid(cx.node(n.a).a) > 64 {
        let mut meter = crate::engine::budget::Meter::new(budget, deadline);
        let result = crate::engine::pass::try_wide_pair(cx, p, &mut meter);
        allowance.spend(&meter.spent);
        if let std::ops::ControlFlow::Break(value) = result {
            return Ok(value.map(|v| v ^ (p != id)));
        }
        budget = budget.saturating_sub(&meter.spent);
    }
    if let Some(trial) = proposed {
        let mut meter = crate::engine::budget::Meter::new(budget, deadline);
        let result = trial.check(cx, &mut meter);
        allowance.spend(&meter.spent);
        budget = budget.saturating_sub(&meter.spent);
        if let Some(value) = result {
            return Ok(Some(value ^ (p != id)));
        }
        if !ordinary && !lowered {
            return Ok(None);
        }
    }
    let goal = if lowered {
        match counts::recover(cx, n, p != id, &mut budget, allowance, deadline)? {
            Some(i) if cx.meta[i as usize].tree <= MAX_TREE => i,
            _ if ordinary => id,
            _ => return Ok(None),
        }
    } else {
        id
    };
    static FOLD: std::sync::LazyLock<Engine> = std::sync::LazyLock::new(|| {
        let strategy = Strategy::new(
            "predicates",
            vec![Phase::Linear, Phase::Shuffle, Phase::Compares],
        )
        .with_sharing(Sharing::Ignored)
        .with_max_rounds(1);
        Engine::builder()
            .strategy(strategy)
            .build()
            .expect("fixed passes")
    });
    let run = Run {
        per_call: budget,
        allowance: Some(allowance),
        deadline,
        ..Default::default()
    };
    let out = FOLD.run(cx, &[cx.handle(goal)], run)?.roots[0];
    if out.end != End::Completed || (!out.changed && goal == id) || !out.relies_on.is_none() {
        return Ok(None);
    }
    Ok(cx.as_const(out.expr)?.map(|v| !v.is_zero()))
}

/// Identify a contradictory subset of the original counterexample
/// clauses. A failed trial leaves the unsimplified clauses available.
pub(super) fn conflict(
    cx: &Context,
    ops: u128,
    units: &[u32],
    external: &[u32],
    allowance: &mut crate::engine::Allowance,
) -> Option<Vec<usize>> {
    crate::engine::pass::div_rem_conflict(cx, ops, units, external, allowance)
        .or_else(|| crate::engine::pass::polynomial_conflict(cx, units, external, allowance))
        .or_else(|| arithmetic::conflict(cx, ops, units, external, allowance))
}

/// Original indices of contradictory assertions before incremental
/// search. Larger slices get the prover's ordinary clause pass.
pub(crate) fn early_core(
    cx: &mut Context,
    assertions: &[Expr],
    cfg: &Config,
    allowance: &mut crate::engine::Allowance,
    deadline: Option<crate::engine::Deadline<'_>>,
) -> Result<Option<Vec<usize>>, Error> {
    const MAX_CLAUSES: usize = 16;
    if cfg.certificate || !cfg.simplify {
        return Ok(None);
    }
    if let [e] = assertions {
        let value = constant(cx, e.index(), cfg, allowance, deadline)?;
        return Ok((value == Some(false)).then(|| vec![0]));
    }
    if !(2..=MAX_CLAUSES).contains(&assertions.len()) {
        return Ok(None);
    }
    let mut ids = [0; MAX_CLAUSES];
    let mut ops = 0;
    for (i, &e) in assertions.iter().enumerate() {
        ids[i] = e.index();
        ops |= cx.meta[ids[i] as usize].ops;
    }
    Ok(conflict(cx, ops, &ids[..assertions.len()], &[], allowance))
}
