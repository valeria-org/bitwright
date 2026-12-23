//! Expose equations that define a symbol in both branches of a conditional.
//!
//! The conjunction of the extracted equations and the conditional over the
//! unpaired predicates is equivalent to the original assertion. A branch that
//! omits an assignment leaves the corresponding variable free on that path.

use super::conjunction;
use crate::{BinOp, CmpOp, Context, Error, Expr, UnOp, View};

/// Limit expansion of shared subgraphs and the search for matches across arms.
/// A remaining subtree or unmatched predicate stays intact.
pub(super) const SLICE_WORK: usize = 16384;
const MAX_DEPTH: usize = 16;

/// Look for a word mismatch and multiple conditional assertions.
/// The test is only a cost heuristic. The refutation uses all residual
/// constraints and a single interpretation of each Boolean input.
pub(super) fn network(cx: &Context, es: &[Expr]) -> bool {
    use crate::expr::OpCode;
    if !(3..=4096).contains(&es.len()) {
        return false;
    }
    let mut guards = 0;
    let mut mismatch = false;
    for e in es {
        let n = cx.node(e.index());
        guards += usize::from(n.op == OpCode::Select);
        mismatch |= n.op == OpCode::Ne && cx.wid(n.a) > 1;
        if mismatch && guards >= 2 {
            return true;
        }
    }
    false
}

pub(super) fn flatten(cx: &mut Context, assertions: &[Expr]) -> Result<Vec<Expr>, Error> {
    let mut out = Vec::with_capacity(assertions.len());
    let mut seen = std::collections::HashSet::new();
    let mut stack: Vec<_> = assertions.iter().rev().copied().collect();
    while let Some(e) = stack.pop() {
        match cx.view(e)? {
            // Visit each shared conjunction once, even in a diamond-shaped DAG.
            View::Bin(BinOp::And, a, b) => {
                if seen.insert(e) {
                    stack.extend([b, a]);
                }
            }
            _ => out.push(e),
        }
    }
    Ok(out)
}

/// Try after substituting earlier definitions. This distinguishes
/// unknown outputs from the variables already fixed by other equations.
pub(super) fn extract(
    cx: &mut Context,
    e: Expr,
    work: &mut usize,
) -> Result<Option<Vec<Expr>>, Error> {
    if *work == 0 || !matches!(cx.view(e)?, View::Select { .. }) {
        return Ok(None);
    }
    let result = parts(cx, e, MAX_DEPTH, work)?;
    Ok((result != [e]).then_some(result))
}

fn equation(cx: &mut Context, e: Expr) -> Result<Option<(Expr, Expr)>, Error> {
    Ok(match cx.view(e)? {
        View::Cmp(CmpOp::Eq, a, b) => Some((a, b)),
        View::Sym(_) => Some((e, cx.bool(true)?)),
        View::Un(UnOp::Not, a) if matches!(cx.view(a)?, View::Sym(_)) => Some((a, cx.bool(false)?)),
        _ => None,
    })
}

fn parts(cx: &mut Context, e: Expr, depth: usize, work: &mut usize) -> Result<Vec<Expr>, Error> {
    if depth == 0 || *work == 0 {
        return Ok(vec![e]);
    }
    *work -= 1;
    let (cond, then, els) = match cx.view(e)? {
        View::Bin(BinOp::And, l, r) => {
            let mut list = parts(cx, l, depth - 1, work)?;
            list.extend(parts(cx, r, depth - 1, work)?);
            return Ok(list);
        }
        View::Select { cond, then, els } => (cond, then, els),
        _ => return Ok(vec![e]),
    };
    let left = parts(cx, then, depth - 1, work)?;
    let mut right = parts(cx, els, depth - 1, work)?;
    let mut equations = Vec::new();
    let mut rest = Vec::new();
    'next: for p in left {
        if *work > 0
            && let Some((a, b)) = equation(cx, p)?
        {
            for i in 0..right.len() {
                if *work == 0 {
                    break;
                }
                *work -= 1;
                let Some((c, d)) = equation(cx, right[i])? else {
                    continue;
                };
                for (symbol, yes) in [(a, b), (b, a)] {
                    if (symbol == c || symbol == d) && matches!(cx.view(symbol)?, View::Sym(_)) {
                        let no = if symbol == c { d } else { c };
                        let value = cx.select(cond, yes, no)?;
                        equations.push(cx.eq(symbol, value)?);
                        right.swap_remove(i);
                        continue 'next;
                    }
                }
            }
        }
        rest.push(p);
    }
    if equations.is_empty() {
        return Ok(vec![e]);
    }
    if !rest.is_empty() || !right.is_empty() {
        let yes = conjunction(cx, &rest)?;
        let no = conjunction(cx, &right)?;
        equations.push(cx.select(cond, yes, no)?);
    }
    Ok(equations)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solve::{Config, Solver, Status, eval_in, holds};
    use crate::{BitVec, Width};

    #[test]
    fn guarded_equalities_preserve_every_assignment_even_at_the_cutoff() {
        let mut cx = Context::new();
        let cond = cx.symbol("c", Width::W1).unwrap();
        let gate = cx.symbol("b", Width::W1).unwrap();
        let flag = cx.symbol("flag", Width::W1).unwrap();
        let x = cx.symbol("x", Width::W8).unwrap();
        let y = cx.symbol("y", Width::W8).unwrap();
        let one = cx.constant_u64(Width::W8, 1).unwrap();
        let two = cx.constant_u64(Width::W8, 2).unwrap();
        let eq = cx.eq(x, y).unwrap();
        let ex = cx.eq(one, x).unwrap();
        let ey = cx.eq(y, two).unwrap();
        let not_flag = cx.not(flag).unwrap();
        let pair = cx.and(ex, ey).unwrap();
        let partial = cx.and(eq, flag).unwrap();
        let opposite = cx.and(not_flag, pair).unwrap();
        let branch = cx.select(gate, partial, opposite).unwrap();
        let repeated = cx.and(ex, eq).unwrap();
        let root = cx.select(cond, branch, repeated).unwrap();
        let mut variants = vec![root];
        for mut work in 0..=48 {
            let ps = parts(&mut cx, root, MAX_DEPTH, &mut work).unwrap();
            variants.push(conjunction(&mut cx, &ps).unwrap());
        }
        let outputs = extract(&mut cx, branch, &mut 2048).unwrap().unwrap();
        assert_eq!(outputs.len(), 3);
        for bits in 0u8..128 {
            let mut env = Vec::new();
            for (shift, key) in ["c", "b", "flag"].into_iter().enumerate() {
                env.push((key.into(), BitVec::from_bool(bits & (1 << shift) != 0)));
            }
            for (shift, key) in [(3u8, "x"), (5u8, "y")] {
                env.push((
                    key.into(),
                    BitVec::from_u64(Width::W8, u64::from((bits >> shift) & 3)).unwrap(),
                ));
            }
            let values = eval_in(&mut cx, &variants, &env).unwrap();
            assert!(values.iter().all(|v| v == &values[0]), "input {bits}");
        }
    }

    #[test]
    fn guarded_outputs_reconstruct_models_and_refute_mismatches() {
        let mut cx = Context::new();
        let c = cx.symbol("c", Width::W1).unwrap();
        let x = cx.symbol("x", Width::W32).unwrap();
        let y = cx.symbol("y", Width::W32).unwrap();
        let a = cx.symbol("a", Width::W32).unwrap();
        let b = cx.symbol("b", Width::W32).unwrap();
        let ax = cx.eq(a, x).unwrap();
        let ay = cx.eq(a, y).unwrap();
        let bx = cx.eq(x, b).unwrap();
        let by = cx.eq(y, b).unwrap();
        let first = cx.select(c, ax, ay).unwrap();
        let second = cx.select(c, bx, by).unwrap();
        let different = cx.ne(a, b).unwrap();
        let mut solver = Solver::new(Config::default().with_quick(None).with_probes(0));
        for p in [first, second] {
            solver.assert(&cx, p).unwrap();
        }
        solver.push();
        solver.assert(&cx, different).unwrap();
        assert_eq!(solver.check(&mut cx).unwrap(), Status::Unsat);
        solver.pop(1).unwrap();
        let one = cx.constant_u64(Width::W32, 1).unwrap();
        let required = cx.eq(a, one).unwrap();
        solver.assert(&cx, required).unwrap();
        assert_eq!(solver.check(&mut cx).unwrap(), Status::Sat);
        assert!(holds(&mut cx, &[first, second, required], solver.model().unwrap()).unwrap());
    }
}
