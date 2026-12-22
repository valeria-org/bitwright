//! One Boolean search encoding for both difference and general linear arithmetic.
use super::{Context, Expr, Unknown, Work};
use crate::{BitVec, SymbolKey, hash::IdMap, prove::sat};

use crate::hash::IdSet;
use crate::prove::{
    aig::{Aig, Cnf},
    blast::Bits,
};

/// Only a growing set of integer difference constraints can resume this
/// circuit. Every old SAT variable keeps its meaning. New occurrences
/// may add a polarity to an atom but never remove an old implication.
pub(super) struct Saved {
    graph: Aig,
    bits: IdMap<u32, Bits>,
    inputs: Vec<(u32, Bits)>,
    cnf: Cnf,
    asserted: IdSet<u32>,
    pub(super) sat: Option<sat::Solver>,
}

pub(super) struct Encoding {
    pub(super) sat: sat::Solver,
    /// For each SAT literal, the bound required when it becomes true.
    /// The flag chooses an atom's complement.
    pub(super) bounds: Vec<Option<(usize, bool)>>,
    pub(super) symbols: Vec<(SymbolKey, sat::Lit)>,
}

pub(super) fn model(symbols: &[(SymbolKey, sat::Lit)], bits: &[bool]) -> Vec<(SymbolKey, BitVec)> {
    symbols
        .iter()
        .map(|(key, l)| {
            (
                key.clone(),
                BitVec::from_bool(bits[l.var() as usize] != l.is_neg()),
            )
        })
        .collect()
}

/// A positive-only atom can become true when evaluating the final
/// arithmetic model, even if SAT didn't request it. This preserves truth
/// by monotonicity. The dual holds for a negative-only atom. A shared
/// subterm reachable with both signs needs both implications.
fn polarities(cx: &super::Context, roots: &[u32], order: &[u32]) -> IdMap<u32, u8> {
    use crate::expr::OpCode;
    let mut signs = IdMap::default();
    for &r in roots {
        signs.insert(r, 1);
    }
    for &v in order.iter().rev() {
        let n = cx.node(v);
        let sign = signs[&v];
        let child = match n.op {
            OpCode::Or | OpCode::And => sign,
            OpCode::Not => ((sign & 1) << 1) | (sign >> 1),
            _ => 3,
        };
        for u in n.children() {
            *signs.entry(u).or_default() |= child;
        }
    }
    signs
}

#[derive(Clone, Copy)]
pub(super) enum Mode {
    Check,
    Incremental,
    /// Successive product refinements add many related sign guards.
    /// Keep their shared subexpressions and branching signals.
    Relaxation,
}

pub(super) fn encode<T>(
    cx: &mut Context,
    ps: &[Expr],
    active: &[(T, Expr)],
    work: &mut Work<'_>,
    cap: usize,
    mode: Mode,
) -> Result<Option<Encoding>, Unknown> {
    use crate::expr::OpCode;
    use crate::prove::Blaster;
    let nodes: Vec<_> = ps.iter().map(|p| p.index()).collect();
    let order = cx.post_order_ids(&nodes);
    if order.len() > cap
        || order.iter().any(|&v| {
            let node = cx.node(v);
            node.width != 1
                || !matches!(
                    node.op,
                    OpCode::Const
                        | OpCode::Sym
                        | OpCode::Not
                        | OpCode::And
                        | OpCode::Or
                        | OpCode::Xor
                        | OpCode::Eq
                        | OpCode::Ne
                        | OpCode::Select
                )
        })
    {
        return Ok(None);
    }
    work.charge(order.len())?;
    let signs = polarities(cx, &nodes, &order);
    let keep = matches!(mode, Mode::Incremental) && work.incremental;
    if !keep
        && !matches!(mode, Mode::Relaxation)
        && order.len() >= 128
        && nodes.len() >= 32
        && let Some(e) = direct(cx, &nodes, &order, &signs, active, work, cap)?
    {
        return Ok(Some(e));
    }
    let mut asserted = IdSet::default();
    let mut resume = None;
    let mut b = if keep && let Some(previous) = work.circuit.take() {
        let Saved {
            graph,
            bits,
            inputs,
            cnf,
            asserted: old,
            sat,
        } = *previous;
        let current: IdSet<_> = nodes.iter().copied().collect();
        if old.is_subset(&current)
            && let Some(sat) = sat
        {
            resume = Some((sat, cnf));
            asserted = old;
            Blaster::resume(cx, graph, bits, inputs, vec![], Default::default(), cap)
        } else {
            Blaster::new(cx, cap)
        }
    } else {
        Blaster::new(cx, cap)
    };
    let mut roots = Vec::new();
    for &v in &nodes {
        roots.push(b.blast(v).map_err(|_| work.budget())?[0]);
    }
    // Even an input that was folded out of the circuit must have a
    // consistent value in the arithmetic assignment and the Boolean model.
    roots.extend(b.symbols.iter().map(|(_, bits)| bits[0]));
    let (mut sat, mut cnf) = if let Some((mut sat, mut cnf)) = resume {
        cnf.extend(&b.g, &roots, &mut sat, false);
        (sat, cnf)
    } else {
        let mut sat = sat::Solver::new();
        let cnf = Cnf::encode(&b.g, &roots, &mut sat, false);
        (sat, cnf)
    };
    for (&id, &r) in nodes.iter().zip(&roots) {
        if !keep || asserted.insert(id) {
            cnf.assert(r, &mut sat);
        }
    }
    if b.symbols.iter().any(|(_, bits)| bits[0] < 2) {
        return Ok(None);
    }
    let signals = b.symbols.iter().map(|(id, bits)| (*id, cnf.lit(bits[0])));
    let encoding = bind(b.cx, sat, signals, active, &signs);
    if keep {
        let (graph, bits, inputs, _, _, _) = b.into_parts();
        work.circuit = Some(Box::new(Saved {
            graph,
            bits,
            inputs,
            cnf,
            asserted,
            sat: None,
        }));
    }
    Ok(encoding)
}

/// Bind the literals from either encoder to the same arithmetic bounds
/// and public Boolean symbols. A symbol with both polarities needs both
/// implications, even when some of its occurrences have been folded.
fn bind<T>(
    cx: &Context,
    sat: sat::Solver,
    signals: impl Iterator<Item = (u32, sat::Lit)>,
    active: &[(T, Expr)],
    signs: &IdMap<u32, u8>,
) -> Option<Encoding> {
    let atoms: IdMap<_, _> = active
        .iter()
        .enumerate()
        .map(|(i, (_, v))| (v.index(), i))
        .collect();
    let mut bounds = vec![None; 2 * sat.num_vars() as usize];
    let mut symbols = Vec::new();
    for (id, l) in signals {
        if let Some(&i) = atoms.get(&id) {
            if bounds[l.0 as usize].is_some() || bounds[(!l).0 as usize].is_some() {
                return None;
            }
            let sign = signs[&id];
            if sign & 1 != 0 {
                bounds[l.0 as usize] = Some((i, false));
            }
            if sign & 2 != 0 {
                bounds[(!l).0 as usize] = Some((i, true));
            }
        } else {
            let key = cx.symbol_key(crate::SymbolId(cx.node(id).a))?;
            symbols.push((key.clone(), l));
        }
    }
    Some(Encoding {
        sat,
        bounds,
        symbols,
    })
}

/// Large groups of clauses otherwise acquire one SAT variable for
/// every intermediate disjunction. Split top-level conjunctions, then
/// distribute only a few nested conjunctions per clause (in particular
/// equality encoded as two bounds). A shared subgraph can expand
/// exponentially, so bound the total traversal and every queued copy.
/// Abandon the private solver on overflow. A deadline or a shared work
/// limit instead stops the whole check.
fn direct<T>(
    cx: &Context,
    roots: &[u32],
    order: &[u32],
    signs: &IdMap<u32, u8>,
    active: &[(T, Expr)],
    work: &mut Work<'_>,
    cap: usize,
) -> Result<Option<Encoding>, Unknown> {
    use crate::expr::OpCode;
    use sat::Lit;
    let mut left = cap.min(order.len().saturating_mul(16)).min(500_000);
    let mut sat = sat::Solver::new();
    let top = Lit::pos(sat.new_var());
    sat.add_clause(&[top]);
    let mut signals = Vec::new();
    let mut map = IdMap::default();
    for &id in order {
        let n = cx.node(id);
        match n.op {
            OpCode::Sym => {
                let l = Lit::pos(sat.new_var());
                map.insert(id, l);
                signals.push((id, l));
            }
            OpCode::Const => {
                let Some(c) = cx.const_val(id) else {
                    return Ok(None);
                };
                map.insert(id, if c.is_zero() { !top } else { top });
            }
            OpCode::Not | OpCode::And | OpCode::Or => {}
            _ => return Ok(None),
        }
    }
    let mut stack: Vec<_> = roots.iter().rev().map(|&i| (i, true)).collect();
    let mut queue = Vec::new();
    let mut todo = Vec::new();
    let mut clause = Vec::new();
    while let Some((id, pos)) = stack.pop() {
        if left == 0 {
            return Ok(None);
        }
        left -= 1;
        work.step()?;
        let n = cx.node(id);
        match n.op {
            OpCode::Not => {
                stack.push((n.a, !pos));
                continue;
            }
            OpCode::And | OpCode::Or if (n.op == OpCode::And) == pos => {
                stack.extend([(n.b, pos), (n.a, pos)]);
                continue;
            }
            _ => {}
        }
        let mut splits = 0;
        todo.push((id, pos));
        clause.clear();
        loop {
            while let Some((v, p)) = todo.pop() {
                if left == 0 {
                    return Ok(None);
                }
                left -= 1;
                work.step()?;
                let e = cx.node(v);
                match e.op {
                    OpCode::Not => todo.push((e.a, !p)),
                    OpCode::And | OpCode::Or if (e.op == OpCode::Or) == p => {
                        todo.extend([(e.b, p), (e.a, p)])
                    }
                    OpCode::And | OpCode::Or => {
                        let cost = todo.len() + clause.len() + 1;
                        if splits >= 15 || queue.len() >= 4 || left < cost {
                            return Ok(None);
                        }
                        splits += 1;
                        left -= cost;
                        work.charge(cost)?;
                        let mut other = todo.clone();
                        other.push((e.b, p));
                        queue.push((other, clause.clone()));
                        todo.push((e.a, p));
                    }
                    _ => {
                        let l = map[&v];
                        clause.push(if p { l } else { !l });
                    }
                }
            }
            sat.add_clause(&clause);
            let Some(branch) = queue.pop() else { break };
            (todo, clause) = branch;
        }
    }
    Ok(bind(cx, sat, signals.into_iter(), active, signs))
}

/// A guard and its negation can enforce different bounds on the
/// same expression. Both branches imply the weaker bound. Assert
/// its existing literal before exploring any decisions. Each exact
/// interpretation satisfies this extra unit, also when the Boolean
/// encoder only needs one polarity of a comparison.
///
/// The caller supplies a key identifying the expression and direction
/// of the inequality. A fact must represent the comparison itself,
/// not just an arbitrary consequence of the corresponding literal.
pub(super) fn common_bounds<T: Copy, K: Eq + core::hash::Hash>(
    sat: &mut sat::Solver,
    facts: &[Option<T>],
    key: impl Fn(T) -> K,
    weaker: impl Fn(T, T) -> bool,
    work: &mut Work<'_>,
) -> Result<(), Unknown> {
    use sat::Lit;
    // Stamp entries with their guard so a large implication list
    // encountered once does not make every later reset expensive.
    let mut positive = IdMap::<K, (u32, T, Lit)>::default();
    let mut implied = IdSet::default();
    let mut units = Vec::new();
    work.charge(sat.num_vars() as usize)?;
    for v in 0..sat.num_vars() {
        let l = Lit::pos(v);
        let mut any = false;
        for p in std::iter::once(l).chain(sat.binary_implications(l)) {
            work.step()?;
            if let Some(e) = facts[p.0 as usize] {
                any = true;
                let b = positive.entry(key(e)).or_insert((v, e, p));
                if b.0 != v || weaker(b.1, e) {
                    *b = (v, e, p);
                }
            }
        }
        if !any {
            continue;
        }
        for p in std::iter::once(!l).chain(sat.binary_implications(!l)) {
            work.step()?;
            if let Some(e) = facts[p.0 as usize]
                && let Some(&(stamp, w, q)) = positive.get(&key(e))
                && stamp == v
            {
                let u = if weaker(e, w) { p } else { q };
                if implied.insert(u) {
                    units.push(u);
                }
            }
        }
    }
    for u in units {
        let start = sat.propagations;
        let consistent = sat.add_clause(&[u]);
        work.charge((sat.propagations - start) as usize + 1)?;
        if !consistent {
            break;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BinOp, UnOp, Width, testutil::Rng};

    #[test]
    fn distributed_signed_clauses_match_truth_tables() {
        let mut rng = Rng(138491);
        let mut count = 0;
        for _ in 0..400 {
            let mut cx = Context::new();
            let mut terms = Vec::new();
            for i in 0..5u64 {
                let pattern = (0..32).fold(0u32, |bits, j| bits | (((j >> i) & 1) << j));
                terms.push((cx.symbol(i, Width::W1).unwrap(), pattern));
            }
            for _ in 0..32 {
                let (x, a) = terms[rng.below(terms.len() as u64) as usize];
                let (y, b) = terms[rng.below(terms.len() as u64) as usize];
                terms.push(match rng.below(3) {
                    0 => (cx.un(UnOp::Not, x).unwrap(), !a),
                    1 => (cx.bin(BinOp::And, x, y).unwrap(), a & b),
                    _ => (cx.bin(BinOp::Or, x, y).unwrap(), a | b),
                });
            }
            let last = &terms[terms.len() - 3..];
            let roots: Vec<_> = last.iter().map(|(e, _)| e.index()).collect();
            let expected = last.iter().fold(u32::MAX, |m, &(_, t)| m & t);
            let order = cx.post_order_ids(&roots);
            let signs = polarities(&cx, &roots, &order);
            let mut work = Work::new(1_000_000, None);
            let Some(encoding) =
                direct::<()>(&cx, &roots, &order, &signs, &[], &mut work, 4096).unwrap()
            else {
                continue;
            };
            count += 1;
            for k in 0..32 {
                let mut s = encoding.sat.clone();
                for (key, l) in &encoding.symbols {
                    let SymbolKey::U64(i) = key else {
                        unreachable!()
                    };
                    let unit = if k >> i & 1 == 1 { *l } else { !*l };
                    s.add_clause(&[unit]);
                }
                let possible = match s.solve(1000) {
                    sat::Answer::Sat(_) => true,
                    sat::Answer::Unsat => false,
                    sat::Answer::Unknown => panic!("small truth table exhausted its budget"),
                };
                assert_eq!(possible, expected >> k & 1 == 1);
            }
        }
        assert!(count >= 350);
    }

    #[test]
    fn direct_limits_distinguish_distribution_from_global_exhaustion() {
        let mut cx = Context::new();
        let a = cx.symbol("a", Width::W1).unwrap();
        let b = cx.symbol("b", Width::W1).unwrap();
        let c = cx.symbol("c", Width::W1).unwrap();
        let both = cx.bin(BinOp::And, a, b).unwrap();
        let either = cx.bin(BinOp::Or, both, c).unwrap();
        let roots = [either.index()];
        let order = cx.post_order_ids(&roots);
        let signs = polarities(&cx, &roots, &order);
        let run = |budget, cap| {
            direct(
                &cx,
                &roots,
                &order,
                &signs,
                &[((), a), ((), b)],
                &mut Work::new(budget, None),
                cap,
            )
        };
        assert!(run(0, 100).is_err());
        assert!(run(100, 2).unwrap().is_none());
        let e = run(100, 100).unwrap().unwrap();
        assert_eq!(e.sat.num_clauses(), 2);
        let mut bounds: Vec<_> = e.bounds.into_iter().flatten().collect();
        bounds.sort_unstable();
        assert_eq!(bounds, [(0, false), (1, false)]);
    }
}
