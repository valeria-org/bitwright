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

pub(super) fn encode<T>(
    cx: &mut Context,
    ps: &[Expr],
    active: &[(T, Expr)],
    work: &mut Work<'_>,
    cap: usize,
    incremental: bool,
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
    let keep = incremental && work.incremental;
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
    let atoms: IdMap<_, _> = active
        .iter()
        .enumerate()
        .map(|(i, (_, v))| (v.index(), i))
        .collect();
    let mut bounds = vec![None; 2 * sat.num_vars() as usize];
    let mut symbols = Vec::new();
    for (id, bits) in &b.symbols {
        let l = cnf.lit(bits[0]);
        if let Some(&i) = atoms.get(id) {
            if bits[0] < 2 || bounds[l.0 as usize].is_some() || bounds[(!l).0 as usize].is_some() {
                return Ok(None);
            }
            let sign = signs[id];
            if sign & 1 != 0 {
                bounds[l.0 as usize] = Some((i, false));
            }
            if sign & 2 != 0 {
                bounds[(!l).0 as usize] = Some((i, true));
            }
        } else {
            let Some(key) = b.cx.symbol_key(crate::SymbolId(b.cx.node(*id).a)) else {
                return Ok(None);
            };
            symbols.push((key.clone(), l));
        }
    }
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
    Ok(Some(Encoding {
        sat,
        bounds,
        symbols,
    }))
}
