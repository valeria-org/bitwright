//! Add only the functional dependencies contradicted by the current model.
//! They constrain the circuit for every future question, so no assumption or
//! particular model value may appear as an unguarded premise.

use super::{Aig, Backend, Cnf, ExtCall, Unknown, aig};
use crate::ext::{Invertible, MAX_ARGS};
use crate::hash::IdMap;
use crate::{BitVec, Context, KnownBits, Width};

fn observation(cx: &Context, call: &ExtCall, cnf: &Cnf, model: &[bool]) -> Vec<BitVec> {
    std::iter::once((call.node, &call.out_bits))
        .chain(call.args.iter().copied().zip(&call.arg_bits))
        .map(|(id, bits)| super::super::model_word(cnf, model, cx.width_of(id), bits))
        .collect()
}

/// Only identical operands can contribute fixed bits, and only bits fixed by
/// the circuit. Declarations on symbols may change between incremental calls.
fn injective(cx: &Context, a: &ExtCall, b: &ExtCall, arg: usize) -> bool {
    let Some(op) = cx.registry.as_deref().and_then(|r| r.op_at(a.aux)) else {
        return false;
    };
    let mut kb = [KnownBits::unknown(Width::W1); MAX_ARGS];
    for (j, &id) in a.args.iter().enumerate() {
        let w = cx.width_of(id);
        kb[j] = if j != arg && id == b.args[j] {
            super::super::extension_bits(w, &a.arg_bits[j])
        } else {
            KnownBits::unknown(w)
        };
    }
    op.invertible(a.output, arg as u8, &kb[..a.args.len()]) != Invertible::No
}

/// Equalities in every column except `slot` imply equality there too. Column
/// zero is the output. Any other conclusion requires declared injectivity.
fn implication(g: &mut Aig, a: &ExtCall, b: &ExtCall, slot: usize) -> aig::L {
    let columns =
        std::iter::once((&a.out_bits, &b.out_bits)).chain(a.arg_bits.iter().zip(&b.arg_bits));
    let (mut premise, mut conclusion) = (aig::TRUE, aig::TRUE);
    for (j, (x, y)) in columns.enumerate() {
        let eq = super::super::blast::eq(g, x, y);
        if slot == j {
            conclusion = eq;
        } else {
            premise = g.and(premise, eq);
        }
        if g.refused_gate() {
            return aig::FALSE;
        }
    }
    g.or(premise ^ 1, conclusion)
}

/// Index active applications by their *typed* model values with one column
/// removed. A bucket that disagrees on that column identifies a pair to
/// constrain. Searching one column at a time keeps index space linear.
pub(super) fn refine_pairs<B: Backend>(
    cx: &Context,
    calls: &[&ExtCall],
    model: &[bool],
    allowed: usize,
    g: &mut Aig,
    cnf: &mut Cnf,
    solver: &mut B,
) -> Result<bool, Unknown> {
    let rows: Vec<_> = calls
        .iter()
        .map(|c| observation(cx, c, cnf, model))
        .collect();
    let mut axioms = Vec::new();
    const BATCH: usize = 64;
    'columns: for slot in 0..=MAX_ARGS {
        let mut seen = IdMap::default();
        for (i, (&a, row)) in calls.iter().zip(&rows).enumerate() {
            let Some(v) = row.get(slot) else { continue };
            // The slice lengths distinguish arities. Including the removed
            // width prevents even equal-valued mixed signatures from matching.
            let key = (a.aux, a.output, v.width(), &row[..slot], &row[slot + 1..]);
            let j = *seen.entry(key).or_insert(i);
            if rows[j][slot] == *v {
                continue;
            }
            let b = calls[j];
            if slot != 0 && !injective(cx, a, b, slot - 1) {
                continue;
            }
            let Some(law) = g.bounded_gates(allowed, |g| implication(g, a, b, slot)) else {
                return Err(Unknown::TooLarge { nodes: g.len() });
            };
            if law != aig::TRUE {
                axioms.push(law);
                if axioms.len() == BATCH {
                    break 'columns;
                }
            }
        }
    }
    if axioms.is_empty() {
        return Ok(false);
    }
    // Never publish placeholders produced by a refused gate construction.
    cnf.extend(g, &axioms, solver, false);
    for law in axioms {
        if law == aig::FALSE {
            solver.add_clause(&[]);
        } else {
            solver.add_clause(&[cnf.lit(law)]);
        }
    }
    Ok(true)
}
