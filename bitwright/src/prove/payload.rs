//! Refute guarded equalities on small arrays of bitwise payloads.
//!
//! Project every payload word (and every cell) onto the same bit k.
//! Bitwise operations, reads and writes commute with projection when
//! controls and addresses are unchanged. Equality survives every k.
//! Disequality survives at least one k, which is enough only if a
//! satisfying branch needs at most one such witness across all roots.

use super::{
    Blaster, Config,
    aig::{Cnf, FALSE, L, TRUE},
    blast, sat,
};
use crate::{
    Context, Expr,
    engine::budget::{Counter, Meter},
    expr::OpCode,
    hash::IdMap,
};

/// Upper bounds on the number of bit witnesses needed to preserve each
/// truth value. To make an AND true, preserve both children. To make it
/// false, preserve one false child, with an OR the roles are reversed.
#[derive(Clone, Copy, Default)]
struct Need {
    yes: u8,
    no: u8,
}

impl Need {
    const EQ: Self = Self { yes: 0, no: 1 };

    fn flip(self) -> Self {
        Self {
            yes: self.no,
            no: self.yes,
        }
    }

    fn and(self, other: Self) -> Self {
        Self {
            yes: self.yes.saturating_add(other.yes),
            no: self.no.max(other.no),
        }
    }
}

fn encode(
    b: &mut Blaster<'_>,
    order: &[u32],
    es: &[Expr],
    width: u16,
    size: usize,
    meter: &mut Meter<'_>,
) -> Option<Vec<L>> {
    let mut arrays = IdMap::<u32, Vec<L>>::default();
    let mut payloads = IdMap::<u32, L>::default();
    let mut needs = IdMap::<u32, Need>::default();
    for &id in order {
        meter.charge(Counter::NodeVisits, 1).ok()?;
        if b.g.refused_gate() {
            return None;
        }
        let n = b.cx.node(id);
        let sensitive = n.children().any(|c| needs.contains_key(&c));
        if sensitive {
            let at = |i| needs.get(&i).copied().unwrap_or_default();
            let need = match n.op {
                OpCode::Not => at(n.a).flip(),
                OpCode::And => at(n.a).and(at(n.b)),
                OpCode::Or => at(n.a).flip().and(at(n.b).flip()).flip(),
                // A control or address derived from a projected comparison
                // could change which data are observed.
                _ => return None,
            };
            needs.insert(id, need);
            continue;
        }
        let bit = |b: &mut Blaster<'_>, i| -> Option<L> {
            let [value] = b.blast(i).ok()?[..] else {
                return None;
            };
            Some(value)
        };
        match n.op {
            OpCode::ArrSym => {
                let (iw, ew) = b.cx.array_sort_of(id)?;
                if iw.bits() > 4 || 1usize << iw.bits() != size || ew.bits() != width {
                    return None;
                }
                arrays.insert(id, (0..size).map(|_| b.g.input()).collect());
            }
            OpCode::ArrStore => {
                let at = b.blast(n.b).ok()?;
                let mut entries = arrays.get(&n.a)?.clone();
                let value = *payloads.get(&n.c)?;
                for (i, old) in entries.iter_mut().enumerate() {
                    let hit = blast::eq(&mut b.g, &at, &blast::small(at.len(), i as u64));
                    *old = b.g.mux(hit, value, *old);
                }
                arrays.insert(id, entries);
            }
            OpCode::ArrIte => {
                let c = bit(b, n.a)?;
                let mut entries = arrays.get(&n.b)?.clone();
                for (v, &alt) in entries.iter_mut().zip(arrays.get(&n.c)?) {
                    *v = b.g.mux(c, *v, alt);
                }
                arrays.insert(id, entries);
            }
            OpCode::ArrSelect => {
                let mut entries = arrays.get(&n.a)?.clone();
                for s in b.blast(n.b).ok()? {
                    for i in 0..entries.len() / 2 {
                        entries[i] = b.g.mux(s, entries[i * 2 + 1], entries[i * 2]);
                    }
                    entries.truncate(entries.len() / 2);
                }
                let [value] = entries[..] else {
                    return None;
                };
                payloads.insert(id, value);
            }
            OpCode::ArrEq => {
                let equal = blast::eq(&mut b.g, arrays.get(&n.a)?, arrays.get(&n.b)?);
                b.bits.insert(id, vec![equal]);
                needs.insert(id, Need::EQ);
            }
            OpCode::Eq | OpCode::Ne if payloads.contains_key(&n.a) => {
                let distinct = b.g.xor(*payloads.get(&n.a)?, *payloads.get(&n.b)?);
                let eq = n.op == OpCode::Eq;
                b.bits.insert(id, vec![distinct ^ u32::from(eq)]);
                needs.insert(id, if eq { Need::EQ } else { Need::EQ.flip() });
            }
            _ if n.width == width => {
                let value = match n.op {
                    OpCode::Sym => b.g.input(),
                    OpCode::Const if b.cx.const_val(id)?.is_zero() => FALSE,
                    OpCode::Const if b.cx.const_val(id)?.is_ones() => TRUE,
                    OpCode::And => b.g.and(*payloads.get(&n.a)?, *payloads.get(&n.b)?),
                    OpCode::Or => b.g.or(*payloads.get(&n.a)?, *payloads.get(&n.b)?),
                    OpCode::Xor => b.g.xor(*payloads.get(&n.a)?, *payloads.get(&n.b)?),
                    OpCode::Not => *payloads.get(&n.a)? ^ 1,
                    OpCode::Select => {
                        let c = bit(b, n.a)?;
                        b.g.mux(c, *payloads.get(&n.b)?, *payloads.get(&n.c)?)
                    }
                    OpCode::Concat => {
                        // A scalar replicated across all lanes is unchanged.
                        let bits = b.blast(id).ok()?;
                        if !bits.iter().all(|x| *x == bits[0]) {
                            return None;
                        }
                        bits[0]
                    }
                    _ => return None,
                };
                payloads.insert(id, value);
            }
            _ if n
                .children()
                .any(|c| payloads.contains_key(&c) || arrays.contains_key(&c)) =>
            {
                return None;
            }
            _ => {}
        }
    }
    let mut remaining = 1u8;
    let mut roots = Vec::new();
    for e in es {
        if let Some(need) = needs.get(&e.index()) {
            remaining = remaining.checked_sub(need.yes)?;
        }
        let [root] = b.blast(e.index()).ok()?[..] else {
            return None;
        };
        roots.push(root);
    }
    Some(roots)
}

pub(crate) fn refute(
    cx: &mut Context,
    es: &[Expr],
    order: &[u32],
    cfg: &mut Config,
    meter: &mut Meter<'_>,
) -> bool {
    if !(128..=32_768).contains(&order.len()) || cx.any_declared() {
        return false;
    }
    let mut sort = None;
    let mut equalities = 0;
    for &id in order {
        match cx.node(id).op {
            OpCode::ArrSym => sort = cx.array_sort_of(id),
            OpCode::ArrEq => equalities += 1,
            OpCode::ArrConst => return false,
            op if op.as_ext().is_some() => return false,
            _ => {}
        }
    }
    let Some((iw, ew)) = sort else {
        return false;
    };
    if equalities < 2 || iw.bits() > 4 || ew.bits() < 8 {
        return false;
    }
    let size = 1usize << iw.bits();
    if meter
        .charge(Counter::PassWork, (order.len() * size) as u64)
        .is_err()
    {
        return false;
    }
    let cap = cfg.max_nodes.min(100_000);
    let mut b = Blaster::new(cx, cap);
    b.g.limit_nodes(cap);
    let Some(roots) = encode(&mut b, order, es, ew.bits(), size, meter) else {
        return false;
    };
    if b.too_large
        || b.g.refused_gate()
        || b.g.len() > cap
        || !b.arrays.is_empty()
        || !b.ext_calls.is_empty()
        || meter.charge(Counter::PassWork, b.g.len() as u64).is_err()
        || meter.deadline_now().is_err()
    {
        return false;
    }
    let mut solver = sat::Solver::new();
    let mut cnf = Cnf::encode(&b.g, &roots, &mut solver, false);
    for root in roots {
        cnf.assert(root, &mut solver);
    }
    let limits = sat::Limits {
        conflicts: (cfg.max_conflicts / 4).min(16_000),
        propagations: (cfg.max_propagations / 4).min(12_000_000),
    };
    let answer = solver.solve_with_theory(limits, |_, _, _, _| meter.deadline_now().map(|_| None));
    cfg.max_conflicts = cfg.max_conflicts.saturating_sub(solver.conflicts);
    cfg.max_propagations = cfg.max_propagations.saturating_sub(solver.propagations);
    matches!(answer, Ok(sat::Answer::Unsat))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Error, Width};

    fn attempt(cx: &mut Context, es: &[Expr]) -> bool {
        let ids = es.iter().map(|e| e.index()).collect::<Vec<_>>();
        let order = cx.post_order_ids(&ids);
        assert!(order.len() >= 128);
        let mut cfg = Config::default();
        let mut meter = Meter::new(cfg.simplify_budget, None);
        refute(cx, es, &order, &mut cfg, &mut meter)
    }

    /// Build a sequence of state definitions so all symbols have the
    /// same sort, but every read and write may alias the observed cell.
    fn states(cx: &mut Context) -> Result<(Vec<Expr>, Expr, Expr), Error> {
        let iw = Width::new(2)?;
        let mut a = cx.array_symbol("input", iw, Width::W8)?;
        let mut b = a;
        let mut goals = Vec::new();
        for j in 0..16 {
            let at = cx.symbol(format!("at{j}"), iw)?;
            let other = cx.symbol(format!("other{j}"), iw)?;
            let enabled = cx.symbol(format!("enabled{j}"), Width::W1)?;
            let x = cx.array_select(a, other)?;
            let x = cx.not(x)?;
            let next_a = cx.array_store(a, at, x)?;
            b = cx.array_ite(enabled, next_a, a)?;
            a = cx.array_symbol(format!("state{j}"), iw, Width::W8)?;
            goals.push(cx.array_eq(a, b)?);
        }
        let i = cx.symbol("i", iw)?;
        Ok((goals, cx.array_select(a, i)?, cx.array_select(b, i)?))
    }

    #[test]
    fn one_selected_bit_witnesses_a_guarded_mismatch() -> Result<(), Error> {
        let mut cx = Context::new();
        let (mut goals, x, y) = states(&mut cx)?;
        let diff = cx.ne(x, y)?;
        let nx = cx.not(x)?;
        let ny = cx.not(y)?;
        let other = cx.ne(nx, ny)?;
        goals.push(cx.or(diff, other)?);
        assert!(attempt(&mut cx, &goals));
        Ok(())
    }

    #[test]
    fn two_disequalities_can_require_different_bits() -> Result<(), Error> {
        let mut cx = Context::new();
        let (mut goals, x, _) = states(&mut cx)?;
        let y = cx.symbol("y", Width::W8)?;
        let zero = cx.zero(Width::W8)?;
        let overlap = cx.and(x, y)?;
        // Satisfiable with x=1 and y=2, impossible on a single bit.
        goals.push(cx.eq(overlap, zero)?);
        goals.push(cx.ne(x, zero)?);
        goals.push(cx.ne(y, zero)?);
        assert!(!attempt(&mut cx, &goals));
        Ok(())
    }

    #[test]
    fn data_dependent_conditions_do_not_become_projected_controls() -> Result<(), Error> {
        let mut cx = Context::new();
        let (mut goals, x, _) = states(&mut cx)?;
        let y = cx.symbol("y", Width::W8)?;
        let zero = cx.zero(Width::W8)?;
        let overlap = cx.and(x, y)?;
        goals.push(cx.eq(overlap, zero)?);
        let present = cx.ne(x, zero)?;
        let masked = cx.select(present, y, zero)?;
        goals.push(cx.ne(masked, zero)?);
        // Here too, x=1 and y=2 is a witness on different bits.
        assert!(!attempt(&mut cx, &goals));
        Ok(())
    }
}
