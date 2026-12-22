//! Solve guarded equalities on small arrays of bitwise payloads.
//!
//! Project every payload word (and every cell) onto the same bit k.
//! Bitwise operations, reads and writes commute with projection when
//! controls and addresses are unchanged. Equality survives every k.
//! Disequality survives at least one k, which is enough only if a
//! satisfying branch needs at most one such witness across all roots.
//!
//! Even when several witnesses may be needed, a one-bit model can be
//! useful. Replicate each projected bit across its payload word and
//! replay the resulting model against the original assertions in
//! `solve::equality`. Never use such a restricted search to refute.

use super::{
    Blaster, Config, IncrementalAnswer,
    aig::{Aig, Cnf, FALSE, L, TRUE},
    blast, model_word, sat,
};
use crate::{
    BitVec, ConcreteArray, Context, Expr, SymbolId,
    engine::budget::{Counter, Meter},
    expr::{ArraySymbolId, OpCode},
    hash::{IdMap, IdSet},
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

struct Projection {
    arrays: IdMap<u32, Vec<L>>,
    payloads: IdMap<u32, L>,
    roots: Vec<L>,
    can_refute: bool,
}

impl Projection {
    fn witness(
        &self,
        b: &Blaster<'_>,
        order: &[u32],
        cnf: &Cnf,
        solution: &[bool],
        meter: &mut Meter<'_>,
    ) -> Option<(IncrementalAnswer, Option<crate::ArrayModel>)> {
        // A definition can remove the last use of a gate from the CNF.
        // Re-evaluate the whole projected DAG to recover such array cells.
        meter.charge(Counter::PassWork, 2 * b.g.len() as u64).ok()?;
        let inputs: Vec<_> = (0..b.g.len())
            .filter(|&j| b.g.is_input(j))
            .map(|j| cnf.value((j as u32) << 1, solution))
            .collect();
        let values = b.g.eval_all(|k| inputs[k as usize]);
        let mut words = Vec::new();
        let mut arrays = Vec::new();
        for &id in order {
            meter.charge(Counter::NodeVisits, 1).ok()?;
            let n = b.cx.node(id);
            match n.op {
                OpCode::Sym => {
                    let width = b.cx.width_of(id);
                    let value = if let Some(&v) = self.payloads.get(&id) {
                        if cnf.value(v, solution) {
                            BitVec::ones(width)
                        } else {
                            BitVec::zero(width)
                        }
                    } else {
                        model_word(
                            cnf,
                            solution,
                            width,
                            b.bits.get(&id).map(Vec::as_slice).unwrap_or_default(),
                        )
                    };
                    words.push((b.cx.symbol_key(SymbolId(n.a))?.clone(), value));
                }
                OpCode::ArrSym => {
                    let key = b.cx.array_symbol_key(ArraySymbolId(n.a))?.clone();
                    let (iw, ew) = b.cx.array_sort_of(id)?;
                    let cells = self.arrays.get(&id)?;
                    meter.charge(Counter::PassWork, cells.len() as u64).ok()?;
                    let mut a = ConcreteArray::constant(iw, BitVec::zero(ew));
                    for (i, &l) in cells.iter().enumerate() {
                        if Aig::value(&values, l) {
                            a.entries
                                .insert(BitVec::wrapping_from_u64(iw, i as u64), BitVec::ones(ew));
                        }
                    }
                    arrays.push((key, a));
                }
                _ => {}
            }
        }
        meter.deadline_now().ok()?;
        Some((IncrementalAnswer::Sat(words), Some(arrays)))
    }
}

/// A symbol bound by a top-level equation may use its definition directly.
/// Visit it after the right side, retaining every equation. If definitions
/// form a cycle, keep the original variables and use the ordinary order.
fn definitions(
    cx: &Context,
    order: &[u32],
    es: &[Expr],
    meter: &mut Meter<'_>,
) -> Option<(IdMap<u32, u32>, Vec<u32>)> {
    let mut required = IdSet::<u32>::default();
    required.extend(es.iter().map(|e| e.index()));
    let mut aliases = IdMap::<u32, u32>::default();
    for &id in order.iter().rev() {
        meter.charge(Counter::NodeVisits, 1).ok()?;
        if !required.contains(&id) {
            continue;
        }
        let n = cx.node(id);
        match n.op {
            OpCode::And => {
                required.extend([n.a, n.b]);
            }
            OpCode::ArrEq => {
                for (symbol, rhs) in [(n.a, n.b), (n.b, n.a)] {
                    if cx.node(symbol).op == OpCode::ArrSym && cx.node(rhs).op != OpCode::ArrSym {
                        aliases.entry(symbol).or_insert(rhs);
                    }
                }
            }
            _ => {}
        }
    }
    if aliases.is_empty() {
        return Some((aliases, Vec::new()));
    }
    let mut seen = IdMap::<u32, bool>::default();
    let mut out = Vec::with_capacity(order.len());
    let mut stack = Vec::new();
    for &root in order {
        stack.push((root, false));
        while let Some((id, finish)) = stack.pop() {
            meter.charge(Counter::NodeVisits, 1).ok()?;
            if finish {
                seen.insert(id, true);
                out.push(id);
                continue;
            }
            match seen.get(&id) {
                Some(true) => continue,
                Some(false) => return Some((IdMap::default(), Vec::new())),
                None => {}
            }
            seen.insert(id, false);
            stack.push((id, true));
            if let Some(&rhs) = aliases.get(&id) {
                stack.push((rhs, false));
            }
            stack.extend(cx.node(id).children().map(|c| (c, false)));
        }
    }
    Some((aliases, out))
}

fn encode(
    b: &mut Blaster<'_>,
    order: &[u32],
    es: &[Expr],
    width: u16,
    size: usize,
    meter: &mut Meter<'_>,
) -> Option<Projection> {
    let (aliases, reordered) = definitions(b.cx, order, es, meter)?;
    let order = if aliases.is_empty() {
        order
    } else {
        reordered.as_slice()
    };
    let mut can_refute = true;
    let mut fanout = IdMap::<u32, u32>::default();
    // Bound the total number of copied cells and the size of the
    // concrete model independently of the gate and solver budgets.
    let mut copied_cells = 1usize << 21;
    let mut model_elements = 1usize << 16;
    for &id in order {
        meter.charge(Counter::NodeVisits, 1).ok()?;
        for c in b.cx.node(id).children() {
            *fanout.entry(c).or_default() += 1;
        }
    }
    let mut packed_bits = 1usize << 18;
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
                if iw.bits() > 10 || 1usize << iw.bits() != size || ew.bits() != width {
                    return None;
                }
                meter.charge(Counter::PassWork, size as u64).ok()?;
                copied_cells = copied_cells.checked_sub(size)?;
                model_elements = model_elements.checked_sub(size)?;
                let entries = if let Some(rhs) = aliases.get(&id) {
                    arrays.get(rhs)?.clone()
                } else {
                    (0..size).map(|_| b.g.input()).collect()
                };
                arrays.insert(id, entries);
            }
            OpCode::ArrStore => {
                // Consume an unshared intermediate table in place. Keep
                // all inputs for reconstruction, even with one reader.
                let mut entries =
                    if fanout.get(&n.a) == Some(&1) && b.cx.node(n.a).op != OpCode::ArrSym {
                        arrays.remove(&n.a)?
                    } else {
                        meter.charge(Counter::PassWork, size as u64).ok()?;
                        copied_cells = copied_cells.checked_sub(size)?;
                        arrays.get(&n.a)?.clone()
                    };
                let value = *payloads.get(&n.c)?;
                if let Some(ix) = b.cx.const_val(n.b) {
                    entries[ix.limbs()[0] as usize] = value;
                    arrays.insert(id, entries);
                    continue;
                }
                let at = b.blast(n.b).ok()?;
                meter
                    .charge(Counter::PassWork, (size * at.len()) as u64)
                    .ok()?;
                for (i, old) in entries.iter_mut().enumerate() {
                    let hit = blast::eq(&mut b.g, &at, &blast::small(at.len(), i as u64));
                    *old = b.g.mux(hit, value, *old);
                }
                arrays.insert(id, entries);
            }
            OpCode::ArrIte => {
                meter.charge(Counter::PassWork, 2 * size as u64).ok()?;
                let c = bit(b, n.a)?;
                copied_cells = copied_cells.checked_sub(size)?;
                let mut entries = arrays.get(&n.b)?.clone();
                for (v, &alt) in entries.iter_mut().zip(arrays.get(&n.c)?) {
                    *v = b.g.mux(c, *v, alt);
                }
                arrays.insert(id, entries);
            }
            OpCode::ArrSelect => {
                if let Some(ix) = b.cx.const_val(n.b) {
                    let value = arrays.get(&n.a)?[ix.limbs()[0] as usize];
                    payloads.insert(id, value);
                    continue;
                }
                meter.charge(Counter::PassWork, 2 * size as u64).ok()?;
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
                meter.charge(Counter::PassWork, size as u64).ok()?;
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
            OpCode::Concat if n.children().any(|c| payloads.contains_key(&c)) => {
                // Packing fields into a larger word can observe multiple
                // data bits. Evaluate it exactly on replicated candidates.
                can_refute = false;
                for child in n.children() {
                    if let Some(&v) = payloads.get(&child) {
                        packed_bits = packed_bits.checked_sub(width as usize)?;
                        meter.charge(Counter::PassWork, width as u64).ok()?;
                        b.bits.insert(child, vec![v; width as usize]);
                    }
                }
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
    let mut witnesses = 0u8;
    let mut roots = Vec::new();
    for e in es {
        if let Some(need) = needs.get(&e.index()) {
            witnesses = witnesses.saturating_add(need.yes);
        }
        let [root] = b.blast(e.index()).ok()?[..] else {
            return None;
        };
        roots.push(root);
    }
    Some(Projection {
        roots,
        arrays,
        payloads,
        can_refute: can_refute && witnesses <= 1,
    })
}

pub(crate) fn attempt(
    cx: &mut Context,
    es: &[Expr],
    order: &[u32],
    cfg: &mut Config,
    meter: &mut Meter<'_>,
) -> Option<(IncrementalAnswer, Option<crate::ArrayModel>)> {
    if !(128..=32_768).contains(&order.len()) || cx.any_declared() {
        return None;
    }
    let mut limits = sat::Limits {
        conflicts: (cfg.max_conflicts / 4).min(16_000),
        propagations: (cfg.max_propagations / 4).min(12_000_000),
    };
    if limits.conflicts == 0 || limits.propagations == 0 {
        return None;
    }
    meter.charge(Counter::NodeVisits, order.len() as u64).ok()?;
    let mut sort = None;
    let mut equalities = 0;
    for &id in order {
        match cx.node(id).op {
            OpCode::ArrSym => sort = cx.array_sort_of(id),
            OpCode::ArrEq => equalities += 1,
            OpCode::ArrConst => return None,
            op if op.as_ext().is_some() => return None,
            _ => {}
        }
    }
    let (iw, ew) = sort?;
    if equalities < 2 || iw.bits() > 10 || ew.bits() < 8 || iw == ew {
        return None;
    }
    let size = 1usize << iw.bits();

    let cap = cfg
        .max_nodes
        .min(1 << 19)
        .min(usize::try_from(limits.propagations).unwrap_or(usize::MAX));
    if order.len() > cap {
        return None;
    }
    let mut b = Blaster::new(cx, cap);
    b.g.limit_nodes(cap);
    let projection = encode(&mut b, order, es, ew.bits(), size, meter)?;
    if b.too_large
        || b.g.refused_gate()
        || b.g.len() > cap
        || !b.arrays.is_empty()
        || !b.ext_calls.is_empty()
        || meter.charge(Counter::PassWork, b.g.len() as u64).is_err()
        || meter.deadline_now().is_err()
    {
        return None;
    }
    let mut solver = sat::Solver::new();
    let mut cnf = Cnf::encode(&b.g, &projection.roots, &mut solver, false);
    for &root in &projection.roots {
        cnf.assert(root, &mut solver);
    }
    // Adding unit clauses propagates at level zero. There is at most
    // one CNF variable per AIG node, each assigned at most once here.
    limits.propagations = limits.propagations.saturating_sub(solver.propagations);
    let answer = meter.deadline_now().and_then(|_| {
        solver.solve_with_theory(limits, |_, _, _, _| meter.deadline_now().map(|_| None))
    });
    cfg.max_conflicts = cfg.max_conflicts.saturating_sub(solver.conflicts);
    cfg.max_propagations = cfg.max_propagations.saturating_sub(solver.propagations);
    meter.deadline_now().ok()?;
    match answer.ok()? {
        sat::Answer::Unsat if projection.can_refute => {
            Some((IncrementalAnswer::Unsat((0..es.len()).collect()), None))
        }
        sat::Answer::Sat(bits) => projection.witness(&b, order, &cnf, &bits, meter),
        _ => None,
    }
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
        matches!(
            super::attempt(cx, es, &order, &mut cfg, &mut meter),
            Some((IncrementalAnswer::Unsat(_), _))
        )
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

    fn assert_witness(cx: &mut Context, goals: &[Expr]) -> Result<(), Error> {
        let ids: Vec<_> = goals.iter().map(|e| e.index()).collect();
        let order = cx.post_order_ids(&ids);
        let mut cfg = Config::default();
        let mut meter = Meter::new(cfg.simplify_budget, None);
        let Some((IncrementalAnswer::Sat(words), Some(arrays))) =
            super::attempt(cx, goals, &order, &mut cfg, &mut meter)
        else {
            panic!("expected a projected witness");
        };
        let values = cx.eval_with_arrays(goals, words.as_slice(), &arrays)?;
        assert!(values.iter().all(|v| !v.is_zero()));
        Ok(())
    }

    #[test]
    fn replay_includes_cells_outside_the_cnf() -> Result<(), Error> {
        let mut cx = Context::new();
        let iw = Width::new(6)?;
        let mut table = cx.array_symbol("input", iw, Width::W8)?;
        let x = cx.symbol("x", Width::W8)?;
        let y = cx.symbol("y", Width::W8)?;
        let ones = cx.ones(Width::W8)?;
        let value = cx.and(x, y)?;
        let mut goals = vec![cx.eq(x, ones)?, cx.eq(y, ones)?];
        // Definitions remove every use of x & y from the CNF. The model
        // still needs that gate in every updated table.
        for j in 0..40 {
            let at = cx.constant(&BitVec::wrapping_from_u64(iw, j))?;
            let next = cx.array_store(table, at, value)?;
            table = cx.array_symbol(format!("table{j}"), iw, Width::W8)?;
            goals.push(cx.array_eq(table, next)?);
        }
        assert_witness(&mut cx, &goals)
    }

    #[test]
    fn guarded_equalities_are_not_definitions() -> Result<(), Error> {
        let mut cx = Context::new();
        let (mut goals, x, y) = states(&mut cx)?;
        let last = goals.pop().unwrap();
        let guard = cx.symbol("guard", Width::W1)?;
        goals.push(cx.or(guard, last)?);
        goals.push(cx.ne(x, y)?);
        assert_witness(&mut cx, &goals)
    }

    #[test]
    fn concatenated_fields_cannot_prove_unsat() -> Result<(), Error> {
        let mut cx = Context::new();
        let (mut goals, x, _) = states(&mut cx)?;
        let y = cx.symbol("y", Width::W8)?;
        let tag = cx.symbol("tag", Width::W1)?;
        let zero = cx.zero(Width::W8)?;
        let overlap = cx.and(x, y)?;
        goals.push(cx.eq(overlap, zero)?);
        let empty = cx.concat(tag, zero)?;
        for v in [x, y] {
            let packed = cx.concat(tag, v)?;
            goals.push(cx.ne(packed, empty)?);
        }
        // x=1 and y=2 satisfy both comparisons and the disjointness condition.
        assert!(!attempt(&mut cx, &goals));
        goals.pop();
        assert_witness(&mut cx, &goals)
    }

    #[test]
    fn projections_respect_small_limits() -> Result<(), Error> {
        let mut cx = Context::new();
        let (mut goals, x, y) = states(&mut cx)?;
        goals.push(cx.ne(x, y)?);
        let ids: Vec<_> = goals.iter().map(|e| e.index()).collect();
        let order = cx.post_order_ids(&ids);
        for mut cfg in [
            Config::default().with_max_nodes(8),
            Config::default().with_max_conflicts(3),
            Config::default().with_max_propagations(3),
            Config::default().with_simplify_fuel(1),
        ] {
            let mut meter = Meter::new(cfg.simplify_budget, None);
            assert!(super::attempt(&mut cx, &goals, &order, &mut cfg, &mut meter).is_none());
        }
        Ok(())
    }
}
