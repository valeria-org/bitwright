//! Solve guarded equalities on small arrays of bitwise payloads.
//!
//! Project every payload word (and every cell) onto the same bit k.
//! Bitwise operations, reads and writes commute with projection when
//! controls and addresses are unchanged. Equality survives every k.
//! Each disequality survives on at least one bit. Preserve enough lanes
//! for every required disequality on a satisfying branch, sharing the
//! original controls and addresses across all lanes.
//!
//! Even when several witnesses may be needed, a one-bit model can be
//! useful. Repeat each projected pattern across its payload word and
//! replay the resulting model against the original assertions in
//! `solve::equality`. Never use such a restricted search to refute.

mod aliases;

use super::{
    Blaster, Config, IncrementalAnswer,
    aig::{Aig, Cnf, FALSE, L, TRUE},
    blast, sat,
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

    // Retain the truth of the guard and only its selected branch.
    fn choose(self, yes: Self, no: Self) -> Self {
        Self {
            yes: self
                .yes
                .saturating_add(yes.yes)
                .max(self.no.saturating_add(no.yes)),
            no: self
                .yes
                .saturating_add(yes.no)
                .max(self.no.saturating_add(no.no)),
        }
    }
}

struct Lane {
    arrays: IdMap<u32, Vec<L>>,
    payloads: IdMap<u32, L>,
}

struct Projection {
    lanes: Vec<Lane>,
    roots: Vec<L>,
    can_refute: bool,
}

impl Projection {
    fn lift(
        &self,
        width: crate::Width,
        values: &[bool],
        read: impl Fn(&Lane) -> Option<L>,
    ) -> Option<BitVec> {
        let mut pattern = 0u32;
        for (j, lane) in self.lanes.iter().enumerate() {
            pattern |= u32::from(Aig::value(values, read(lane)?)) << j;
        }
        if pattern == 0 {
            return Some(BitVec::zero(width));
        }
        if self.lanes.len() == 1 {
            return Some(BitVec::ones(width));
        }
        let mut limbs = [0u64; crate::value::wide::MAX_LIMBS];
        for i in 0..usize::from(width.bits()) {
            let bit = (pattern >> (i % self.lanes.len())) & 1;
            limbs[i / 64] |= u64::from(bit) << (i % 64);
        }
        Some(BitVec::wrapping_from_limbs(width, &limbs))
    }

    fn witness(
        &self,
        b: &Blaster<'_>,
        order: &[u32],
        cnf: &Cnf,
        solution: &[bool],
        reduced: Option<&aliases::Reduced>,
        meter: &mut Meter<'_>,
    ) -> Option<(IncrementalAnswer, Option<crate::ArrayModel>)> {
        // A definition can remove the last use of a gate from the CNF.
        // Re-evaluate the whole projected DAG to recover such array cells.
        meter.charge(Counter::PassWork, 2 * b.g.len() as u64).ok()?;
        let graph = reduced.map_or(&b.g, |r| &r.graph);
        let inputs: Vec<_> = (0..graph.len())
            .filter(|&j| graph.is_input(j))
            .map(|j| cnf.value((j as u32) << 1, solution))
            .collect();
        let mut values = graph.eval_all(|k| inputs[k as usize]);
        if let Some(r) = reduced {
            meter.charge(Counter::PassWork, b.g.len() as u64).ok()?;
            values = r.lift(&values);
        }
        let mut words = Vec::new();
        let mut arrays = Vec::new();
        for &id in order {
            meter.charge(Counter::NodeVisits, 1).ok()?;
            let n = b.cx.node(id);
            match n.op {
                OpCode::Sym => {
                    let width = b.cx.width_of(id);
                    let value = if self.lanes[0].payloads.contains_key(&id) {
                        meter
                            .charge(Counter::PassWork, u64::from(width.bits()))
                            .ok()?;
                        self.lift(width, &values, |lane| lane.payloads.get(&id).copied())?
                    } else {
                        let bits = b.bits.get(&id).map(Vec::as_slice).unwrap_or_default();
                        let mut limbs = [0; crate::value::wide::MAX_LIMBS];
                        for (j, &l) in bits.iter().enumerate() {
                            if Aig::value(&values, l) {
                                limbs[j / 64] |= 1 << (j % 64);
                            }
                        }
                        BitVec::wrapping_from_limbs(width, &limbs)
                    };
                    words.push((b.cx.symbol_key(SymbolId(n.a))?.clone(), value));
                }
                OpCode::ArrSym => {
                    let key = b.cx.array_symbol_key(ArraySymbolId(n.a))?.clone();
                    let (iw, ew) = b.cx.array_sort_of(id)?;
                    let cells = self.lanes[0].arrays.get(&id)?.len();
                    let cost = if self.lanes.len() == 1 {
                        1
                    } else {
                        u64::from(ew.bits())
                    };
                    meter.charge(Counter::PassWork, cells as u64 * cost).ok()?;
                    let mut a = ConcreteArray::constant(iw, BitVec::zero(ew));
                    for i in 0..cells {
                        let value =
                            self.lift(ew, &values, |lane| lane.arrays.get(&id)?.get(i).copied())?;
                        if !value.is_zero() {
                            a.entries
                                .insert(BitVec::wrapping_from_u64(iw, i as u64), value);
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
    small_domain: bool,
) -> Option<(IdMap<u32, u32>, Vec<u32>)> {
    let mut required = IdSet::<u32>::default();
    required.extend(es.iter().map(|e| e.index()));
    let mut aliases = IdMap::<u32, u32>::default();
    let mut renames = Vec::new();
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
                if small_domain
                    && cx.node(n.a).op == OpCode::ArrSym
                    && cx.node(n.b).op == OpCode::ArrSym
                {
                    renames.push((n.a, n.b));
                }
            }
            _ => {}
        }
    }
    // Tiny domains can use the free bit pattern bound. A bare rename
    // should not add another input table. Favor existing definitions,
    // keeping every equation and using the same cycle check below.
    for (a, b) in renames {
        meter.charge(Counter::NodeVisits, 1).ok()?;
        let (symbol, rhs) = if aliases.contains_key(&a) {
            (b, a)
        } else {
            (a, b)
        };
        aliases.entry(symbol).or_insert(rhs);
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

/// Cancel an identical leading or trailing field, including the canonical
/// zero extension produced by concatenating zero above a matching tag.
fn packed_pair(
    cx: &Context,
    packed: &IdSet<u32>,
    payloads: &IdMap<u32, L>,
    left: u32,
    right: u32,
) -> Option<(L, L)> {
    let (a, b) = if packed.contains(&left) {
        (left, right)
    } else {
        (right, left)
    };
    let x = cx.node(a);
    let y = cx.node(b);
    if y.op == OpCode::Zext && x.b == y.a {
        return Some((*payloads.get(&x.a)?, FALSE));
    }
    // A matching record with a uniform literal field can be an
    // ordinary scalar. The identical tag and both lane values still
    // have to be established below.
    if y.op != OpCode::Concat {
        return None;
    }
    for (tag, other, left, right) in [(x.a, y.a, x.b, y.b), (x.b, y.b, x.a, y.a)] {
        if tag == other
            && let (Some(&l), Some(&r)) = (payloads.get(&left), payloads.get(&right))
        {
            return Some((l, r));
        }
    }
    None
}

/// A control register can have the same width as the cells it addresses.
/// Follow data flow in both directions from every read and stored value.
/// Equality connects its operands, and a word operation connects its result
/// to each same-width input. Constants need no reverse edges because their
/// exact bits are available to the scalar circuit as well.
fn data_component(
    cx: &Context,
    order: &[u32],
    width: u16,
    meter: &mut Meter<'_>,
) -> Option<IdSet<u32>> {
    let mut links = IdMap::<u32, Vec<u32>>::default();
    let mut pending = Vec::new();
    for &id in order {
        meter.visit().ok()?;
        let n = cx.node(id);
        let mut connect = |a, b| {
            if cx.node(a).op != OpCode::Const {
                links.entry(a).or_default().push(b);
            }
            if cx.node(b).op != OpCode::Const {
                links.entry(b).or_default().push(a);
            }
        };
        match n.op {
            // A uniform literal can occur only in a packed comparison
            // and in an independent counter. It has no outgoing edges.
            OpCode::Const
                if n.width == width
                    && cx.const_val(id).is_some_and(|v| v.is_zero() || v.is_ones()) =>
            {
                pending.push(id)
            }
            OpCode::ArrSelect => pending.push(id),
            OpCode::ArrStore => pending.push(n.c),
            OpCode::Eq | OpCode::Ne if cx.node(n.a).width == width => connect(n.a, n.b),
            _ if n.width == width && !n.op.is_array_sort() => {
                for child in n.children() {
                    if cx.node(child).width == width {
                        connect(id, child);
                    }
                }
            }
            _ => {}
        }
    }
    let mut data = IdSet::default();
    while let Some(id) = pending.pop() {
        meter.visit().ok()?;
        if data.insert(id)
            && let Some(next) = links.get(&id)
        {
            meter.charge(Counter::PassWork, next.len() as u64).ok()?;
            pending.extend_from_slice(next);
        }
    }
    Some(data)
}

fn encode_lane(
    b: &mut Blaster<'_>,
    order: &[u32],
    es: &[Expr],
    width: u16,
    size: usize,
    meter: &mut Meter<'_>,
    more: bool,
) -> Option<(Lane, Option<u8>)> {
    meter
        .charge(Counter::NodeVisits, 2 * es.len() as u64)
        .ok()?;
    let (aliases, reordered) = definitions(b.cx, order, es, meter, size <= 4)?;
    let order = if aliases.is_empty() {
        order
    } else {
        reordered.as_slice()
    };
    let mut can_refute = true;
    let mut mixed = false;
    let mut fanout = IdMap::<u32, u32>::default();
    // Bound the total number of copied cells and the size of the
    // concrete model independently of the gate and solver budgets.
    let mut copied_cells = 1usize << 21;
    let mut model_elements = 1usize << 16;
    for &id in order {
        meter.charge(Counter::NodeVisits, 1).ok()?;
        let n = b.cx.node(id);
        mixed |= n.width == width
            && !n.op.is_arr()
            && !matches!(
                n.op,
                OpCode::Sym
                    | OpCode::Const
                    | OpCode::Not
                    | OpCode::And
                    | OpCode::Or
                    | OpCode::Xor
                    | OpCode::Select
                    | OpCode::Concat
            );
        for c in n.children() {
            *fanout.entry(c).or_default() += 1;
        }
    }
    let data = if mixed {
        Some(data_component(b.cx, order, width, meter)?)
    } else {
        None
    };
    let mut packed_bits = 1usize << 18;
    let mut free_bits = 0usize;
    let mut arrays = IdMap::<u32, Vec<L>>::default();
    let mut payloads = IdMap::<u32, L>::default();
    let mut needs = IdMap::<u32, Need>::default();
    let mut packed = IdSet::<u32>::default();
    for &id in order {
        meter.charge(Counter::NodeVisits, 1).ok()?;
        if b.g.refused_gate() {
            return None;
        }
        let n = b.cx.node(id);
        // An identical field on both sides of a comparison cancels
        // exactly. Any other use of a packed word restricts us to
        // replaying a candidate, even if a different use cancels.
        let mut pair = None;
        if !packed.is_empty() && n.children().any(|c| packed.contains(&c)) {
            if matches!(n.op, OpCode::Eq | OpCode::Ne) {
                pair = packed_pair(b.cx, &packed, &payloads, n.a, n.b);
            }
            can_refute &= pair.is_some();
        }
        let sensitive = n.children().any(|c| needs.contains_key(&c));
        if sensitive {
            let at = |i| needs.get(&i).copied().unwrap_or_default();
            let need = match n.op {
                OpCode::Not => at(n.a).flip(),
                OpCode::And => at(n.a).and(at(n.b)),
                OpCode::Or => at(n.a).flip().and(at(n.b).flip()).flip(),
                OpCode::Select if n.width == 1 => at(n.a).choose(at(n.b), at(n.c)),
                OpCode::Xor | OpCode::Ne => at(n.a).choose(at(n.b).flip(), at(n.b)),
                OpCode::Eq => at(n.a).choose(at(n.b), at(n.b).flip()),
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
        // An unprojected operator must not read any projected nonconstant
        // word. In particular crossing widths does not turn a data-dependent
        // control into an independent scalar. Only uniform constants can
        // already be in the lane map, so both interpretations agree there.
        let consumes_data =
            |c| payloads.contains_key(&c) && (!mixed || b.cx.node(c).op != OpCode::Const);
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
                    free_bits += size;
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
                let equal = if more {
                    b.g.and(b.bits.get(&id)?[0], equal)
                } else {
                    equal
                };
                b.bits.insert(id, vec![equal]);
                needs.insert(id, Need::EQ);
            }
            OpCode::Eq | OpCode::Ne
                if pair.is_some()
                    || (payloads.contains_key(&n.a) && payloads.contains_key(&n.b)) =>
            {
                let (x, y) = match pair {
                    Some(bits) => bits,
                    None => (*payloads.get(&n.a)?, *payloads.get(&n.b)?),
                };
                let distinct = b.g.xor(x, y);
                let eq = n.op == OpCode::Eq;
                let bit = distinct ^ u32::from(eq);
                let joined = if !more {
                    bit
                } else if eq {
                    b.g.and(b.bits.get(&id)?[0], bit)
                } else {
                    b.g.or(b.bits.get(&id)?[0], bit)
                };
                b.bits.insert(id, vec![joined]);
                needs.insert(id, if eq { Need::EQ } else { Need::EQ.flip() });
            }
            _ if n.width == width && data.as_ref().is_none_or(|d| d.contains(&id)) => {
                let value = match n.op {
                    OpCode::Sym => {
                        free_bits += 1;
                        b.g.input()
                    }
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
            OpCode::Concat if n.children().any(consumes_data) => {
                // Packing fields into a larger word can observe multiple
                // data bits. Evaluate it exactly on replicated candidates.
                packed.insert(id);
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
                .any(|c| consumes_data(c) || arrays.contains_key(&c)) =>
            {
                return None;
            }
            _ => {}
        }
    }
    let mut witnesses = es
        .iter()
        .filter_map(|e| needs.get(&e.index()))
        .fold(0u8, |total, need| total.saturating_add(need.yes));
    // Fix the controls. Two positions with identical bits on every free
    // word and input cell agree on all bitwise terms, including any
    // acyclic table definitions. One representative per observed pattern
    // preserves every equality, even if it is tested many times.
    if free_bits <= 4 {
        witnesses = witnesses.min(1 << free_bits);
    }
    Some((Lane { arrays, payloads }, can_refute.then_some(witnesses)))
}

fn encode(
    b: &mut Blaster<'_>,
    order: &[u32],
    es: &[Expr],
    width: u16,
    size: usize,
    meter: &mut Meter<'_>,
) -> Option<Projection> {
    let (first, witnesses) = encode_lane(b, order, es, width, size, meter, false)?;
    let mut lanes = vec![first];
    let needed = witnesses.map(|n| usize::from(n).min(usize::from(width)));
    // Build extra independent bits only for small circuits. Each pass
    // reuses control bits, conjoins equalities and disjoins disequalities.
    // The Boolean skeleton is built only after every comparison is final.
    if let Some(n @ 2..=16) = needed
        && b.g.len().saturating_mul(n) <= 1 << 16
        && order.len() * size * n <= 1 << 18
    {
        for _ in 1..n {
            let (lane, check) = encode_lane(b, order, es, width, size, meter, true)?;
            if check != witnesses {
                return None;
            }
            lanes.push(lane);
        }
    }
    meter.charge(Counter::NodeVisits, es.len() as u64).ok()?;
    let mut roots = Vec::new();
    for e in es {
        let [root] = b.blast(e.index()).ok()?[..] else {
            return None;
        };
        roots.push(root);
    }
    let can_refute = needed.is_some_and(|n| n <= lanes.len());
    Some(Projection {
        roots,
        lanes,
        can_refute,
    })
}

pub(crate) fn attempt(
    cx: &mut Context,
    es: &[Expr],
    order: &[u32],
    cfg: &mut Config,
    meter: &mut Meter<'_>,
) -> Option<(IncrementalAnswer, Option<crate::ArrayModel>)> {
    if !(128..=32_768).contains(&order.len()) || es.len() > 32_768 || cx.any_declared() {
        return None;
    }
    let mut limits = sat::Limits {
        conflicts: (cfg.max_conflicts / 4).min(16_000),
        propagations: (cfg.max_propagations / 4).min(24_000_000),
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
    if !projection.can_refute {
        meter
            .charge(Counter::NodeVisits, b.symbols.len() as u64)
            .ok()?;
    }
    // Preserve native control phases in candidate-only search. On a
    // replicated graph with little room for restarts, changing the order
    // of shared inputs can consume the whole conflict allowance.
    // A completed fold visits each root, scans every nonconstant
    // node twice for its dependencies, then rebuilds every node.
    // Do not spend the remaining model recovery budget on an attempt
    // that cannot finish even the first pass.
    let minimum = 3 * b.g.len() - 2 + projection.roots.len();
    let reduced = if projection.can_refute
        && (projection.lanes.len() == 1 || limits.conflicts >= 256)
        && meter.left_in(|b| b.node_visits) >= minimum as u64
    {
        let trial = aliases::reduce(&b.g, &projection.roots, cap, meter);
        meter.deadline_now().ok()?;
        trial
    } else {
        None
    };
    let (graph, roots) = reduced
        .as_ref()
        .map_or((&b.g, &projection.roots), |r| (&r.graph, &r.roots));
    let mut solver = sat::Solver::new();
    let mut cnf = Cnf::encode(graph, roots, &mut solver, false);
    for &root in roots {
        cnf.assert(root, &mut solver);
    }
    if !projection.can_refute {
        // A search restricted to candidates must yield to the full solver.
        // Prefer enabling Boolean controls before choosing unrelated cells.
        // These are initial phase preferences, never assumptions.
        limits.propagations = limits.propagations.min(12_000_000);
        for (_, bits) in &b.symbols {
            if let [control] = bits.as_slice()
                && let Some(l) = cnf.mapped_lit(*control)
            {
                solver.prefer_selector(!l);
            }
        }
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
        sat::Answer::Sat(bits) => {
            projection.witness(&b, order, &cnf, &bits, reduced.as_ref(), meter)
        }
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
        assert_witness(&mut cx, &goals)?;
        let union = cx.or(x, y)?;
        goals.push(cx.eq(union, zero)?);
        assert!(attempt(&mut cx, &goals));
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
    fn equal_tags_can_share_the_same_witness_lanes() -> Result<(), Error> {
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
        assert_witness(&mut cx, &goals)?;
        let union = cx.or(x, y)?;
        goals.push(cx.eq(union, zero)?);
        assert!(attempt(&mut cx, &goals));
        Ok(())
    }

    #[test]
    fn zero_extended_tags_are_cancelled_only_when_identical() -> Result<(), Error> {
        let mut cx = Context::new();
        let (mut goals, x, _) = states(&mut cx)?;
        let y = cx.symbol("y", Width::W8)?;
        let tag = cx.symbol("tag", Width::W1)?;
        let zero = cx.zero(Width::W8)?;
        let overlap = cx.and(x, y)?;
        goals.push(cx.eq(overlap, zero)?);
        let empty = cx.concat(zero, tag)?;
        let px = cx.concat(x, tag)?;
        let py = cx.concat(y, tag)?;
        goals.push(cx.ne(px, empty)?);
        goals.push(cx.ne(empty, py)?);
        assert_witness(&mut cx, &goals)?;
        goals.push(cx.eq(y, zero)?);
        assert!(attempt(&mut cx, &goals));
        goals.remove(goals.len() - 2);
        let other = cx.not(tag)?;
        let different = cx.concat(zero, other)?;
        goals.push(cx.ne(different, py)?);
        assert_witness(&mut cx, &goals)
    }

    #[test]
    fn different_tags_cannot_be_cancelled() -> Result<(), Error> {
        let mut cx = Context::new();
        let (mut goals, x, y) = states(&mut cx)?;
        let a = cx.symbol("prefix0", Width::W1)?;
        let b = cx.symbol("prefix1", Width::W1)?;
        let p = cx.concat(a, x)?;
        let q = cx.concat(b, y)?;
        goals.push(cx.ne(p, q)?);
        assert_witness(&mut cx, &goals)
    }

    #[test]
    fn a_shared_guard_can_require_both_disjoint_bits() -> Result<(), Error> {
        let mut cx = Context::new();
        let (mut goals, x, _) = states(&mut cx)?;
        let y = cx.symbol("y", Width::W8)?;
        let zero = cx.zero(Width::W8)?;
        let overlap = cx.and(x, y)?;
        goals.push(cx.eq(overlap, zero)?);
        let guard = cx.symbol("guard", Width::W1)?;
        let left = cx.ne(x, zero)?;
        let right = cx.ne(y, zero)?;
        goals.push(cx.select(guard, left, right)?);
        goals.push(cx.select(guard, right, left)?);
        assert_witness(&mut cx, &goals)?;
        goals.push(cx.eq(x, y)?);
        assert!(attempt(&mut cx, &goals));
        Ok(())
    }

    #[test]
    fn repeated_comparisons_can_require_all_input_cell_patterns() -> Result<(), Error> {
        let mut cx = Context::new();
        let mut goals = Vec::new();
        let mut a = cx.array_symbol("input", Width::W1, Width::W32)?;
        let low = cx.zero(Width::W1)?;
        let high = cx.ones(Width::W1)?;
        let zero = cx.zero(Width::W32)?;
        let x = cx.array_select(a, low)?;
        let y = cx.array_select(a, high)?;
        let nx = cx.not(x)?;
        let ny = cx.not(y)?;
        // Both cells are free payload sources. The four signatures are
        // disjoint and every one must occur at some bit position.
        let patterns = [
            cx.and(x, y)?,
            cx.and(x, ny)?,
            cx.and(nx, y)?,
            cx.and(nx, ny)?,
        ];
        for j in 0..28 {
            let at = cx.symbol(format!("at{j}"), Width::W1)?;
            let write = cx.array_store(a, at, patterns[j % patterns.len()])?;
            a = cx.array_symbol(format!("state{j}"), Width::W1, Width::W32)?;
            goals.push(cx.array_eq(a, write)?);
            if j % 7 == 0 {
                let copy = cx.array_symbol(format!("copy{j}"), Width::W1, Width::W32)?;
                goals.push(cx.array_eq(copy, a)?);
                a = copy;
            }
            let value = cx.array_select(a, at)?;
            goals.push(cx.ne(value, zero)?);
        }
        assert_witness(&mut cx, &goals)?;
        goals.push(cx.eq(x, y)?);
        assert!(attempt(&mut cx, &goals));
        Ok(())
    }

    #[test]
    fn cyclic_renamings_keep_the_original_inputs() -> Result<(), Error> {
        let mut cx = Context::new();
        let (mut goals, x, _) = states(&mut cx)?;
        let iw = Width::new(2)?;
        let a = cx.array_symbol("a", iw, Width::W8)?;
        let b = cx.array_symbol("b", iw, Width::W8)?;
        let at = cx.symbol("at", iw)?;
        let write = cx.array_store(a, at, x)?;
        goals.push(cx.array_eq(a, b)?);
        goals.push(cx.array_eq(b, write)?);
        assert_witness(&mut cx, &goals)?;
        let value = cx.array_select(a, at)?;
        goals.push(cx.ne(value, x)?);
        assert!(attempt(&mut cx, &goals));
        Ok(())
    }

    #[test]
    fn word_counters_share_constants_with_data() -> Result<(), Error> {
        let mut cx = Context::new();
        let (mut goals, x, y) = states(&mut cx)?;
        let zero = cx.zero(Width::W8)?;
        let one = cx.constant(&BitVec::wrapping_from_u64(Width::W8, 1))?;
        let count = cx.symbol("counter", Width::W8)?;
        let next = cx.bin(crate::BinOp::Add, count, one)?;
        let empty = cx.eq(next, zero)?;
        // A wrap to zero requires 255 at the counter, even though its
        // zero constant is also compared with the projected payload.
        goals.push(empty);
        goals.push(cx.eq(x, zero)?);
        assert_witness(&mut cx, &goals)?;
        goals.push(cx.ne(x, y)?);
        assert!(attempt(&mut cx, &goals));
        Ok(())
    }

    #[test]
    fn a_uniform_packed_field_can_also_be_a_counter_limit() -> Result<(), Error> {
        let mut cx = Context::new();
        let (mut goals, x, _) = states(&mut cx)?;
        let y = cx.symbol("y", Width::W8)?;
        let tag = cx.symbol("tag", Width::W1)?;
        let count = cx.symbol("count", Width::W8)?;
        let zero = cx.zero(Width::W8)?;
        let one = cx.constant(&BitVec::wrapping_from_u64(Width::W8, 1))?;
        let next = cx.bin(crate::BinOp::Add, count, one)?;
        goals.push(cx.eq(next, zero)?);
        let empty = cx.concat(tag, zero)?;
        let overlap = cx.and(x, y)?;
        let both = cx.concat(tag, overlap)?;
        goals.push(cx.eq(both, empty)?);
        for value in [x, y] {
            let item = cx.concat(tag, value)?;
            goals.push(cx.ne(item, empty)?);
        }
        // Both words must be nonempty and disjoint, requiring two lanes.
        assert_witness(&mut cx, &goals)?;
        goals.push(cx.eq(x, y)?);
        assert!(attempt(&mut cx, &goals));
        Ok(())
    }

    #[test]
    fn scalar_aliases_must_not_hide_arithmetic_on_a_read() -> Result<(), Error> {
        let mut cx = Context::new();
        let (mut goals, x, _) = states(&mut cx)?;
        let copy = cx.symbol("copy", Width::W8)?;
        let zero = cx.zero(Width::W8)?;
        let one = cx.constant(&BitVec::wrapping_from_u64(Width::W8, 1))?;
        let next = cx.bin(crate::BinOp::Add, copy, one)?;
        goals.push(cx.eq(copy, x)?);
        goals.push(cx.eq(next, zero)?);
        let ids = goals.iter().map(|e| e.index()).collect::<Vec<_>>();
        let order = cx.post_order_ids(&ids);
        let mut cfg = Config::default();
        let mut meter = Meter::new(cfg.simplify_budget, None);
        assert!(super::attempt(&mut cx, &goals, &order, &mut cfg, &mut meter).is_none());
        Ok(())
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
