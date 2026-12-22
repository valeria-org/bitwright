//! Refute a disequality between two permutations of the same writes.
//! Two writes may cross if their indices are distinct, or if equality
//! of the two indices implies equality of the written values. Checking
//! only inversions preserves the order of all other pairs.

use super::{Context, Counter, Expr, IdMap, IdSet, Meter, OpCode};
use crate::{BitVec, memory::Memory};

#[derive(Clone, Copy, Default)]
struct Bits {
    mask: u64,
    value: u64,
}

impl Bits {
    fn low(width: u16, value: u64) -> Self {
        let mask = u64::MAX >> (64 - width.min(64));
        Self {
            mask,
            value: value & mask,
        }
    }
}

struct Write {
    rank: usize,
    index: u32,
    value: u32,
    base: Option<u32>,
    offset: BitVec,
    bits: Bits,
}

impl Write {
    fn new(
        cx: &Context,
        rank: usize,
        index: u32,
        value: u32,
        facts: &IdMap<u32, Bits>,
    ) -> Option<Self> {
        let (base, offset) = Memory::split_bounded(cx, cx.handle(index), 8).ok()?;
        let base = base.map(|e| e.index());
        let mut bits = match base {
            Some(id) => facts.get(&id).copied().unwrap_or_default(),
            None => Bits::low(offset.width().bits(), 0),
        };
        // mask covers a contiguous low part, so a wrap at the full
        // width or a carry out of the known bits cannot affect it.
        bits.value = bits.value.wrapping_add(offset.limbs()[0]) & bits.mask;
        Some(Self {
            rank,
            index,
            value,
            base,
            offset,
            bits,
        })
    }

    fn commutes(&self, cx: &Context, other: &Self) -> bool {
        if self.value == other.value
            || self.base == other.base && self.offset != other.offset
            || (self.bits.value ^ other.bits.value) & self.bits.mask & other.bits.mask != 0
        {
            return true;
        }
        // Under a collision, either each value is the same function of
        // its address, or equal offsets also give us equal bases.
        same(cx, self.value, other.value, self.index, other.index)
            || self.offset == other.offset
                && matches!((self.base,other.base),(Some(a),Some(b)) if same(cx,self.value,other.value,a,b))
    }
}

/// Congruence of an identical operation on equal inputs. Preserve the
/// whole node including non-operand fields such as the bit-slice offset.
fn same(cx: &Context, x: u32, y: u32, a: u32, b: u32) -> bool {
    if x == a && y == b {
        return true;
    }
    let mut node = cx.node(x);
    let arity = node.op.arity();
    if arity >= 1 && node.a == a {
        node.a = b;
    }
    if arity >= 2 && node.b == a {
        node.b = b;
    }
    if arity >= 3 && node.c == a {
        node.c = b;
    }
    node == cx.node(y)
}

fn equal(
    cx: &Context,
    mut left: u32,
    mut right: u32,
    facts: &IdMap<u32, Bits>,
    meter: &mut Meter<'_>,
) -> Option<bool> {
    let mut first = Vec::new();
    let mut ranks: IdMap<(u32, u32), Vec<usize>> = IdMap::default();
    while left != right {
        if first.len() >= 1024 {
            return Some(false);
        }
        let (l, r) = (cx.node(left), cx.node(right));
        if l.op != OpCode::ArrStore || r.op != OpCode::ArrStore {
            return Some(false);
        }
        meter.charge(Counter::PassWork, 10).ok()?;
        ranks.entry((r.b, r.c)).or_default().push(first.len());
        first.push((l.b, l.c));
        (left, right) = (l.a, r.a);
    }
    let mut after: Vec<Write> = Vec::with_capacity(first.len());
    for (index, value) in first.into_iter().rev() {
        let Some(rank) = ranks.get_mut(&(index, value)).and_then(Vec::pop) else {
            return Some(false);
        };
        let current = Write::new(cx, rank, index, value, facts)?;
        meter.charge(Counter::PassWork, after.len() as u64).ok()?;
        if after
            .iter()
            .any(|w| w.rank < rank && !current.commutes(cx, w))
        {
            return Some(false);
        }
        after.push(current);
    }
    Some(true)
}

pub(super) fn refute(cx: &Context, es: &[Expr], meter: &mut Meter<'_>) -> Option<bool> {
    let mut pending: Vec<_> = es.iter().map(|e| (e.index(), true)).collect();
    let mut seen = IdSet::default();
    let mut different = Vec::new();
    let mut facts = IdMap::default();
    // Only unit consequences of the supplied assertions are facts.
    while let Some((id, pos)) = pending.pop() {
        if !seen.insert((id, pos)) {
            continue;
        }
        meter.charge(Counter::NodeVisits, 1).ok()?;
        let n = cx.node(id);
        match (n.op, pos) {
            (OpCode::Not, _) => pending.push((n.a, !pos)),
            (OpCode::And, true) | (OpCode::Or, false) => pending.extend([(n.a, pos), (n.b, pos)]),
            (OpCode::ArrEq, false) => different.push((n.a, n.b)),
            (OpCode::Extract, _) if n.b == 0 && n.width == 1 => {
                facts.insert(n.a, Bits::low(1, u64::from(pos)));
            }
            (OpCode::Eq, true) | (OpCode::Ne, false) => {
                for (a, b) in [(n.a, n.b), (n.b, n.a)] {
                    let x = cx.node(a);
                    if x.op == OpCode::Extract
                        && x.b == 0
                        && let Some(v) = cx.const_val(b)
                    {
                        facts.insert(x.a, Bits::low(x.width, v.limbs()[0]));
                    }
                }
            }
            _ => {}
        }
    }
    for (a, b) in different {
        if equal(cx, a, b, &facts, meter)? {
            return Some(true);
        }
    }
    Some(false)
}

/// A cheap interpretation for update chains that may overlap. Consecutive
/// addresses often put one write on top of a differently aligned write.
/// The caller evaluates the entire original query before returning SAT.
pub(super) fn trial(cx: &Context, order: &[u32], meter: &mut Meter<'_>) -> Option<super::Decision> {
    meter.deadline_now().ok()?;
    use super::{ArraySymbolId, prove};
    use crate::{ConcreteArray, SymbolId};
    if cx.any_declared()
        || order.len() > 100_000
        || !order.iter().any(|&v| cx.node(v).op == OpCode::ArrStore)
    {
        return None;
    }
    meter
        .charge(Counter::NodeVisits, 2 * order.len() as u64)
        .ok()?;
    let mut model = Vec::new();
    let mut arrays = Vec::new();
    for &id in order {
        let n = cx.node(id);
        match n.op {
            OpCode::Sym => {
                let v = BitVec::wrapping_from_u64(cx.width_of(id), model.len() as u64 + 1);
                model.push((cx.symbol_key(SymbolId(n.a))?.clone(), v));
            }
            OpCode::ArrSym => {
                let sym = ArraySymbolId(n.a);
                let (idx, elem) = cx.array_symbol_sort(sym)?;
                // A uniform array cannot witness a permutation of cells.
                let mut a = ConcreteArray::constant(idx, BitVec::zero(elem)).store(
                    BitVec::wrapping_from_u64(idx, 1),
                    BitVec::wrapping_from_u64(elem, 1),
                );
                // Identical arrays cannot witness interchanging two
                // independent inputs. Vary a second cell across symbols.
                let tag = BitVec::wrapping_from_u64(elem, arrays.len() as u64);
                if !tag.is_zero() {
                    a.entries.insert(BitVec::zero(idx), tag);
                }
                arrays.push((cx.array_symbol_key(sym)?.clone(), a));
            }
            _ if n.op.as_ext().is_some() => return None,
            _ => {}
        }
    }
    Some((prove::IncrementalAnswer::Sat(model), Some(arrays)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Error, UnOp, Width, engine::Budget};

    #[test]
    fn a_reordering_needs_congruence_or_distinct_addresses() -> Result<(), Error> {
        let mut cx = Context::new();
        let a = cx.array_symbol("a", Width::W8, Width::W8)?;
        let i = cx.symbol("i", Width::W8)?;
        let j = cx.symbol("j", Width::W8)?;
        let x = cx.un(UnOp::Not, i)?;
        let y = cx.un(UnOp::Not, j)?;
        let w = Width::W1;
        let bit = cx.extract(i, 0, w)?;
        let even = cx.un(UnOp::Not, bit)?;
        let odd = cx.extract(j, 0, w)?;
        for (value, commutes) in [(y, true), (j, false)] {
            let u = cx.array_store(a, i, x)?;
            let uv = cx.array_store(u, j, value)?;
            let v = cx.array_store(a, j, value)?;
            let vu = cx.array_store(v, i, x)?;
            let eq = cx.array_eq(uv, vu)?;
            let different = cx.un(UnOp::Not, eq)?;
            let mut meter = Meter::new(Budget::default(), None);
            assert_eq!(refute(&cx, &[different], &mut meter), Some(commutes));
            assert_eq!(refute(&cx, &[even, odd, different], &mut meter), Some(true));
            let mut empty = Meter::new(Budget::ZERO, None);
            assert_eq!(refute(&cx, &[different], &mut empty), None);
        }
        Ok(())
    }
}
