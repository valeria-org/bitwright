//! Prove a cell read before a sequence of writes equals a read afterwards.
//! Peel updates in execution order. On a hit, it suffices that the stored
//! value reads the original cell and that no intervening write hit it.
//! These sufficient conditions involve only scalar addresses. A model of
//! their negation says nothing about the original arrays.
use super::{
    Blaster, Config,
    aig::{FALSE, L, TRUE},
    blast, cells,
};
use crate::{
    BinOp, BitVec, Context, Expr,
    engine::budget::{Counter, Meter},
    expr::OpCode,
    hash::IdSet,
    memory::Memory,
};

/// Compare indices as (x + a) == (y + b) iff (x - y) == (b - a).
/// If x itself is y + j, the left hand side reduces to j. Everything
/// is at the index width, including additions that wrap.
fn alias(b: &mut Blaster<'_>, left: u32, right: u32, meter: &mut Meter<'_>) -> Option<L> {
    if left == right {
        return Some(TRUE);
    }
    let width = b.cx.node(left).width;
    if width > 64
        || width != b.cx.node(right).width
        || b.cx.has_arrays(left)
        || b.cx.has_arrays(right)
    {
        return None;
    }
    meter
        .charge(Counter::PassWork, 64 + 8 * u64::from(width))
        .ok()?;
    let split = |id| {
        let (base, offset) = Memory::split_bounded(b.cx, b.cx.handle(id), 32).ok()?;
        Some((base.map(|v| v.index()), offset))
    };
    let (x, a) = split(left)?;
    let (y, d) = split(right)?;
    if x == y {
        return Some(if a == d { TRUE } else { FALSE });
    }
    for (u, v, lo, hi) in [(x, y, a, d), (y, x, d, a)] {
        if let (Some(u), Some(v)) = (u, v) {
            let n = b.cx.node(u);
            if n.op == OpCode::Add && (n.a == v || n.b == v) {
                let residual = b.blast(if n.a == v { n.b } else { n.a }).ok()?;
                let delta = BitVec::apply_bin(BinOp::Sub, &hi, &lo).ok()?;
                return Some(blast::eq(&mut b.g, &residual, &blast::konst(&delta)));
            }
        }
    }
    let mut bits = |base| match base {
        Some(id) => b.blast(id).ok(),
        None => Some(blast::small(width as usize, 0)),
    };
    let (lhs, rhs) = (bits(x)?, bits(y)?);
    let diff = blast::sub(&mut b.g, &lhs, &rhs);
    let delta = BitVec::apply_bin(BinOp::Sub, &d, &a).ok()?;
    Some(blast::eq(&mut b.g, &diff, &blast::konst(&delta)))
}

fn sufficient(b: &mut Blaster<'_>, old: u32, new: u32, meter: &mut Meter<'_>) -> Option<L> {
    let (before, after) = (b.cx.node(old), b.cx.node(new));
    let mut writes = Vec::new();
    let mut array = after.a;
    while array != before.a {
        let n = b.cx.node(array);
        if n.op != OpCode::ArrStore || writes.len() >= 64 {
            return None;
        }
        writes.push((n.b, n.c));
        array = n.a;
    }
    if writes.is_empty() {
        return None;
    }
    let mut same = alias(b, before.b, after.b, meter)?;
    for (index, value) in writes.into_iter().rev() {
        meter.deadline_now().ok()?;
        let hit = alias(b, after.b, index, meter)?;
        let read = b.cx.node(value);
        let mut matches = FALSE;
        if read.op == OpCode::ArrSelect {
            matches = alias(b, before.b, read.b, meter)?;
            let mut source = read.a;
            let mut remaining = 64;
            while source != before.a && matches != FALSE {
                let n = b.cx.node(source);
                if n.op != OpCode::ArrStore || remaining == 0 {
                    matches = FALSE;
                    break;
                }
                remaining -= 1;
                let interferes = alias(b, read.b, n.b, meter)?;
                matches = b.g.and(matches, interferes ^ 1);
                source = n.a;
            }
        }
        same = b.g.mux(hit, matches, same);
        if b.g.refused_gate() {
            return None;
        }
    }
    Some(same)
}

pub(crate) fn refute(
    cx: &mut Context,
    es: &[Expr],
    order: &[u32],
    cfg: &mut Config,
    meter: &mut Meter<'_>,
) -> bool {
    if order.len() > 8_192 || cx.any_declared() {
        return false;
    }
    let mut pending = es.iter().map(|e| (e.index(), true)).collect::<Vec<_>>();
    let mut seen = IdSet::default();
    let mut guards = Vec::new();
    let mut pair = None;
    while let Some((id, positive)) = pending.pop() {
        if !seen.insert((id, positive)) {
            continue;
        }
        if meter.charge(Counter::NodeVisits, 1).is_err() {
            return false;
        }
        let n = cx.node(id);
        match (n.op, positive) {
            (OpCode::Not, _) => pending.push((n.a, !positive)),
            (OpCode::And, true) | (OpCode::Or, false) => {
                pending.extend([(n.a, positive), (n.b, positive)]);
            }
            (OpCode::Eq, false) | (OpCode::Ne, true)
                if cx.node(n.a).op == OpCode::ArrSelect && cx.node(n.b).op == OpCode::ArrSelect =>
            {
                // A store's base is an earlier node in this arena.
                pair = Some(if cx.node(n.a).a < cx.node(n.b).a {
                    (n.a, n.b)
                } else {
                    (n.b, n.a)
                });
            }
            _ if !cx.has_arrays(id) => guards.push((id, positive)),
            _ => {}
        }
    }
    let Some((old, new)) = pair else { return false };
    if order.iter().any(|&id| cx.node(id).op.as_ext().is_some()) {
        return false;
    }
    let cap = cfg.max_nodes.min(64_000);
    let mut b = Blaster::new(cx, cap);
    b.g.limit_nodes(cap);
    let Some(same) = sufficient(&mut b, old, new, meter) else {
        return false;
    };
    let mut roots = vec![same ^ 1];
    for (id, positive) in guards {
        let Ok(bits) = b.blast(id) else { return false };
        let [bit] = bits[..] else { return false };
        roots.push(bit ^ u32::from(!positive));
    }
    !b.too_large
        && !b.g.refused_gate()
        && b.g.len() <= cap
        && b.arrays.is_empty()
        && b.ext_calls.is_empty()
        && cells::inconsistent(&b.g, &roots, cfg, meter)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Error, Width};

    fn attempt(cx: &mut Context, assertions: &[Expr]) -> bool {
        let ids = assertions.iter().map(|e| e.index()).collect::<Vec<_>>();
        let order = cx.post_order_ids(&ids);
        let mut cfg = Config::default();
        let mut meter = Meter::new(cfg.simplify_budget, None);
        refute(cx, assertions, &order, &mut cfg, &mut meter)
    }

    #[test]
    fn only_a_proved_noninterference_can_skip_the_prior_writes() -> Result<(), Error> {
        let mut cx = Context::new();
        let w = Width::new(4)?;
        let base = cx.array_symbol("base", w, Width::W8)?;
        let x = cx.symbol("x", w)?;
        let y = cx.symbol("y", w)?;
        let i = cx.symbol("i", w)?;
        let n = cx.constant_u64(w, 4)?;
        let end_x = cx.add(x, n)?;
        let end_y = cx.add(y, n)?;
        let ok_x = cx.ule(x, end_x)?;
        let ok_y = cx.ule(y, end_y)?;
        let low = cx.ule(end_x, y)?;
        let high = cx.ule(end_y, x)?;
        let apart = cx.or(low, high)?;
        let inside = cx.ult(i, n)?;
        let mut updates = base;
        for k in 0..4 {
            let at = cx.constant_u64(w, k)?;
            let src = cx.add(x, at)?;
            let dst = cx.add(at, y)?;
            let value = cx.array_select(updates, src)?;
            updates = cx.array_store(updates, dst, value)?;
        }
        let src = cx.add(x, i)?;
        let dst = cx.add(i, y)?;
        let a = cx.array_select(base, src)?;
        let b = cx.array_select(updates, dst)?;
        let different = cx.ne(a, b)?;
        let same = cx.eq(b, a)?;
        let unequal = cx.not(same)?;
        for goal in [different, unequal] {
            assert!(attempt(&mut cx, &[ok_x, ok_y, apart, inside, goal]));
            assert!(!attempt(&mut cx, &[ok_x, ok_y, inside, goal]));
            assert!(!attempt(&mut cx, &[ok_x, ok_y, apart, goal]));
            assert!(!attempt(&mut cx, &[apart, inside, goal]));
        }
        let optional = cx.or(different, inside)?;
        assert!(!attempt(&mut cx, &[ok_x, ok_y, apart, optional]));
        Ok(())
    }

    #[test]
    fn an_unknown_value_only_invalidates_the_hit_branch() -> Result<(), Error> {
        let mut cx = Context::new();
        let w = Width::new(2)?;
        let base = cx.array_symbol("base", w, w)?;
        let x = cx.symbol("x", w)?;
        let y = cx.symbol("y", w)?;
        let z = cx.symbol("z", w)?;
        let i = cx.symbol("i", w)?;
        let a = cx.array_select(base, x)?;
        let updated = cx.array_store(base, y, a)?;
        let updated = cx.array_store(updated, z, i)?;
        let b = cx.array_select(updated, i)?;
        let goal = cx.ne(a, b)?;
        let hit = cx.eq(i, y)?;
        let miss = cx.ne(i, z)?;
        assert!(attempt(&mut cx, &[goal, hit, miss]));
        assert!(!attempt(&mut cx, &[goal, hit]));
        Ok(())
    }
}
