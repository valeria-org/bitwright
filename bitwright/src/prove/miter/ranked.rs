//! Order Boolean inputs by bit significance for word-level conditionals.
//! Keep corresponding bits adjacent across the words. Carry-dominated
//! expressions can share cofactors from the low end, whereas comparisons
//! usually need the most significant bits first. The order only affects
//! proof cost. A live output or an exhausted budget defers to the prover.

use super::{Blaster, Config, Context, Counter, Expr, FALSE, Meter, OpCode, diagram};

pub(crate) fn candidate(cx: &Context, e: Expr, cfg: &Config) -> bool {
    use OpCode::*;
    let m = cx.meta[e.index() as usize];
    let has = |op: OpCode| m.ops & (1u128 << op as u8) != 0;
    cfg.max_nodes >= 4096
        && cfg.max_conflicts >= 512
        && cfg.max_propagations >= 8192
        && m.height >= 40
        && m.tree >= 2048
        && has(Select)
        && (has(Ult) || has(Ule))
        && matches!(cx.node(e.index()).op, Eq | Ne | And | Or | Not | Select)
        && !cx.any_declared()
}

pub(crate) fn refute(
    cx: &mut Context,
    e: Expr,
    cfg: &Config,
    meter: &mut Meter<'_>,
) -> Option<bool> {
    use OpCode::*;
    meter.deadline_now().ok()?;
    // A very tall expression can share almost all of its children.
    // Cap the walk itself before materializing a postorder.
    let cap = cfg.max_nodes.min(8192) as u32;
    let size = cx
        .dag_size_ids(&[e.index()], cap, &mut || meter.visit())
        .ok()?;
    if !matches!(size, crate::expr::Bounded::Exact(96..)) {
        return None;
    }
    meter.deadline_now().ok()?;
    let order = cx.post_order_ids(&[e.index()]);
    meter.charge(Counter::NodeVisits, order.len() as u64).ok()?;
    let mut inputs = Vec::new();
    let mut width = 0;
    let (mut compares, mut selects, mut masks, mut adds) = (0, 0, 0, 0);
    for &id in &order {
        let n = cx.node(id);
        let w = usize::from(n.width);
        if w > 64 {
            return None;
        }
        match n.op {
            Sym => {
                if inputs.len() >= 8 {
                    return None;
                }
                width = width.max(w);
                inputs.push((id, vec![FALSE; w]));
            }
            Ule | Ult => compares += 1,
            Select => selects += 1,
            And | Or | Xor => masks += 1,
            Add | Sub => adds += 1,
            Not | Const | Ne | Eq | LShr | AShr | Shl | Extract | Zext | Sext | Concat => {}
            _ => return None,
        }
    }
    if width < 8 || compares < width || selects < 2 * width || masks < 2 * width {
        return None;
    }
    let cap = cfg.max_nodes.min(250_000);
    let mut b = Blaster::new(cx, cap);
    b.g.limit_nodes(cap);
    // Prefer the low bits for sparse constant masks and ripple carries.
    // On arithmetic-heavy paths try the comparison's high end first.
    let low_first = 3 * adds <= masks && adds < 3 * width;
    for i in 0..width {
        let bit = if low_first { i } else { width - 1 - i };
        for (_, v) in &mut inputs {
            if let Some(l) = v.get_mut(bit) {
                *l = b.g.input();
            }
        }
    }
    for (id, v) in inputs {
        b.bits.insert(id, v);
    }
    let mut charged = 0;
    for id in order {
        if b.bits.contains_key(&id) {
            continue;
        }
        meter.deadline_now().ok()?;
        let bits = b.node(id).ok()?;
        if b.too_large || b.g.refused_gate() {
            return None;
        }
        let cost = b.g.len() - charged + bits.len();
        meter.charge(Counter::PassWork, cost as u64).ok()?;
        charged = b.g.len();
        b.bits.insert(id, bits);
    }
    let root = b.bits.get(&e.index())?;
    if root.len() != 1 {
        return None;
    }
    diagram::ordered(&b.g, root, cfg.max_nodes, cfg.max_propagations / 2, meter)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        Error, Width,
        engine::{Budget, Clock, Deadline},
    };

    struct Stopped;
    impl Clock for Stopped {
        fn now_ticks(&self) -> u64 {
            1
        }
    }

    #[test]
    fn both_orders_require_every_live_bit_to_agree() -> Result<(), Error> {
        for heavy in [false, true] {
            let mut cx = Context::new();
            let x = cx.symbol("x", Width::W8)?;
            let y = cx.symbol("y", Width::W8)?;
            let z = cx.symbol("z", Width::W1)?;
            let k = cx.zext(z, Width::W8)?;
            let mut a = x;
            for i in 1..=24 {
                let c = cx.constant_u64(Width::W8, 7 * i)?;
                let low = cx.ult(a, c)?;
                let mask = cx.or(a, c)?;
                let rhs = cx.xor(a, y)?;
                let lhs = if heavy { cx.add(mask, rhs)? } else { mask };
                let q = cx.select(low, lhs, rhs)?;
                let p = cx.ult(y, c)?;
                a = cx.select(p, q, a)?;
            }
            // Disjoint carries give the same sum modulo 256.
            let common = cx.and(a, y)?;
            let union = cx.or(a, y)?;
            let sum = cx.add(a, y)?;
            let exact = cx.add(common, union)?;
            let wrong = cx.add(exact, k)?;
            let other = cx.mul(a, y)?;
            let cfg = Config::default();
            for (rhs, expected) in [(exact, Some(true)), (wrong, Some(false)), (other, None)] {
                let root = cx.ne(sum, rhs)?;
                assert!(candidate(&cx, root, &cfg));
                assert!(!candidate(&cx, root, &cfg.with_max_nodes(100)));
                let mut meter = Meter::new(cfg.simplify_budget, None);
                assert_eq!(refute(&mut cx, root, &cfg, &mut meter), expected);
                assert!(meter.spent.node_visits > 96);
                let mut empty = Meter::new(Budget::ZERO, None);
                assert_eq!(refute(&mut cx, root, &cfg, &mut empty), None);
                let deadline = Deadline::new(&Stopped, 1);
                let mut timed = Meter::new(cfg.simplify_budget, Some(deadline));
                assert_eq!(refute(&mut cx, root, &cfg, &mut timed), None);
            }
        }
        Ok(())
    }
}
