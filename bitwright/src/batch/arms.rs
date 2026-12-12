//! Eliminate unreachable inner arms before a large, shared DAG is sent to
//! the individual simplification passes. A second use of the inner select
//! outside the dominating guard must still see both choices.

use crate::expr::{Context, OpCode, complementary_conds};

/// The guard of the outer select holds (or fails) along this edge.
pub(super) fn arm(cx: &Context, guard: u32, yes: bool, value: u32) -> u32 {
    let branch = cx.node(value);
    if branch.op != OpCode::Select {
        return value;
    }
    let take = if branch.a == guard {
        yes
    } else if complementary_conds(cx, guard, branch.a) {
        !yes
    } else {
        return value;
    };
    if take { branch.b } else { branch.c }
}

#[cfg(test)]
mod tests {
    use super::super::{Budget, Store};
    use crate::{BinOp, CmpOp, Context, Error, Width};

    fn prune(cx: &mut Context, root: u32) -> Result<u32, Error> {
        let mut store = Store::new(cx);
        std::mem::swap(cx, &mut store.cx);
        // Even the small cases must reach the minimum DAG size.
        let mut outer = root;
        for _ in 0..16 {
            outer = store.cx.c_bin(BinOp::Add, outer, root)?;
        }
        store.normalize(outer, Budget::default())?;
        std::mem::swap(cx, &mut store.cx);
        Ok(store.normal[&root])
    }

    #[test]
    fn prune_only_the_dominated_edges() -> Result<(), Error> {
        let mut cx = Context::new();
        let a = cx.symbol("a", Width::W8)?;
        let b = cx.symbol("b", Width::W8)?;
        let t = cx.symbol("t", Width::W128)?;
        let f = cx.symbol("f", Width::W128)?;
        for (relation, complement) in [
            (CmpOp::Eq, CmpOp::Ne),
            (CmpOp::Ult, CmpOp::Ule),
            (CmpOp::Slt, CmpOp::Sle),
        ] {
            let p = cx.cmp(relation, a, b)?;
            let q = cx.cmp(complement, b, a)?;
            let inner = cx.select(q, t, f)?;
            for (guard, shared_then, shared_else) in [(p, f, t), (q, t, f)] {
                let yes = cx.select(guard, inner, shared_then)?;
                let no = cx.select(guard, shared_else, inner)?;
                let pair = cx.concat(yes, no)?;
                let root = cx.concat(pair, inner)?;
                let reduced = cx.concat(shared_then, shared_else)?;
                let expected = cx.concat(reduced, inner)?;
                assert_eq!(prune(&mut cx, root.index())?, expected.index());
            }
        }
        Ok(())
    }

    #[test]
    fn keep_same_order_and_mixed_signedness() -> Result<(), Error> {
        let mut cx = Context::new();
        let a = cx.symbol("a", Width::W8)?;
        let b = cx.symbol("b", Width::W8)?;
        let p = cx.ult(a, b)?;
        // For a=0, b=255 all three conditions hold.
        for q in [cx.ule(a, b)?, cx.sle(b, a)?] {
            let inner = cx.select(q, a, b)?;
            let root = cx.select(p, inner, b)?;
            assert_eq!(prune(&mut cx, root.index())?, root.index());
        }
        Ok(())
    }

    #[test]
    fn nested_guard_chain_is_iterative() -> Result<(), Error> {
        let mut cx = Context::new();
        let a = cx.symbol("a", Width::W8)?;
        let b = cx.symbol("b", Width::W8)?;
        let p = cx.ult(a, b)?;
        let inner = cx.select(p, a, b)?;
        let mut root = inner;
        for _ in 0..4096 {
            root = cx.select(p, root, b)?;
        }
        assert_eq!(prune(&mut cx, root.index())?, inner.index());
        Ok(())
    }
}
