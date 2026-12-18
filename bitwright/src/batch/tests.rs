use super::*;
use crate::{KnownBits, ParseOptions};

#[test]
fn matching_hashes_never_substitute_for_dag_equality() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::W128;
    let x = cx.symbol("x", w)?;
    let y = cx.symbol("y", w)?;
    let c = cx.constant_u128(w, 1)?;
    let d = cx.constant_u128(w, 1 + (1 << 84))?;
    let lo = cx.extract(x, 0, Width::W8)?;
    let hi = cx.extract(x, 64, Width::W8)?;
    let a = cx.bin(BinOp::Mul, x, x)?;
    let b = cx.bin(BinOp::Mul, x, y)?;
    let mut store = Store::new(&cx);
    for (good, bad) in [(x, y), (c, d), (lo, hi), (a, b), (b, a)] {
        let id = store.input(&cx, good)?;
        Store::size(&mut store.cx, &mut store.sizes, id);
        let hint = cx.meta[bad.index() as usize].shash;
        store.roots.insert(hint, id);
        assert_eq!(store.existing(&cx, bad.index()), None);
        assert_eq!(store.existing(&cx, good.index()), Some(id));
        assert_ne!(store.input(&cx, bad)?, id);
    }
    let mut other = Context::new();
    let declared = other.symbol("x", w)?;
    other.declare_known(
        declared,
        KnownBits::new(BitVec::ones(w), BitVec::zero(w)).unwrap(),
    )?;
    assert_eq!(store.existing(&other, declared.index()), None);
    Ok(())
}

#[test]
fn shared_walk_respects_each_limit_and_charges_hits_identically() -> Result<(), Error> {
    let mut st = Store::new(&Context::new());
    let root = st
        .cx
        .parse(
            "((x & ~y | ~x & y) ^ (x ^ y ^ 9)) + ((x ^ 5) * z * 7 + (~(x ^ 5)) * z * 7)",
            &ParseOptions::width(Width::W64),
        )?
        .index();
    let mut caps = [Budget::UNLIMITED; 4];
    caps[0].new_nodes = 0;
    caps[1].rewrites = 0;
    caps[2].node_visits = 0;
    caps[3].pass_work = 0;
    for limit in caps {
        let (res, cost) = st.normalize(root, limit)?;
        assert!(matches!(res, Res::Simplified { expr, .. } if expr == root));
        assert_eq!(cost, Cost::default());
        assert!(st.normal.is_empty());
    }
    let (a, first) = st.normalize(root, Budget::default())?;
    let (b, again) = st.normalize(root, Budget::default())?;
    let (Res::Simplified { expr: x, .. }, Res::Simplified { expr: y, .. }) = (a, b) else {
        unreachable!()
    };
    assert_eq!(x, y);
    assert_ne!(x, root);
    assert_eq!(first, again);
    assert!(first.simplify.new_nodes > 0 && first.simplify.rewrites > 0);
    Ok(())
}

#[test]
fn arm_only_walk_does_not_seed_the_unconditional_column_cache() -> Result<(), Error> {
    let mut st = Store::new(&Context::new());
    let pred = st.cx.symbol("p", Width::W1)?;
    let a = st.cx.parse(
        "((x & ~y | ~x & y) ^ (x ^ y ^ 9)) + ((x ^ 5) * z * 7 + (~(x ^ 5)) * z * 7)",
        &ParseOptions::width(Width::W64),
    )?;
    let b = st.cx.zero(Width::W64)?;
    let root = st.cx.select(pred, a, b)?.index();
    let limit = Budget {
        pass_work: st.cx.post_order_ids(&[root]).len() as u64 * 16,
        ..Budget::default()
    };
    for _ in 0..2 {
        let (arms, cost) = st.normalize(root, limit)?;
        assert_eq!(cost.simplify.pass_work, limit.pass_work);
        assert!(matches!(arms, Res::Simplified { expr,.. } if expr == root));
        let (full, _) = st.normalize(root, Budget::default())?;
        assert!(matches!(full, Res::Simplified { expr,.. } if expr != root));
    }
    Ok(())
}

#[test]
fn failed_copy_leaves_no_mapping_for_the_next_transfer() -> Result<(), Error> {
    let mut src = Context::new();
    let x = src.symbol("x", Width::W64)?;
    let y = src.symbol("y", Width::W64)?;
    let root = src.bin(BinOp::Sub, x, y)?;
    let mut conflict = Context::new();
    conflict.symbol("x", Width::W8)?;
    let mut transfer = transfer::Transfer::default();
    assert!(transfer.copy(&mut conflict, &src, root.index()).is_err());
    let mut fresh = Context::new();
    fresh.symbol("unrelated", Width::W128)?;
    let copied = transfer.copy(&mut fresh, &src, root.index())?;
    assert_eq!(fresh.handle(copied), fresh.import(&src, &[root])?[0]);
    Ok(())
}

#[test]
fn hub_constant_check_decides_truth_and_falsity_with_capped_recheck() -> Result<(), Error> {
    let mut cx = Context::new();
    let o = ParseOptions::width(Width::W64);
    // An expression containing an unresolved non-constant outer sum over a constant hub
    // `((x ^ y) + 2 * (x & y) - x - y)` = 0, plus a non-constant term `z`, so the hub is
    // asked as `What::Hub` and settled even with the capped second `simplify_budget`.
    let e_const_plus_var = cx.parse("((x ^ y) + 2 * (x & y) - x - y) + z", &o)?;
    let e_true_const = cx.parse("0x42 + ((x ^ y) + 2 * (x & y) - x - y) * z", &o)?;
    let hub_cfg = prove::Config::default()
        .with_simplify_fuel(1 << 14)
        .with_escalation(false);
    let session = Session::new(
        Config::default()
            .with_threads(1)
            .with_prove(prove::Config::default().with_simplify_fuel(1 << 14))
            .with_hub(hub_cfg)
            .with_split(Split::shared()),
    );
    let replies = session.run(
        &mut cx,
        &[Ask::constant(e_const_plus_var), Ask::constant(e_true_const)],
    )?;
    assert!(matches!(replies[0].answer, Answer::Varies(_)));
    assert_eq!(
        replies[1].answer,
        Answer::Constant(BitVec::wrapping_from_u64(Width::W64, 0x42))
    );
    Ok(())
}

#[test]
fn sparse_unconditional_bool_hubs_are_skipped_while_nested_mba_hubs_are_kept() -> Result<(), Error>
{
    let mut cx = Context::new();
    let o = ParseOptions::width(Width::W64);
    let mk_session = || {
        Session::new(
            Config::default()
                .with_threads(1)
                .with_split(Split::shared().with_equivalences(false).with_cases(0)),
        )
    };
    let s1 = mk_session();
    let sparse_cmp = cx.parse("((x + 1) == 0x12345678) & ((y ^ 3) != 0)", &o)?;
    let _ = s1.run(&mut cx, &[Ask::simplify(sparse_cmp)])?;
    assert_eq!(s1.stats().hubs, 0);

    let s2 = mk_session();
    let nested_mba = cx.parse("(((x ^ y) + 2 * (x & y) - x - y) + z) == 0x12345678", &o)?;
    let _ = s2.run(&mut cx, &[Ask::simplify(nested_mba)])?;
    let st = s2.stats();
    assert!(st.hubs >= 1 && st.hubs_proved >= 1);
    Ok(())
}
