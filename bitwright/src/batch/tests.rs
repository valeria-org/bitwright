use super::*;
use crate::{KnownBits, ParseOptions};

#[test]
fn replayed_word_proofs_preserve_work_and_stopping_state() -> Result<(), Error> {
    let mut cx = Context::new();
    let root = cx.parse(
        "trunc<16>((x:32 >>u 16) + (extract<32, 32>(s:64) >>u 16) \
         + zext<32>((x + extract<32, 32>(s) & 0xffff) <u (x & 0xffff)))",
        &ParseOptions::width(Width::W16),
    )?;
    let asks = [Ask::simplify(root)];
    // At 1,650 units the proof exhausts the remaining pass work. Skipping
    // its debit on replay used to change both the end and the expression.
    for budget in [Budget::default(), Budget::default().with_pass_work(1650)] {
        let prove = prove::Config::default()
            .with_proved_words(true)
            .with_simplify_budget(budget);
        let cfg = Config::default()
            .with_split(Split::shared())
            .with_prove(prove);
        for threads in [1, 8] {
            let session = Session::new(cfg.with_threads(threads));
            let first = session.run(&mut cx, &asks)?;
            // Drop the session reply but keep the engine's proof cache.
            session.forget();
            let again = session.run(&mut cx, &asks)?;
            assert_eq!(again[0].source, Source::Solved);
            assert_eq!(first, again);
        }
    }
    Ok(())
}

#[test]
fn hub_case_depth_does_not_limit_the_same_predicate_as_a_question() -> Result<(), Error> {
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W64);
    // Two levels prove the product identity. At the first level one half
    // remains unresolved, and that half is also needed by the primary proof.
    let lhs = "select(a <u 5, select(z <u 5, x * y, y + z), w) * select(a <u 5, select(z <u 5, y + z, x * y), v)";
    let rhs = "select(a <u 5, (y + z) * (x * y), w * v)";
    let valid = cx.parse(&format!("{lhs} == {rhs}"), &opts)?;
    let expr = cx.parse(&format!("(q == 0) ^ ({lhs} == {rhs})"), &opts)?;
    let prove = prove::Config::default()
        .with_simplify(false)
        .with_sweeping(false)
        .with_max_conflicts(100);
    let shared = Split::shared().with_equivalences(false);
    for (split, cases) in [
        (shared.with_hub_cases(0), 0),
        (shared, 1),
        (shared.with_hub_cases(u8::MAX), 2),
    ] {
        let cfg = Config::default().with_prove(prove).with_split(split);
        let session = Session::new(cfg);
        session.run(&mut cx, &[Ask::simplify(expr)])?;
        assert_eq!(session.stats().case_splits, cases);
        assert_eq!(session.stats().hubs_proved, u64::from(cases == 2));
        let primary = [Ask::valid(valid)];
        let reply = session.run(&mut cx, &primary)?;
        assert_eq!(reply[0].answer, Answer::Proved);
        assert_eq!(reply, Session::new(cfg).run(&mut cx, &primary)?);
    }
    Ok(())
}

#[test]
fn one_question_uses_workers_for_independent_equivalences() -> Result<(), Error> {
    let mut cx = Context::new();
    // Both equivalences are discovered only when advancing the single ask.
    let root = cx.parse(
        "((x | y) + (x & y)) * (x + y) ^ ((u | v) + (u & v)) * (u + v)",
        &ParseOptions::width(Width::W64),
    )?;
    let cfg = Config::default().with_split(Split::shared());
    let asks = [Ask::simplify(root)];
    let serial = Session::new(cfg.with_threads(1));
    let parallel = Session::new(cfg.with_threads(2));
    let expected = serial.run(&mut cx, &asks)?;
    assert_eq!(parallel.run(&mut cx, &asks)?, expected);
    assert!(parallel.stats().hubs_proved >= 2);
    assert_eq!(serial.inner.lock().workers, 1);
    assert_eq!(parallel.inner.lock().workers, 2);
    Ok(())
}

#[test]
fn stopped_whole_asks_do_not_start_extra_workers() -> Result<(), Error> {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W64)?;
    let y = cx.symbol("y", Width::W64)?;
    let stop = Cancel::new();
    stop.cancel();
    let asks = [Ask::simplify(x), Ask::simplify(y).cancellable(&stop)];
    for refinement in [0, 1] {
        let session = Session::new(
            Config::default()
                .with_threads(2)
                .with_refinement(refinement),
        );
        let replies = session.run(&mut cx, &asks)?;
        assert!(matches!(replies[0].answer, Answer::Simplified { .. }));
        assert_eq!(replies[1].answer, Answer::Cancelled);
        assert_eq!(session.inner.lock().workers, 1);
        let again = session.run(&mut cx, &asks)?;
        assert_eq!(again[0].source, Source::Stored);
        assert_eq!(again[1], replies[1]);
        assert_eq!(session.inner.lock().workers, 0);
    }
    Ok(())
}

#[test]
fn cancelled_fillers_do_not_plan_hubs_or_sample_constants() -> Result<(), Error> {
    let mut cx = Context::new();
    let root = cx.parse(
        "((x ^ y) + 2 * (x & y) - x - y) + z",
        &ParseOptions::width(Width::W64),
    )?;
    let session = Session::new(Config::default().with_split(Split::shared()));
    let stop = Cancel::new();
    stop.cancel();
    let stopped = Ask::simplify(root).cancellable(&stop);
    let asks = [stopped.clone(), Ask::constant(root).cancellable(&stop)];
    let replies = session.run(&mut cx, &asks)?;
    for r in replies {
        assert_eq!((r.answer, r.cost), (Answer::Cancelled, Cost::default()));
    }
    assert_eq!(session.stats().hubs, 0);
    assert_eq!(session.stats().store_answers, 0);
    assert!(
        session
            .run(&mut cx, &[Ask::valid(root).cancellable(&stop)])
            .is_err()
    );
    // A live duplicate still plans the hub and both receive its answer.
    let replies = session.run(&mut cx, &[stopped.clone(), Ask::simplify(root)])?;
    assert!(matches!(replies[0].answer, Answer::Simplified { .. }));
    assert_eq!(replies[0], replies[1]);
    assert!(session.stats().hubs_proved > 0);
    let hit = session.run(&mut cx, &[stopped])?;
    assert_eq!(hit[0].source, Source::Stored);
    assert_eq!(hit[0].answer, replies[0].answer);
    Ok(())
}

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

/// One round of a keyed mixer over 20 unknown bits, never equal to a constant: the mixer
/// theory enumerates the bits, in 16 stripes.
fn mixer(cx: &mut Context) -> Expr {
    let round = |k: u64| {
        let t = format!("({k} * (zext<64>(trunc<20>(p)) ^ {k}))");
        format!("({k} * ({t} ^ (({t} >>u 32) >>u ({t} >>u 60))))")
    };
    let (a, b) = (round(0x3188_e5d3_9d63_b2d3), round(0x9b1d_b13a_6e8e_3927));
    let text = format!("({a} ^ {b}) != 0x661a3797479e6266");
    cx.parse(&text, &ParseOptions::width(Width::W64)).unwrap()
}

#[test]
fn a_call_starts_no_more_threads_than_it_may_use() -> Result<(), Error> {
    let started = |session: &Session| -> Result<_, Error> {
        let mut cx = Context::new();
        let asks = [Ask::valid(mixer(&mut cx))];
        // (The only task is the caller's, so its threads are started here.)
        let before = crate::threads::STARTED.get();
        let reply = session.run(&mut cx, &asks)?.remove(0);
        Ok((crate::threads::STARTED.get() - before, reply))
    };
    let (none, expected) = started(&Session::new(Config::default().with_threads(1)))?;
    assert_eq!((none, &expected.answer), (0, &Answer::Proved));
    let (two, reply) = started(&Session::new(Config::default().with_threads(3)))?;
    assert_eq!((two, &reply), (2, &expected));
    // With a host's helpers a proof keeps to one thread: the pool would not know of others.
    let pool = Arc::new(Pool::new(4));
    let shared = Session::new(Config::default().with_threads(8)).with_helpers(pool);
    assert_eq!(started(&shared)?, (0, expected));
    Ok(())
}
