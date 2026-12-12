//! A single batch can draw work from independent caller contexts.
#![cfg(feature = "prove")]

use bitwright::batch::{Answer, Ask, Cancel, Config, Session, Source, Split};
use bitwright::ext::Registry;
use bitwright::{Assumptions, BitVec, Context, ContextConfig, Error, Facts, KnownBits, Width};
use std::sync::Arc;

#[test]
fn repeated_paths_share_one_answer_per_ordered_set_of_facts() -> Result<(), Error> {
    let mut contexts: Vec<_> = (0..256).map(|_| Context::new()).collect();
    let mut inputs = Vec::new();
    for (i, cx) in contexts.iter_mut().enumerate() {
        let w = Width::new(129)?;
        let x = cx.symbol("x", w)?;
        let low = cx.bit(x, 0)?;
        let mut path = Assumptions::new();
        if i % 2 == 0 {
            path.assume_false(cx, low)?;
        } else {
            path.assume_true(cx, low)?;
        }
        inputs.push((low, path));
    }
    let asks: Vec<_> = inputs
        .iter()
        .map(|(e, a)| [Ask::simplify(*e).under(a)])
        .collect();
    for split in [Split::none(), Split::default()] {
        let session = Session::new(Config::default().with_split(split).with_threads(6));
        let mut groups: Vec<_> = contexts
            .iter_mut()
            .zip(asks.iter().map(|a| a.as_slice()))
            .collect();
        let answers = session.run_contexts(&mut groups)?;
        let stats = session.stats();
        assert_eq!(stats.tasks_solved, 2);
        assert_eq!(stats.store_answers, 2);
        assert_eq!(stats.asks_repeated, 254);
        for (i, (answers, cx)) in answers.iter().zip(&mut contexts).enumerate() {
            let Answer::Simplified { expr, .. } = answers[0].answer else {
                panic!("expected simplification")
            };
            assert_eq!(expr, cx.bool(i % 2 == 1)?);
        }
    }
    Ok(())
}

#[test]
fn limited_products_remain_unknown_across_replays() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::new(257)?;
    let p = cx.parse("x * y == 19", &bitwright::ParseOptions::width(w))?;
    let cfg = bitwright::prove::Config::default()
        .with_max_nodes(1)
        .with_samples(0)
        .with_simplify(false)
        .with_escalation(false);
    let session = Session::new(Config::default().with_split(Split::none()).with_prove(cfg));
    for source in [Source::Solved, Source::Stored] {
        let replies = session.run(&mut cx, &[Ask::valid(p)])?;
        assert!(matches!(replies[0].answer, Answer::Unknown(_)));
        assert_eq!(replies[0].source, source);
    }
    Ok(())
}

#[test]
fn unrelated_symbols_do_not_disable_regrouping() -> Result<(), Error> {
    let mut cx = Context::new();
    let opts = bitwright::ParseOptions::width(Width::W64);
    let e = cx.parse(
        "(x ^ y) + z * w + 2 * (x & y) + udiv(z, w | 1) + (x + y) * -1",
        &opts,
    )?;
    let target = cx.parse("z * w + udiv(z, w | 1)", &opts)?;
    let config = Config::default().with_split(Split::eager()).with_threads(3);
    let ask = [Ask::equal(e, target)];
    let alone = Session::new(config).run(&mut cx, &ask)?;
    let mut other = Context::new();
    let mut unrelated = Vec::new();
    for i in 0..129u64 {
        unrelated.push(Ask::simplify(other.symbol(i, Width::W8)?));
    }
    let session = Session::new(config);
    let together = session.run_contexts(&mut [(&mut other, &unrelated), (&mut cx, &ask)])?;
    assert_eq!(together[1], alone);
    assert_eq!(session.stats().regrouped, 1);
    Ok(())
}

#[test]
fn unused_registries_are_released_without_losing_stats() -> Result<(), Error> {
    let session = Session::new(Config::default());
    let mut common = Context::new();
    let same = common.bool(true)?;
    let mut previous = std::sync::Weak::new();
    for _ in 0..4 {
        let registry = Arc::new(Registry::builder().build());
        let mut next = Context::with_registry(ContextConfig::default(), registry.clone());
        let other = next.bool(false)?;
        session.run_contexts(&mut [
            (&mut common, &[Ask::valid(same)]),
            (&mut next, &[Ask::valid(other)]),
        ])?;
        assert!(previous.upgrade().is_none());
        previous = Arc::downgrade(&registry);
    }
    assert_eq!(session.stats().asks, 8);
    assert_eq!(session.stats().asks_stored, 3);
    Ok(())
}

#[test]
fn equivalent_questions_share_work_and_return_local_handles() -> Result<(), Error> {
    let mut a = Context::new();
    let mut b = Context::new();
    let mut c = Context::new();
    let mut empty = Context::new();
    let x = a.symbol("x", Width::W8)?;
    // Unused declarations and node numbering do not affect a question.
    b.symbol("unused", Width::W32)?;
    let y = b.symbol("x", Width::W8)?;
    let z = c.symbol("x", Width::W8)?;
    let mut left = Assumptions::new();
    let mut right = Assumptions::new();
    let mut other = Assumptions::new();
    let zero = BitVec::zero(Width::W8);
    let one = BitVec::one(Width::W8);
    left.assume(&mut a, x, Facts::constant(&zero))?;
    right.assume(&mut b, y, Facts::constant(&zero))?;
    other.assume(&mut c, z, Facts::constant(&one))?;
    let cancelled = Cancel::new();
    cancelled.cancel();
    for split in [Split::none(), Split::default(), Split::shared()] {
        for threads in [1, 4] {
            let session = Session::new(Config::default().with_threads(threads).with_split(split));
            let got = session.run_contexts(&mut [
                (
                    &mut a,
                    &[
                        Ask::simplify(x).under(&left).cancellable(&cancelled),
                        Ask::constant(x),
                    ],
                ),
                (&mut empty, &[]),
                (&mut c, &[Ask::simplify(z).under(&other)]),
                (&mut b, &[Ask::simplify(y).under(&right), Ask::constant(y)]),
            ])?;
            assert!(got[1].is_empty());
            assert!(matches!(got[0][1].answer, Answer::Varies(_)));
            assert_eq!(got[0][1], got[3][1]);
            assert_eq!(got[0][0].cost, got[3][0].cost);
            for (idx, cx, expected) in [(0, &a, zero), (2, &c, one), (3, &b, zero)] {
                let Answer::Simplified { expr, .. } = got[idx][0].answer else {
                    panic!("expected simplification of group {idx}");
                };
                assert_eq!(cx.as_const(expr)?, Some(expected));
            }
            let stats = session.stats();
            assert_eq!((stats.asks, stats.asks_repeated), (5, 2));
            let again = session.run(&mut c, &[Ask::simplify(z).under(&other)])?;
            assert_eq!(again[0].source, Source::Stored);
            assert_eq!(again[0].answer, got[2][0].answer);
            assert_eq!(session.stats().tasks_solved, stats.tasks_solved);
            session.forget();
            let after = session.stats();
            assert_eq!((after.store_nodes, after.store_answers), (0, 0));
            assert_eq!(after.asks, 6);
            assert_eq!(after.flushes, 1);
        }
    }
    Ok(())
}

#[test]
fn declarations_widths_and_registries_have_independent_stores() -> Result<(), Error> {
    let registry = Arc::new(Registry::builder().build());
    let mut scopes = [
        Context::new(),
        Context::new(),
        Context::new(),
        Context::new(),
        Context::with_registry(ContextConfig::default(), registry.clone()),
        Context::with_registry(
            ContextConfig::default(),
            Arc::new(Registry::builder().build()),
        ),
        Context::with_registry(ContextConfig::default(), registry),
        Context::with_config(ContextConfig::default().with_fact_work(33)),
    ];
    let mut asks = Vec::new();
    for (i, cx) in scopes.iter_mut().enumerate() {
        let w = if i == 2 { Width::W16 } else { Width::W8 };
        let x = cx.symbol("x", w)?;
        if i == 1 || i == 3 {
            cx.declare_known(x, KnownBits::new(BitVec::ones(w), BitVec::zero(w)).unwrap())?;
        }
        let zero = cx.zero(w)?;
        asks.push([Ask::equal(x, zero)]);
    }
    let mut groups: Vec<_> = scopes
        .iter_mut()
        .zip(asks.iter().map(|a| a.as_slice()))
        .collect();
    let session = Session::new(Config::default().with_threads(5).with_split(Split::none()));
    let got = session.run_contexts(&mut groups)?;
    for (i, r) in got.iter().enumerate() {
        if i == 1 || i == 3 {
            assert_eq!(r[0].answer, Answer::Proved);
        } else {
            assert!(matches!(r[0].answer, Answer::Refuted(_)));
        }
    }
    let stats = session.stats();
    assert_eq!(stats.asks_repeated, 2);
    assert_eq!(stats.tasks_solved, 6);
    groups.reverse();
    let again = session.run_contexts(&mut groups)?;
    assert!(again.iter().all(|r| r[0].source == Source::Stored));
    assert_eq!(session.stats().tasks_solved, stats.tasks_solved);
    let limited = Session::new(Config::default().with_store_nodes(1));
    limited.run_contexts(&mut groups)?;
    limited.run_contexts(&mut groups)?;
    assert_eq!(limited.stats().flushes, 1);
    Ok(())
}

#[test]
fn invalid_inputs_leave_no_scheduled_jobs() -> Result<(), Error> {
    let mut a = Context::new();
    let mut b = Context::new();
    let x = a.symbol("x", Width::W1)?;
    let y = b.symbol("x", Width::W1)?;
    let mut facts = Assumptions::new();
    facts.assume_true(&mut a, x)?;
    let session = Session::new(Config::default());
    assert!(session.run_contexts(&mut [])?.is_empty());
    for bad in [Ask::valid(x), Ask::valid(y).under(&facts)] {
        assert!(
            session
                .run_contexts(&mut [(&mut a, &[Ask::valid(x)]), (&mut b, &[bad]),])
                .is_err()
        );
    }
    let got = session.run_contexts(&mut [
        (&mut a, &[Ask::valid(x).under(&facts)]),
        (&mut b, &[Ask::valid(y)]),
    ])?;
    assert_eq!(got[0][0].answer, Answer::Proved);
    assert!(matches!(got[1][0].answer, Answer::Refuted(_)));
    Ok(())
}
