//! A portfolio retains the semantics of each original question across stages.
#![cfg(feature = "prove")]

mod common;
use bitwright::batch::{Answer, Ask, Cancel, Config, Portfolio, Session, Source, Split};
use bitwright::{Assumptions, Context, Error, ParseOptions, Width, prove};
use common::Canonical;

fn tiny() -> Config {
    Config::default()
        .with_threads(3)
        .with_split(Split::none())
        .with_prove(
            prove::Config::default()
                .with_max_nodes(1)
                .with_samples(0)
                .with_simplify(false)
                .with_escalation(false),
        )
}

#[test]
fn retry_preserves_contexts_order_and_original_constraints() -> Result<(), Error> {
    let second = Config::default()
        .with_threads(6)
        .with_split(Split::none())
        .with_refinement(2)
        .with_shared_normalization(true)
        .with_proof_feedback(true);
    let portfolio = Portfolio::new(tiny()).with_retry(second).with_retry(tiny());
    // Each new context has the same symbols, with a different irrelevant
    // declaration and alternating constraints on the same input bit.
    for round in 0..2 {
        let mut contexts = Vec::new();
        let mut cases = Vec::new();
        for i in 0..48 {
            let mut cx = Context::new();
            for unused in 0..(i + round) % 7 {
                cx.symbol(unused as u64, Width::W8)?;
            }
            let w = Width::new([8, 129, 257, 512][i % 4])?;
            let x = cx.symbol("x", w)?;
            let y = cx.symbol("y", w)?;
            let bit = cx.bit(x, w.bits() - 1)?;
            let guard = if (i / 4 + round) % 2 == 0 {
                bit
            } else {
                cx.not(bit)?
            };
            let mut facts = Assumptions::new();
            facts.assume_true(&mut cx, guard)?;
            let zero = cx.zero(w)?;
            let z = cx.and(x, y)?;
            let lhs = cx.add(z, zero)?;
            let t = cx.bool(true)?;
            contexts.push(cx);
            cases.push((bit, guard, facts, lhs, y, t));
        }
        let asks: Vec<_> = cases
            .iter()
            .enumerate()
            .map(|(i, (bit, _, facts, lhs, y, t))| {
                if i % 7 == 0 {
                    Vec::new()
                } else {
                    vec![
                        Ask::valid(*t),
                        Ask::valid(*bit).under(facts),
                        Ask::simplify(*lhs),
                        Ask::equal(*lhs, *y).under(facts),
                        Ask::valid(*bit).under(facts),
                    ]
                }
            })
            .collect();
        let mut groups: Vec<_> = contexts
            .iter_mut()
            .zip(asks.iter().map(Vec::as_slice))
            .collect();
        let answers = portfolio.run_contexts(&mut groups)?;
        for (i, (a, cx)) in answers.iter().zip(&mut contexts).enumerate() {
            if i % 7 == 0 {
                assert!(a.is_empty());
                continue;
            }
            let (bit, guard, _, lhs, y, _) = cases[i];
            assert_eq!(a.len(), 5);
            assert_eq!(a[0].answer, Answer::Proved);
            assert_eq!(a[1].answer, a[4].answer);
            assert_eq!(a[1].cost, a[4].cost);
            if bit == guard {
                assert_eq!(a[1].answer, Answer::Proved);
            } else {
                let Answer::Refuted(m) = &a[1].answer else {
                    panic!("{:?}", a[1])
                };
                let vs = Canonical::new(cx, &[bit, guard]).eval(m, &[]);
                assert!(!vs[0].bit(0) && vs[1].bit(0));
            }
            assert!(matches!(a[2].answer, Answer::Simplified { .. }));
            let Answer::Refuted(m) = &a[3].answer else {
                panic!("{:?}", a[3])
            };
            let vs = Canonical::new(cx, &[lhs, y, guard]).eval(m, &[]);
            assert!(vs[0] != vs[1] && vs[2].bit(0));
            if round == 1 {
                assert!(a.iter().all(|r| r.source == Source::Stored));
            }
        }
    }
    let stages = portfolio.stages();
    assert!(stages[1].stats().asks > 0);
    assert!(stages[1].stats().asks < stages[0].stats().asks);
    assert_eq!(stages[2].stats().asks, 0);
    portfolio.forget();
    assert!(stages.iter().all(|s| s.stats().store_answers == 0));
    Ok(())
}

#[test]
fn exhausted_and_cancelled_queries_do_not_become_proofs() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::new(257)?;
    let pred = cx.parse("x * y == 19", &ParseOptions::width(w))?;
    let asks = [Ask::valid(pred)];
    let once = Session::new(tiny()).run(&mut cx, &asks)?.remove(0);
    assert!(matches!(once.answer, Answer::Unknown(_)));
    let portfolio = Portfolio::new(tiny()).with_retry(tiny());
    for source in [Source::Solved, Source::Stored] {
        let r = portfolio.run(&mut cx, &asks)?.remove(0);
        assert_eq!(r.answer, once.answer);
        assert_eq!(r.cost.tasks, 2 * once.cost.tasks);
        assert_eq!(r.cost.circuit_nodes, 2 * once.cost.circuit_nodes);
        assert_eq!(r.source, source);
    }
    portfolio.stages()[1].forget();
    let solved = portfolio.run(&mut cx, &asks)?.remove(0);
    assert_eq!(solved.source, Source::Solved);
    let count = portfolio.stages()[1].stats().asks;
    let stop = Cancel::new();
    stop.cancel();
    let q = cx.not(pred)?;
    let r = portfolio.run(&mut cx, &[Ask::valid(q).cancellable(&stop)])?;
    assert_eq!(r[0].answer, Answer::Cancelled);
    assert_eq!(portfolio.stages()[1].stats().asks, count);
    let mut other = Context::new();
    assert!(portfolio.run(&mut other, &asks).is_err());
    assert_eq!(portfolio.stages()[1].stats().asks, count);
    assert_eq!(portfolio.run(&mut cx, &asks)?[0].answer, once.answer);
    Ok(())
}
