//! Adaptive work is optional. Proof reuse and subtree sharing must preserve
//! exact questions, even on cache hits from unrelated caller arenas.
#![cfg(feature = "prove")]

mod common;

use bitwright::batch::{Answer, Ask, Cancel, Config, Session, Source, Split};
use bitwright::engine::Budget;
use bitwright::{Assumptions, BitVec, Context, Error, Expr, ParseOptions, Width, prove};
use common::{Canonical, Rng};

fn settings() -> Config {
    Config::default()
        .with_threads(4)
        .with_split(Split::none())
        .with_refinement(3)
        .with_shared_normalization(true)
        .with_adaptive(true)
        .with_proof_feedback(true)
}

fn simplified(a: &Answer) -> Expr {
    let Answer::Simplified { expr, .. } = a else {
        panic!("{a:?}")
    };
    *expr
}

#[test]
fn feedback_requires_proof_and_replays_models_on_the_original() -> Result<(), Error> {
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W8);
    let varying = cx.parse("x == 7", &opts)?;
    let identity = cx.parse("(x & y) + (x | y) == x + y", &opts)?;
    assert!(cx.as_const(identity)?.is_none());
    // Isolate feedback from all engine rewrites.
    let limits = prove::Config::default()
        .with_simplify_budget(Budget::ZERO)
        .with_escalation(false);
    let s = Session::new(settings().with_prove(limits));
    let asks = [
        Ask::simplify(varying),
        Ask::valid(varying),
        Ask::simplify(identity),
        Ask::valid(identity),
    ];
    let replies = s.run(&mut cx, &asks)?;
    assert_eq!(simplified(&replies[0].answer), varying);
    let Answer::Refuted(model) = &replies[1].answer else {
        panic!("{replies:?}")
    };
    assert!(!Canonical::new(&mut cx, &[varying]).eval(model, &[])[0].bit(0));
    assert_eq!(simplified(&replies[2].answer), cx.bool(true)?);
    assert_eq!(replies[3].answer, Answer::Proved);
    assert!(replies[2].cost.tasks >= 2);
    let again = s.run(&mut cx, &asks)?;
    for (a, b) in replies.iter().zip(again) {
        assert_eq!(b.source, Source::Stored);
        assert_eq!(a.cost, b.cost);
        assert_eq!(a.answer, b.answer);
    }
    let off = Session::new(settings().with_prove(limits).with_proof_feedback(false));
    assert_eq!(
        simplified(&off.run(&mut cx, &asks[..3])?[2].answer),
        identity
    );
    Ok(())
}

#[test]
fn unknowns_and_cancellations_never_become_proofs() -> Result<(), Error> {
    let mut cx = Context::new();
    let pred = cx.parse("x * y == 19", &ParseOptions::width(Width::new(257)?))?;
    let limits = prove::Config::default()
        .with_simplify_budget(Budget::ZERO)
        .with_max_nodes(1)
        .with_samples(0)
        .with_escalation(false);
    let session = Session::new(settings().with_prove(limits));
    let stop = Cancel::new();
    stop.cancel();
    let cancelled = session.run(&mut cx, &[Ask::simplify(pred).cancellable(&stop)])?;
    assert_eq!(cancelled[0].answer, Answer::Cancelled);
    for _ in 0..2 {
        let answers = session.run(&mut cx, &[Ask::valid(pred), Ask::simplify(pred)])?;
        assert!(matches!(answers[0].answer, Answer::Unknown(_)));
        assert_eq!(simplified(&answers[1].answer), pred);
    }
    Ok(())
}

#[test]
fn facts_stay_local_across_mixed_widths_and_threads() -> Result<(), Error> {
    for threads in [1, 6] {
        let s = Session::new(settings().with_threads(threads));
        let mut contexts = Vec::new();
        let mut paths = Vec::new();
        for i in 0..48 {
            let mut cx = Context::new();
            for unused in 0..(i * 3) {
                cx.symbol(unused as u64, Width::W32)?;
            }
            let x = cx.symbol("x", Width::new(129)?)?;
            let pred = cx.bit(x, 128)?;
            let mut path = Assumptions::new();
            if i % 2 == 0 {
                path.assume_false(&mut cx, pred)?;
            } else {
                path.assume_true(&mut cx, pred)?;
            }
            paths.push((pred, path));
            contexts.push(cx);
        }
        let asks: Vec<_> = paths
            .iter()
            .map(|(p, path)| [Ask::simplify(*p).under(path), Ask::valid(*p).under(path)])
            .collect();
        let mut groups: Vec<_> = contexts
            .iter_mut()
            .zip(asks.iter().map(|a| a.as_slice()))
            .collect();
        let answers = s.run_contexts(&mut groups)?;
        for (i, (a, cx)) in answers.iter().zip(&mut contexts).enumerate() {
            assert_eq!(simplified(&a[0].answer), cx.bool(i % 2 == 1)?);
            assert_eq!(a[0].cost, answers[i % 2][0].cost);
            match &a[1].answer {
                Answer::Refuted(model) if i % 2 == 0 => {
                    assert!(!Canonical::new(cx, &[paths[i].0]).eval(model, &[])[0].bit(0))
                }
                Answer::Proved if i % 2 == 1 => {}
                _ => panic!("{a:?}"),
            }
        }
    }
    Ok(())
}

#[test]
fn shared_columns_and_complementary_products_preserve_every_bit() -> Result<(), Error> {
    let s = Session::new(settings());
    for w in [
        Width::W8,
        Width::new(37)?,
        Width::W64,
        Width::W128,
        Width::new(257)?,
    ] {
        let mut cx = Context::new();
        let opts = ParseOptions::width(w);
        let common = "(x & ~y | ~x & y) ^ (x ^ y ^ 9)";
        let a = cx.parse(
            &format!("({common}) + ((x ^ 5) * z * 7 + (~(x ^ 5)) * z * 7)"),
            &opts,
        )?;
        let b = cx.parse(
            &format!("({common}) + ((x ^ 5) * z * 7 + (~(x ^ 4)) * z * 7)"),
            &opts,
        )?;
        let result = s.run(&mut cx, &[Ask::simplify(a), Ask::simplify(b)])?;
        let roots = [
            a,
            b,
            simplified(&result[0].answer),
            simplified(&result[1].answer),
        ];
        assert_ne!(roots[2], roots[3]);
        let reference = Canonical::new(&mut cx, &roots);
        let mut rng = Rng(0x5307_9691_4231_7325);
        for i in 0..256 {
            let vx = if w == Width::W8 {
                BitVec::from_u64(w, i).unwrap()
            } else {
                rng.biased(w)
            };
            let env = [
                ("x".into(), vx),
                ("y".into(), rng.biased(w)),
                ("z".into(), rng.biased(w)),
            ];
            let v = reference.eval(&env, &[]);
            assert_eq!(&v[..2], &v[2..]);
        }
    }
    Ok(())
}

#[test]
fn a_witness_against_a_stronger_branch_cannot_refute_the_original() -> Result<(), Error> {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W8)?;
    let g = cx.symbol("g", Width::W1)?;
    let h = cx.symbol("h", Width::W1)?;
    let low = cx.bit(x, 0)?;
    let f = cx.zext(low, Width::W128)?;
    let a = cx.constant_u64(Width::W128, 3)?;
    let b = cx.constant_u64(Width::W128, 5)?;
    let u = cx.mul(f, a)?;
    let v = cx.mul(f, b)?;
    let p = cx.eq(u, a)?;
    let q = cx.eq(v, b)?;
    let pq = cx.and(p, q)?;
    let gh = cx.and(g, h)?;
    let body = cx.and(pq, gh)?;
    let varying = cx.not(body)?;
    // The branch proof ignores the disconnected guards. One guard now
    // excludes its counterexample, leaving an identically true predicate.
    let session = Session::new(settings());
    let check = [Ask::valid(varying), Ask::simplify(varying)];
    let replies = session.run(&mut cx, &check)?;
    let Answer::Refuted(m) = &replies[0].answer else {
        panic!("{replies:?}")
    };
    let simplified = simplified(&replies[1].answer);
    let vals = Canonical::new(&mut cx, &[varying, simplified]).eval(m, &[]);
    assert_eq!(vals[0], vals[1]);
    assert!(!vals[0].bit(0));
    cx.declare_known(
        g,
        bitwright::KnownBits::new(BitVec::ones(Width::W1), BitVec::zero(Width::W1)).unwrap(),
    )?;
    let guarded = session.run(&mut cx, &check)?;
    assert_eq!(guarded[0].answer, Answer::Proved);
    Ok(())
}
