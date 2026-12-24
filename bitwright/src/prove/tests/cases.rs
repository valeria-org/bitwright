//! Questions decided by the case stage ([`Config::case_splits`]) and by enumerating small
//! domains ([`Config::enumeration_work`]), at a devirtualizer's per-question limits.

use super::*;
use crate::FnEnv;

fn walk() -> Config {
    Config::default()
        .with_simplify_fuel(1 << 14)
        .with_sweeping(false)
        .with_max_conflicts(2_000)
        .with_max_propagations(20_000)
        .with_max_nodes(200_000)
}

#[test]
fn retry_credits_are_bounded_by_unspent_work() {
    use crate::engine::Budget;
    let cfg = walk();
    let spent = cfg.simplify_budget;
    let left = Limits {
        conflicts: 970,
        propagations: 0,
    };
    let retry = recovery_config(&cfg, &spent, left);
    assert_eq!(retry.limits(), left);
    assert_eq!(retry.simplify_budget, split::share(&spent, 16));
    assert_eq!(retry.enumeration_work, 64 * spent.pass_work);
    assert_eq!(retry.max_nodes, cfg.max_nodes / 16);
    assert!(!retry.sweeping);
    let cfg = cfg.with_enumeration_work(7);
    let ample = recovery_config(&cfg, &Budget::ZERO, Limits::conflicts(u64::MAX));
    assert_eq!(ample.simplify_budget, spent);
    assert_eq!(ample.limits(), cfg.limits());
    assert_eq!(ample.enumeration_work, 7);
}

#[cfg(feature = "mba")]
#[test]
fn a_reduced_word_finishes_within_the_alternate_allowance() {
    use std::fmt::Write;

    // The prefix is a shared, deep spelling of one word. For any resulting t,
    // (~t & mask) + t - (t & !mask) = mask, so f vanishes modulo 2^64.
    let mut src = String::from("let n0 = x:64;");
    for i in 1..=8 {
        let j = i - 1;
        write!(src, "let n{i} = (((n{j} ^ y) + 2*(n{j} & y)) - y) ^ {i};").unwrap();
    }
    let mask = 0xda15_1515_u64;
    let c = 0xb6db_6db6_db6d_b6db_u64;
    write!(
        src,
        "let t = rotl(n8 + 7,13); let a = ~t & {mask}; let d = t & {}; \
         let b = a+t; let f = b*{c} - d*{c} - {}; \
         zext<64>(~extract<11,32>(rotl(f*(t^127),6)+8192) & 0x400101) == 0x400101",
        !mask,
        mask.wrapping_mul(c),
    )
    .unwrap();
    let budget = crate::engine::Budget::fuel(16384)
        .with_pass_work(6144)
        .with_mba_steps(0);
    let cfg = walk()
        .with_simplify_budget(budget)
        .with_max_conflicts(1)
        .with_max_propagations(100);
    let mut cx = Context::new();
    let p = cx.parse(&src, &ParseOptions::width(Width::W64)).unwrap();
    let mut q = Question::valid(&mut cx, p, &cfg).unwrap();
    assert!(matches!(
        q.solve(&mut cx, cfg.limits()).unwrap(),
        Outcome::Proved(_)
    ));
    let stats = q.stats().totals();
    assert!(stats.simplification.decided);
    assert!(stats.simplification.spent.pass_work <= 2 * budget.pass_work);
    assert_eq!(
        (stats.conflicts, stats.propagations, stats.nodes),
        (0, 0, 0)
    );
}

#[test]
fn residual_case_discovery_has_a_ceiling_even_with_unused_primary_fuel() {
    use crate::engine::Budget;
    let mut cx = Context::new();
    let p = cx
        .parse(
            "select(x == 1, select(y == 2, 3, 4), 5) == 3",
            &ParseOptions::width(Width::W64),
        )
        .unwrap();
    let id = cx.id(p).unwrap();
    let cfg = walk().with_simplify_budget(Budget::UNLIMITED);
    let cap = Budget::fuel(1 << 13);
    let credit = split::residual_case_budget(&cx, id, &cfg, Budget::ZERO);
    assert_eq!(credit.with_pass_work(cap.pass_work), cap);
    assert!(credit.pass_work < cap.pass_work);
    let cfg = cfg.with_case_budget(Budget::fuel(128));
    assert_eq!(
        split::residual_case_budget(&cx, id, &cfg, Budget::ZERO).node_visits,
        128
    );

    // Without two distinct choices even the unsuccessful probe is charged.
    let p = cx
        .parse(
            "select(x == 1, y, 5) == 3",
            &ParseOptions::width(Width::W64),
        )
        .unwrap();
    let left = Budget::fuel(50);
    let credit = split::residual_case_budget(&cx, cx.id(p).unwrap(), &cfg, left);
    assert_eq!(credit.with_pass_work(left.pass_work), left);
    assert!(credit.pass_work < left.pass_work);
}

#[test]
fn saturated_leaf_admission_includes_external_constraints() {
    // The false leaf by itself is trivial, and its constraint is satisfiable.
    // Admit the full constrained problem by visits, not by remaining rewrite work.
    let mut cx = Context::new();
    let p = cx
        .parse("x:64 == 123", &ParseOptions::width(Width::W64))
        .unwrap();
    let never = cx.bool(false).unwrap();
    let goal = cx.id(never).unwrap();
    let constraint = cx.id(p).unwrap();
    for (visits, fits) in [(8, false), (12, true)] {
        let stage = split::CaseStage {
            engine: crate::engine::Engine::standard(),
            goal,
            source: goal,
            cons: vec![constraint],
            external_constraints: 1,
            cfg: walk().with_case_budget(crate::engine::Budget::fuel(visits).with_pass_work(0)),
        };
        let mut stats = CaseSplits::default();
        let verdict = stage
            .run(&mut cx, Limits::conflicts(0), &mut stats, false, None)
            .unwrap();
        if fits {
            assert!(matches!(verdict, split::Verdict::Refuted(_)));
        } else {
            assert!(matches!(verdict, split::Verdict::Open(Some((_, true)))));
            assert_eq!((stats.cases, stats.open), (1, 1));
        }
    }
}

#[test]
fn a_false_case_is_not_a_counterexample_under_inconsistent_constraints() {
    let mut cx = Context::new();
    let never = cx.bool(false).unwrap();
    let never = cx.id(never).unwrap();
    let stage = split::CaseStage {
        engine: crate::engine::Engine::standard(),
        goal: never,
        source: never,
        cons: vec![never],
        external_constraints: 1,
        cfg: walk(),
    };
    let verdict = stage
        .run(
            &mut cx,
            Limits::conflicts(0),
            &mut CaseSplits::default(),
            false,
            None,
        )
        .unwrap();
    assert!(matches!(verdict, split::Verdict::Proved));
}

/// Whether `src` (64-bit) is `value` everywhere, under `cfg`; the outcome and `src`.
fn ask(cx: &mut Context, src: &str, value: u64, cfg: &Config) -> (Outcome, Expr) {
    let e = cx.parse(src, &ParseOptions::width(Width::W64)).unwrap();
    let k = cx.constant_u64(Width::W64, value).unwrap();
    let p = cx.eq(e, k).unwrap();
    let mut q = Question::valid(cx, p, cfg).unwrap();
    (q.solve(cx, cfg.limits()).unwrap(), e)
}

/// The refutation is real: `e` is not `value` at the model.
fn refutes(cx: &mut Context, e: Expr, value: u64, out: &Outcome) {
    let Outcome::Refuted(model) = out else {
        panic!("expected a refutation, got {out:?}");
    };
    assert_ne!(cx.eval(&[e], &model[..]).unwrap()[0].to_u64(), Some(value));
}

#[test]
fn projected_case_labels_can_refute_without_sat() {
    let mut cx = Context::new();
    let cfg = walk()
        .with_max_conflicts(0)
        .with_max_propagations(0)
        .with_max_nodes(0)
        .with_enumeration_work(0)
        .with_case_splits(0);
    // Both words have to hit independent 32-bit labels; ordinary random samples
    // almost always take the fallback. High bits need not be constrained.
    let src = "select(trunc<32>(a:64) == 0x12345678, \
               select(trunc<32>(b:64) == 0x8abcdef0, c:64, 0x1111), 0x1111)";
    let (out, e) = ask(&mut cx, src, 0x1111, &cfg);
    refutes(&mut cx, e, 0x1111, &out);
}

#[test]
fn a_payload_behind_needle_guards_is_refuted_by_its_cases() {
    // One constant except where three disguised tags meet their labels, which no sample does.
    let src = "select(((a ^ 0x1111) * 3 == 0x15c3a7dd5) & ((b + 77) * 5 == 0x16ef94a3c) \
               & ((c ^ 0xabc) * 7 == 0x2f7c7b9f2a), \
               (y * 0x9e3779b97f4a7c15 ^ (y >>u 29)) * 0xbf58476d1ce4e5b9, 0x61e6fc733610c2c4)";
    let value = 0x61e6_fc73_3610_c2c4;
    // (With more propagations the search alone finds the tags.)
    let cfg = walk().with_max_propagations(4_000);
    let mut cx = Context::new();
    let (out, _) = ask(&mut cx, src, value, &cfg.with_escalation(false));
    assert!(matches!(out, Outcome::Unknown(_)), "{out:?}");
    let mut cx = Context::new();
    let (out, e) = ask(&mut cx, src, value, &cfg);
    refutes(&mut cx, e, value, &out);
}

#[test]
fn a_knapsack_guard_over_a_small_field_is_enumerated() {
    // A subset sum of a 16-bit field's bits against the sum of one value: a needle in 2^16.
    let mut rng = Rng(11);
    let weights: Vec<u64> = (0..16).map(|_| rng.next()).collect();
    let target = (0..16)
        .filter(|k| 0x5a4d >> k & 1 == 1)
        .fold(0u64, |s, k| s.wrapping_add(weights[k]));
    let sum: Vec<String> = (0..16)
        .map(|k| format!("select(extract<{k}, 1>(t:16), {:#x}:64, 0)", weights[k]))
        .collect();
    let src = format!("select({} == {target:#x}, 0x20:64, 0x10)", sum.join(" + "));
    // Exercise enumeration on its own. The affine preimage pass can also solve
    // this guard directly, even with escalation disabled.
    let cfg = walk().with_affine_bits_max_bits(0);
    let without = cfg.with_escalation(false);
    let mut cx = Context::new();
    let (out, _) = ask(&mut cx, &src, 0x10, &without);
    assert!(matches!(out, Outcome::Unknown(_)), "{out:?}");
    let mut cx = Context::new();
    let (out, e) = ask(&mut cx, &src, 0x10, &cfg.with_case_splits(0));
    refutes(&mut cx, e, 0x10, &out);
}

/// A 32-bit FNV-1a hash of `x:32`'s bytes taken 16 times over, at `x`.
fn fnv(x: u32) -> u32 {
    (0..16).fold(0x811c_9dc5u32, |h, r| {
        (h ^ (x >> (8 * (r % 4)) & 0xff)).wrapping_mul(0x0100_0193)
    })
}

/// That hash of `x:32`, as source.
fn fnv_src() -> String {
    let mut h = "0x811c9dc5:32".to_string();
    for r in 0..16 {
        let lo = 8 * (r % 4);
        h = format!("(({h}) ^ zext<32>(extract<{lo}, 8>(x:32))) * 0x1000193");
    }
    h
}

/// `out` is undecided under an exact guard, for a check no search decides, and the guard
/// holds at `x = 0xc0ffee` and not next to it.
fn guarded_by_the_hash(cx: &mut Context, out: &Outcome) {
    let Outcome::Unknown(why) = out else {
        panic!("expected an undecided question, got {out:?}");
    };
    let Unknown::Guarded {
        unless,
        exact: true,
        ..
    } = why
    else {
        panic!("expected an exact guard, got {why:?}");
    };
    assert_eq!(why.reason(), &Unknown::Opaque, "{why:?}");
    assert!(!why.is_budget());
    for (x, holds) in [(0xc0ffee, true), (0xc0ffef, false), (0, false)] {
        let env = FnEnv(|_: &SymbolKey, w: Width| Some(BitVec::wrapping_from_u64(w, x)));
        assert_eq!(
            cx.eval(&[*unless], &env).unwrap()[0].is_zero(),
            !holds,
            "at {x:#x}"
        );
    }
}

/// The walk's configuration with a simplifier too small to read the hash, so that a check of
/// it is one the prover asks the question without.
fn small() -> Config {
    walk().with_simplify_fuel(64)
}

#[test]
fn a_hash_check_no_search_decides_is_reported_as_the_guard() {
    // The address is 0x10 unless the hash of x is the one of 0xc0ffee: no sample meets it, and
    // as many bits are compared as x has, so about one x does; nothing is searched for it.
    let src = format!(
        "select({} == {:#x}, 0x20:64, 0x10)",
        fnv_src(),
        fnv(0xc0ffee)
    );
    // Read in the goal as the simplifier left it.
    let mut cx = Context::new();
    let (out, _) = ask(&mut cx, &src, 0x10, &walk());
    guarded_by_the_hash(&mut cx, &out);
    // Read before simplifying, and asked by its sides: no circuit, no search.
    let mut cx = Context::new();
    let e = cx.parse(&src, &ParseOptions::width(Width::W64)).unwrap();
    let k = cx.constant_u64(Width::W64, 0x10).unwrap();
    let p = cx.eq(e, k).unwrap();
    let mut q = Question::valid(&mut cx, p, &small()).unwrap();
    let out = q.solve(&mut cx, small().limits()).unwrap();
    guarded_by_the_hash(&mut cx, &out);
    let stats = q.stats();
    assert!(stats.opaque);
    assert_eq!((stats.conflicts, stats.nodes), (0, 0));
    // Without the reading, the search runs out.
    let mut cx = Context::new();
    let (out, _) = ask(&mut cx, &src, 0x10, &small().with_opaque_checks(false));
    assert!(
        matches!(&out, Outcome::Unknown(why) if why.reason() != &Unknown::Opaque),
        "{out:?}"
    );
}

#[test]
fn batch_guards_are_replayable_in_each_callers_context() -> Result<(), Error> {
    use crate::batch::{Answer, Ask, Session, Source, Split};

    let src = format!(
        "select({} == {:#x}, 0x20:64, 0x10)",
        fnv_src(),
        fnv(0xc0ffee)
    );
    for refinement in [0, 1] {
        let session = Session::new(
            crate::batch::Config::default()
                .with_prove(small())
                .with_split(Split::none())
                .with_refinement(refinement),
        );
        for source in [Source::Solved, Source::Stored] {
            let mut cx = Context::new();
            if source == Source::Stored {
                cx.symbol("unrelated", Width::W128)?;
            }
            let e = cx.parse(&src, &ParseOptions::width(Width::W64))?;
            let k = cx.constant_u64(Width::W64, 0x10)?;
            let p = cx.eq(e, k)?;
            let reply = session.run(&mut cx, &[Ask::valid(p)])?.remove(0);
            assert_eq!(reply.source, source);
            let Answer::Unknown(why) = reply.answer else {
                panic!("expected an undecided hash check")
            };
            guarded_by_the_hash(&mut cx, &Outcome::Unknown(why));
        }
    }
    Ok(())
}

#[test]
fn a_side_of_a_hash_check_that_fails_refutes_the_question() {
    // Where the hash does not match, the value is 0x10 but at one y: a counterexample of
    // that side, with any x the hash does not match at, is one of the question.
    let src = format!(
        "select({} == {:#x}, 0x20:64, select(y == 0x1234567, 0x30, 0x10))",
        fnv_src(),
        fnv(0xc0ffee)
    );
    let mut cx = Context::new();
    let (out, e) = ask(&mut cx, &src, 0x10, &small());
    refutes(&mut cx, e, 0x10, &out);
}

#[test]
fn a_question_both_sides_of_a_hash_check_hold_is_proved() {
    // Odd whichever way the hash goes.
    let src = format!(
        "select({} == {:#x}, y | 1, y + (~y & 1)) & 1",
        fnv_src(),
        fnv(0xc0ffee)
    );
    let mut cx = Context::new();
    let (out, _) = ask(&mut cx, &src, 1, &small());
    assert!(matches!(out, Outcome::Proved(_)), "{out:?}");
}
