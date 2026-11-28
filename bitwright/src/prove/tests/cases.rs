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
fn a_payload_behind_needle_guards_is_refuted_by_its_cases() {
    // One constant except where three disguised tags meet their labels, which no sample does.
    let src = "select(((a ^ 0x1111) * 3 == 0x15c3a7dd5) & ((b + 77) * 5 == 0x16ef94a3c) \
               & ((c ^ 0xabc) * 7 == 0x2f7c7b9f2a), \
               (y * 0x9e3779b97f4a7c15 ^ (y >>u 29)) * 0xbf58476d1ce4e5b9, 0x61e6fc733610c2c4)";
    let value = 0x61e6_fc73_3610_c2c4;
    let mut cx = Context::new();
    let (out, _) = ask(&mut cx, src, value, &walk().with_escalation(false));
    assert!(matches!(out, Outcome::Unknown(_)), "{out:?}");
    let mut cx = Context::new();
    let (out, e) = ask(&mut cx, src, value, &walk());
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
    let without = walk().with_escalation(false);
    let mut cx = Context::new();
    let (out, _) = ask(&mut cx, &src, 0x10, &without);
    assert!(matches!(out, Outcome::Unknown(_)), "{out:?}");
    let mut cx = Context::new();
    let (out, e) = ask(&mut cx, &src, 0x10, &walk().with_case_splits(0));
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
