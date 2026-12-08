//! Regression tests for Track 0 bugs (N1–N13) across `Assumptions`, `Incremental`, `Solver`,
//! `facts::fp`, `expr::fp`, `smtlib::import`, and `engine::pass::order`.

#![cfg(all(feature = "prove", feature = "smtlib"))]

use std::sync::Arc;

use bitwright::engine::{Engine, Run};
use bitwright::ext::{ExtOp, ExtSig, Invertible, Registry};
use bitwright::fp::{FpCmpOp, FpFormat, FpOp, FpTest, RoundingMode};
use bitwright::prove::{Incremental, IncrementalAnswer, Limits};
use bitwright::smtlib;
use bitwright::solve::{Config as SolveConfig, Solver, Status};
use bitwright::{
    Assumptions, BinOp, BitVec, Context, ContextConfig, KnownBits, ParseOptions, Query, SymbolKey,
    Truth, Width,
};

#[test]
fn n1_n9_assumptions_zero_offset_rebase_merges_and_detects_infeasibility() {
    let mut cx = Context::new();
    // Arena order: a < b < c.
    let a = cx.symbol("a", Width::W32).unwrap();
    let b = cx.symbol("b", Width::W32).unwrap();
    let c = cx.symbol("c", Width::W32).unwrap();
    let four = cx.constant_u64(Width::W32, 4).unwrap();
    let b_plus_4 = cx.add(b, four).unwrap();
    let a_minus_4 = cx.sub(a, four).unwrap();
    let c_eq_b4 = cx.eq(c, b_plus_4).unwrap();
    let b_eq_a_m4 = cx.eq(b, a_minus_4).unwrap();
    let c_ne_a = cx.ne(c, a).unwrap();

    let mut assump = Assumptions::new();
    assump.assume_true(&mut cx, c_eq_b4).unwrap();
    assump.assume_true(&mut cx, b_eq_a_m4).unwrap();
    assert_eq!(
        cx.prove_under(Query::Eq(c, a), &assump).unwrap().truth,
        Truth::True,
        "c == b + 4 && b == a - 4 must prove c == a"
    );
    assump.assume_true(&mut cx, c_ne_a).unwrap();
    assert!(
        assump.is_infeasible(),
        "c == b + 4 && b == a - 4 && c != a must be infeasible"
    );

    // N9: `Assumptions::PartialEq` must distinguish declaration revisions.
    let mut cx2 = Context::new();
    let x = cx2.symbol("x", Width::W8).unwrap();
    let z = cx2.zero(Width::W8).unwrap();
    let p = cx2.ne(x, z).unwrap();
    let mut a1 = Assumptions::new();
    a1.assume_true(&mut cx2, p).unwrap();
    cx2.declare_known(
        x,
        KnownBits::new(
            BitVec::wrapping_from_u64(Width::W8, 0xf0),
            BitVec::zero(Width::W8),
        )
        .unwrap(),
    )
    .unwrap();
    let mut a2 = Assumptions::new();
    a2.assume_true(&mut cx2, p).unwrap();
    assert_ne!(a1, a2);
}

#[test]
fn n2_incremental_ext_injectivity_not_poisoned_by_temporary_declare_known() {
    // An `ExtOp` that is injective in arg 1 ONLY when arg 0 is known odd (`k & 1 == 1`).
    struct ConditionalInj;
    impl ExtOp for ConditionalInj {
        fn name(&self) -> &str {
            "test.cond_inj"
        }
        fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
            match args {
                [k, x] if *k == Width::W8 && *x == Width::W8 => {
                    Ok(ExtSig::new(&[("y", Width::W8)]))
                }
                _ => Err("expected (k:8, x:8)".into()),
            }
        }
        fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
            // `k * x` is bijective in `x` iff `k` is odd; when `k == 0`, output is always `0`.
            out[0] = BitVec::apply_bin(BinOp::Mul, &args[0], &args[1]).unwrap();
        }
        fn invertible(&self, output: u8, arg: u8, args: &[KnownBits]) -> Invertible {
            if output == 0 && arg == 1 && args[0].known_one().bit(0) == Some(true) {
                Invertible::Bijective
            } else {
                Invertible::No
            }
        }
        fn invert(&self, output: u8, arg: u8, args: &[BitVec], value: &BitVec) -> Option<BitVec> {
            if output != 0 || arg != 1 {
                return None;
            }
            let k = args[0].to_u64()? as u8;
            if k & 1 == 0 {
                return None;
            }
            let v = value.to_u64()? as u8;
            // Newton's method mod 256 for odd `k`.
            let mut inv = 1u8;
            for _ in 0..4 {
                inv = inv.wrapping_mul(2u8.wrapping_sub(k.wrapping_mul(inv)));
            }
            Some(BitVec::wrapping_from_u64(
                Width::W8,
                u64::from(inv.wrapping_mul(v)),
            ))
        }
    }

    let reg = Arc::new(
        Registry::builder()
            .register(ConditionalInj)
            .unwrap()
            .build(),
    );
    let mut cx = Context::with_registry(ContextConfig::default(), reg);
    let o = ParseOptions::width(Width::W8);
    let k = cx.symbol("k", Width::W8).unwrap();
    let x = cx.symbol("x", Width::W8).unwrap();
    let y = cx.symbol("y", Width::W8).unwrap();

    // Temporarily declare `k` odd during the first Incremental solve.
    cx.declare_known(
        k,
        KnownBits::new(BitVec::zero(Width::W8), BitVec::one(Width::W8)).unwrap(),
    )
    .unwrap();
    let same_out = cx
        .parse("@test.cond_inj(k, x) == @test.cond_inj(k, y)", &o)
        .unwrap();
    let diff_in = cx.ne(x, y).unwrap();
    let zero8 = cx.zero(Width::W8).unwrap();
    let k_zero = cx.eq(k, zero8).unwrap();

    let mut inc = Incremental::new(1 << 16);
    // First call blasts both `@test.cond_inj` calls while `k` is temporarily declared odd.
    let _ = inc
        .solve(&mut cx, &[same_out], Limits::conflicts(10_000))
        .unwrap();

    // Now clear `declare_known` on `k` (allowing `k == 0`) and ask for `k == 0 && f(k,x)==f(k,y) && x!=y`.
    cx.declare_known(k, KnownBits::unknown(Width::W8)).unwrap();
    let ans = inc
        .solve(
            &mut cx,
            &[k_zero, same_out, diff_in],
            Limits::conflicts(10_000),
        )
        .unwrap();
    assert!(
        matches!(ans, IncrementalAnswer::Sat(_)),
        "clearing declare_known must allow k == 0 && x != y && cond_inj(0, x) == cond_inj(0, y), got {ans:?}"
    );
}

#[test]
fn n7_local_search_runs_without_probes() {
    let mut cx = Context::new();
    let o = ParseOptions::width(Width::W16);
    let p = cx.parse("(x ^ 0x1234) + 5 == 0x5678", &o).unwrap();
    let cfg = SolveConfig::default().with_probes(0).with_local_search(32);
    let mut solver = Solver::new(cfg);
    solver.assert(&cx, p).unwrap();
    assert_eq!(solver.check(&mut cx).unwrap(), Status::Sat);
    let x = cx.symbol("x", Width::W16).unwrap();
    let xv = solver.value(&mut cx, x).unwrap().unwrap();
    assert_eq!(
        cx.eval(&[p], &[(SymbolKey::from("x"), xv)][..]).unwrap()[0],
        BitVec::from_bool(true)
    );
}

#[test]
fn n8_n12_fp_fma_canonical_order_and_mode_exact_backward() {
    let mut cx = Context::new();
    let f = FpFormat::F32;
    let one = cx.constant_u64(Width::W32, 0x3f80_0000).unwrap();
    let two = cx.constant_u64(Width::W32, 0x4000_0000).unwrap();
    let y = cx.symbol("y", Width::W32).unwrap();
    let fma = cx
        .fp(FpOp::Fma(RoundingMode::Rne), f, &[one, two, y])
        .unwrap();
    let expected = cx.fp(FpOp::Add(RoundingMode::Rne), f, &[two, y]).unwrap();
    assert_eq!(
        fma, expected,
        "fp.fma(1.0, 2.0, y) must canonicalize to fp.add(2.0, y)"
    );

    // N12: `to_ubv.rtp(x) == 0` forces `x <= +0.0` (cannot be +0.25, since ceil(0.25) == 1).
    let x = cx.symbol("x", Width::W32).unwrap();
    let q = cx
        .fp(FpOp::ToUInt(RoundingMode::Rtp, Width::W8), f, &[x])
        .unwrap();
    let zero8 = cx.zero(Width::W8).unwrap();
    let q_zero = cx.eq(q, zero8).unwrap();
    let quarter = cx.constant_u64(Width::W32, 0x3e80_0000).unwrap();
    let gt_zero = cx.fp_cmp(f, FpCmpOp::Lt, quarter, x).unwrap();
    let mut assump = Assumptions::new();
    assump.assume_true(&mut cx, q_zero).unwrap();
    assump.assume_true(&mut cx, gt_zero).unwrap();
    assert!(
        assump.is_infeasible(),
        "to_ubv.rtp(x) == 0 && 0.25 <f x must be detected infeasible via mode-exact backward"
    );

    // N12: `copysign(not_nan, s)` preserves non-NaN FP sidecar.
    let finite = cx.symbol("fin", Width::W32).unwrap();
    let is_nan = cx.fp_test(f, FpTest::Nan, finite).unwrap();
    let mut a_fin = Assumptions::new();
    a_fin.assume_false(&mut cx, is_nan).unwrap();
    let cs = cx.fp_copysign(f, finite, y).unwrap();
    let cs_nan = cx.fp_test(f, FpTest::Nan, cs).unwrap();
    let f_nan = cx.facts_with(cs_nan, &a_fin).unwrap().unwrap();
    assert_eq!(f_nan.as_constant(), Some(BitVec::from_bool(false)));
}

#[test]
fn n11_smtlib_array_self_eq_and_shadowed_store_short_circuit() {
    let mut cx = Context::new();
    let script = "
        (declare-const a (Array (_ BitVec 8) (_ BitVec 8)))
        (declare-const i (_ BitVec 8))
        (declare-const v (_ BitVec 8))
        (assert (= a a))
        (assert (= (select (store a i v) i) v))
    ";
    let imp = smtlib::import(&mut cx, script).unwrap();
    assert!(
        imp.assertions
            .iter()
            .all(|&a| cx.as_const(a).unwrap() == Some(BitVec::from_bool(true))),
        "self-equality and exact-index store-select should fold without extra axioms"
    );
    assert!(
        imp.arrays[0].1.reads().is_empty(),
        "shadowed read on (select (store a i v) i) should not create backing memory reads"
    );
}

#[test]
fn n13_order_pass_uses_assumed_ordering_for_equality_only_predicates() {
    let mut cx = Context::new();
    let o = ParseOptions::width(Width::W32);
    let lt = cx.parse("a <u b", &o).unwrap();
    let pred = cx.parse("(a == b) | (c == 1)", &o).unwrap();
    let mut assump = Assumptions::new();
    assump.assume_true(&mut cx, lt).unwrap();
    let eng = Engine::standard();
    let out = eng
        .run(&mut cx, &[pred], Run::default().with_assumptions(&assump))
        .unwrap()
        .roots[0]
        .expr;
    let expected = cx.parse("c == 1", &o).unwrap();
    assert_eq!(out, expected);
}
