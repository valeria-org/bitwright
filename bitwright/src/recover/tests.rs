use crate::prove::{self, Outcome};
use crate::{Assumptions, BitVec, Context, ParseOptions, Width};

use super::{
    Config, CostPolicy, Families, Family, ProofMethod, Recovery, Trust, recover, recover_affine,
    recover_bitwise, recover_chain, recover_compare, recover_corrected, recover_encoding,
    recover_low_bits, recover_pair, recover_quotient, recover_range, recover_report,
    recover_report_with, recover_with, sample,
};

fn assert_proved_eq(cx: &mut Context, orig: crate::Expr, recovered: crate::Expr) {
    let cfg = prove::Config::default().with_divisions(true);
    let out = prove::equal(cx, orig, recovered, &cfg).unwrap();
    assert!(
        matches!(out, Outcome::Proved(_)),
        "expected proved equivalence between `{}` and `{}`, got {out:?}",
        cx.display(orig),
        cx.display(recovered)
    );
}

#[test]
fn recovers_constant_affine_xor_piecewise_low_and_carried_sum() {
    let mut cx = Context::new();
    let opt = ParseOptions::width(Width::W32);
    let cfg = Config::default();

    // 1. Constant (obfuscated MBA zero + 0x1337).
    let e_const = cx
        .parse("((x ^ y) + 2 * (x & y) - x - y) + 0x1337", &opt)
        .unwrap();
    let p = recover(&mut cx, e_const, &cfg).unwrap().expect("constant");
    assert_eq!(p.family, Family::Constant);
    assert_eq!(
        p.expr,
        cx.constant(&BitVec::from_u64(Width::W32, 0x1337).unwrap())
            .unwrap()
    );

    // 2. Affine split-limb product proved via AlgebraicBasis (zero SAT!).
    let e_limb_mul = cx
        .parse(
            "(((x & 0xffff) * 0x1235) + (((x >>u 16) * 0x1235) << 16)) + 7",
            &opt,
        )
        .unwrap();
    let r = recover_affine(&mut cx, e_limb_mul, None, &cfg).unwrap();
    let p = r.recovery.proved().expect("limb affine proved");
    assert_eq!(p.family, Family::Affine);
    assert_eq!(p.method, ProofMethod::AlgebraicBasis);
    assert_eq!(r.stats.prover_calls, 0);
    assert_proved_eq(&mut cx, e_limb_mul, p.expr);

    // 3. Masked XOR disguised via limb arithmetic.
    let e_xor = cx
        .parse(
            "((x & 0xff00) + (y & 0xff00) - 2 * ((x & 0xff00) & (y & 0xff00))) ^ 0x55aa",
            &opt,
        )
        .unwrap();
    let p = recover_affine(&mut cx, e_xor, None, &cfg)
        .unwrap()
        .recovery
        .proved()
        .cloned()
        .expect("masked xor");
    assert_eq!(p.family, Family::MaskedXor);
    assert_proved_eq(&mut cx, e_xor, p.expr);

    // 4. Piecewise affine (byte swap of low 16 bits + MBA add).
    let e_pieces = cx
        .parse(
            "(((x & 0xff) << 8) ^ ((x & 0xff00) >>u 8)) + 2 * (((x & 0xff) << 8) & ((x & 0xff00) >>u 8))",
            &opt,
        )
        .unwrap();
    let p = recover_affine(&mut cx, e_pieces, None, &cfg)
        .unwrap()
        .recovery
        .proved()
        .cloned()
        .expect("piecewise affine");
    assert_eq!(p.family, Family::PiecewiseAffine);
    assert_proved_eq(&mut cx, e_pieces, p.expr);

    // 5. Low-bits affine under a fixed high constant.
    let e_low = cx
        .parse(
            "((((x ^ y) + 2 * (x & y) + 5) & 0xfff) | 0xdead0000) ^ 0",
            &opt,
        )
        .unwrap();
    let p = recover_affine(&mut cx, e_low, None, &cfg)
        .unwrap()
        .recovery
        .proved()
        .cloned()
        .expect("low affine");
    assert_eq!(p.family, Family::LowAffine);
    assert_proved_eq(&mut cx, e_low, p.expr);

    // 6. Carried sum (obfuscated carry-out of `a + b`).
    let e_carry = cx
        .parse(
            "let s = a + b; zext<32>(((a & b) | ((a | b) & ~s)) <s 0)",
            &opt,
        )
        .unwrap();
    let p = recover_affine(&mut cx, e_carry, None, &cfg)
        .unwrap()
        .recovery
        .proved()
        .cloned()
        .expect("carried sum");
    assert_eq!(p.family, Family::CarriedSum);
    assert_proved_eq(&mut cx, e_carry, p.expr);
}

#[test]
fn recovers_bitwise_chain_encoding_pair_and_low_bits() {
    let mut cx = Context::new();
    let opt32 = ParseOptions::width(Width::W32);
    let cfg = Config::default();

    // 1. Shifted bitwise field insertion disguised via arithmetic/MBA.
    let e_bits = cx
        .parse(
            "let m = 0x200; let lo = w & ~m; let f = (x & 0xff) << 9; (lo + f) - (lo & f)",
            &opt32,
        )
        .unwrap();
    let p = recover_bitwise(&mut cx, e_bits, None, &cfg)
        .unwrap()
        .recovery
        .proved()
        .cloned()
        .expect("bitwise");
    assert_eq!(p.family, Family::Bitwise);
    assert_proved_eq(&mut cx, e_bits, p.expr);

    // 2. One-input T-function chain (obfuscated XOR + Mul + Add).
    let e_chain = cx
        .parse(
            "let t = (x | 0x5a5a5a5a) - (x & 0x5a5a5a5a); let u = t * 0x10001 + (t * 0x12340000); u + 0x77",
            &opt32,
        )
        .unwrap();
    let p = recover_chain(&mut cx, e_chain, None, &cfg)
        .unwrap()
        .recovery
        .proved()
        .cloned()
        .expect("chain");
    assert_eq!(p.family, Family::Chain);
    assert_proved_eq(&mut cx, e_chain, p.expr);

    // 3. One-input 4-constant encoding `((x ^ k1) * a + b) ^ k2` disguised in MBA.
    let e_enc = cx
        .parse(
            "let s = (x | 0x12345) - (x & 0x12345); let p = (s * 7) + 0x99; (p | 0xabcd) - (p & 0xabcd)",
            &opt32,
        )
        .unwrap();
    let p = recover_encoding(&mut cx, e_enc, None, &cfg)
        .unwrap()
        .recovery
        .proved()
        .cloned()
        .expect("encoding");
    assert_eq!(p.family, Family::Encoding);
    assert_proved_eq(&mut cx, e_enc, p.expr);

    // 4. Keyed hash round `((x * a) ^ y) * b ^ c` disguised in MBA.
    let e_pair = cx
        .parse(
            "let xa = x * 5; let j = (xa | y) - (xa & y); let m = j * 3; (m | 0x4242) - (m & 0x4242)",
            &opt32,
        )
        .unwrap();
    let p = recover_pair(&mut cx, e_pair, None, &cfg)
        .unwrap()
        .recovery
        .proved()
        .cloned()
        .expect("pair");
    assert_eq!(p.family, Family::Pair);
    assert_proved_eq(&mut cx, e_pair, p.expr);

    // 5. Narrow 4-bit two-input selector `A(k) & (B(k) | v)`.
    let e_low = cx
        .parse(
            "let a = ((k * 3) ^ 5) & 0xf; let b = ((k + 1) ^ 2) & 0xf; ((a & b) | (a & (v & 0xf))) + ((a & b) & (a & (v & 0xf))) - ((a & b) & (a & (v & 0xf)))",
            &opt32,
        )
        .unwrap();
    let p = recover_low_bits(&mut cx, e_low, None, &cfg)
        .unwrap()
        .recovery
        .proved()
        .cloned()
        .expect("low bits");
    assert_eq!(p.family, Family::LowBits);
    assert_proved_eq(&mut cx, e_low, p.expr);
}

#[test]
fn recovers_compare_range_corrected_cegis_and_exact_quotient() {
    let mut cx = Context::new();
    let opt32 = ParseOptions::width(Width::W32);
    let cfg = Config::default();

    // 1. Comparison disguised in limb borrow arithmetic: `a <u b`.
    let e_cmp = cx
        .parse(
            "let hi_lt = (a >>u 16) <u (b >>u 16); let hi_eq = (a >>u 16) == (b >>u 16); let lo_lt = (a & 0xffff) <u (b & 0xffff); hi_lt | (hi_eq & lo_lt)",
            &opt32,
        )
        .unwrap();
    let p = recover_compare(&mut cx, e_cmp, None, &cfg)
        .unwrap()
        .recovery
        .proved()
        .cloned()
        .expect("compare");
    assert_eq!(p.family, Family::Compare);
    assert_proved_eq(&mut cx, e_cmp, p.expr);

    // 2. Range check over 32-bit `x` with bounds derived from `d`:
    // `(d & 0xffff) + 0x100 <=u x && x <u (d & 0xffff) + 0x200 && x != (d & 0xffff) + 0x150`.
    let e_range = cx
        .parse(
            "let base = d & 0xffff; let lo = base + 0x100; let hi = base + 0x200; let hole = base + 0x150; let a = ~(x <u lo); let b = x <u hi; let c = ~(x == hole); (a & b & c) | (a & b & c & (x != 0))",
            &opt32,
        )
        .unwrap();
    let p = recover_range(&mut cx, e_range, None, &cfg)
        .unwrap()
        .recovery
        .proved()
        .cloned()
        .expect("range");
    assert_eq!(p.family, Family::Range);
    assert_proved_eq(&mut cx, e_range, p.expr);

    // 3. CEGIS hidden-window corrected sum:
    // `(x ^ 0x5a5a) + y - (if (y & 0x3fff000) == 0x3deb000 { 1 << 26 } else { 0 })`
    // Random probes never hit the 14-bit window; prover refutes plain affine, CEGIS extracts the
    // exact window mask/value from the counterexample, and re-proves it exact!
    let e_cegis = cx
        .parse(
            "let base = ((x | 0x5a5a) - (x & 0x5a5a)) + ((y ^ 0) + 0); let w = (y & 0x3fff000) == 0x3deb000; base - select(w, 0x4000000, 0) + 0",
            &opt32,
        )
        .unwrap();
    let cegis_cfg = cfg.clone().with_cost(CostPolicy::Any);
    let r = recover_corrected(&mut cx, e_cegis, None, &cegis_cfg).unwrap();
    let p = r.recovery.proved().expect("cegis corrected sum proved");
    assert_eq!(p.family, Family::Corrected);
    assert!(
        r.stats.prover_calls >= 2,
        "expected CEGIS refinement to call prover at least twice, got {}",
        r.stats.prover_calls
    );
    assert_proved_eq(&mut cx, e_cegis, p.expr);

    // 4. Exact quotient recovery certified with `divisions = true`:
    // 32-bit `0x30 + (x /u 10)` compiled as `0x30 + (umulhi(x, 0xcccccccd) >>u 3)`!
    let e_quot = cx
        .parse(
            "let hi = umulhi(x, 0xcccccccd) >>u 3; ((hi ^ 0x30) + 2 * (hi & 0x30))",
            &opt32,
        )
        .unwrap();
    let p = recover_quotient(&mut cx, e_quot, None, &cfg)
        .unwrap()
        .recovery
        .proved()
        .cloned()
        .expect("exact quotient proved via divisions=true");
    assert_eq!(p.family, Family::Quotient);
    assert_eq!(p.method, ProofMethod::Prover);
    assert_proved_eq(&mut cx, e_quot, p.expr);
}

#[test]
fn trust_policy_enforces_fail_closed_invariants() {
    let mut cx = Context::new();
    let opt64 = ParseOptions::width(Width::W64);

    // A 64-bit keyed hash round whose SAT proof exceeds a tiny conflict budget (1 conflict).
    let hard_pair = cx
        .parse(
            "let xa = x * 0x9e3779b97f4a7c15; let j = (xa | y) - (xa & y); let p = j * 0xbf58476d1ce4e5b9; (p | 0x94d049bb133111eb) - (p & 0x94d049bb133111eb)",
            &opt64,
        )
        .unwrap();
    let tiny_prover = prove::Config::default()
        .with_simplify(false)
        .with_max_conflicts(1)
        .with_max_propagations(10)
        .with_sweeping(false)
        .with_escalation(false)
        .with_algebra_work(0);

    // Default `Trust { sampled: false }`: MUST return `Recovery::None` when prover returns Unknown.
    let cfg_strict = Config::default()
        .with_families(Families::none().with_pair(true))
        .with_prover(tiny_prover);
    let r_strict = recover_report(&mut cx, hard_pair, &cfg_strict).unwrap();
    assert!(
        matches!(r_strict.recovery, Recovery::None),
        "default Trust must not emit Sampled, got {:?}",
        r_strict.recovery
    );
    assert!(recover(&mut cx, hard_pair, &cfg_strict).unwrap().is_none());

    // Opt-in `Trust { sampled: true }` on <=64-bit inputs: returns `Recovery::Sampled` on Unknown.
    let cfg_sampled = cfg_strict
        .clone()
        .with_trust(Trust::default().with_sampled(true));
    let r_sampled = recover_report(&mut cx, hard_pair, &cfg_sampled).unwrap();
    assert!(
        matches!(r_sampled.recovery, Recovery::Sampled(ref s) if s.family == Family::Pair),
        "expected Sampled(Pair) with opt-in trust, got {:?}",
        r_sampled.recovery
    );
    // `recover()` still enforces strict proof even if `cfg.trust.sampled == true`!
    assert!(recover(&mut cx, hard_pair, &cfg_sampled).unwrap().is_none());

    // Fail-closed invariant 1: ANY input symbol with width > 64 FORBIDS `Recovery::Sampled`!
    let wide_bug = cx
        .parse(
            "let x64 = trunc<64>(w128:128); let hi_bit = zext<64>(trunc<1>(w128 >>u 65)); let xa = x64 * 0x9e3779b97f4a7c15; let j = (xa | y) - (xa & y); let p = j * 0xbf58476d1ce4e5b9; ((p | 0x94d049bb133111eb) - (p & 0x94d049bb133111eb)) ^ hi_bit",
            &opt64,
        )
        .unwrap();
    let r_wide = recover_report(&mut cx, wide_bug, &cfg_sampled).unwrap();
    assert!(
        matches!(r_wide.recovery, Recovery::None),
        "input width > 64 MUST forbid Recovery::Sampled, got {:?}",
        r_wide.recovery
    );

    // Fail-closed invariant 2: a counterexample (`Outcome::Refuted`) MUST reject even under
    // `Trust { sampled: true }`!
    let almost_pair = cx
        .parse(
            "let xa = x * 5; let j = (xa | y) - (xa & y); let m = j * 3; let r = (m | 0x4242) - (m & 0x4242); r ^ zext<64>(x == 0x123456789abcdef0)",
            &opt64,
        )
        .unwrap();
    let cfg_refute = Config::default()
        .with_families(Families::none().with_pair(true))
        .with_trust(Trust::default().with_sampled(true));
    let r_ref = recover_report(&mut cx, almost_pair, &cfg_refute).unwrap();
    assert!(
        matches!(r_ref.recovery, Recovery::None),
        "Refuted candidate MUST never become Sampled, got {:?}",
        r_ref.recovery
    );
}

#[test]
fn assumptions_scoped_recovery_and_raw_sample_helpers() {
    let mut cx = Context::new();
    let opt = ParseOptions::width(Width::W32);
    let cfg = Config::default();

    // Under `k == 0`, `select(k == 0, (x ^ y) + 2*(x & y), x * y + 1)` recovers to `x + y`.
    let e = cx
        .parse("select(k == 0, (x ^ y) + 2 * (x & y), x * y + 1)", &opt)
        .unwrap();
    assert!(
        recover_affine(&mut cx, e, None, &cfg)
            .unwrap()
            .recovery
            .proved()
            .is_none(),
        "must not recover x + y without assumption k == 0"
    );

    let k = cx.symbol("k", Width::W32).unwrap();
    let zero = cx.constant(&BitVec::zero(Width::W32)).unwrap();
    let k_is_zero = cx.eq(k, zero).unwrap();
    let mut assumptions = Assumptions::new();
    assumptions.assume_true(&mut cx, k_is_zero).unwrap();

    let p = recover_with(&mut cx, e, &assumptions, &cfg)
        .unwrap()
        .expect("recovers under k == 0");
    assert_eq!(p.family, Family::Affine);
    let expected = cx.parse("x + y", &opt).unwrap();
    let eq = cx.eq(p.expr, expected).unwrap();
    assert!(matches!(
        prove::valid_under(&mut cx, eq, Some(&assumptions), &prove::Config::default()).unwrap(),
        Outcome::Proved(_)
    ));

    // Also test `recover_report_with` and `recover::sample` raw helpers.
    let rep = recover_report_with(&mut cx, e, &assumptions, &cfg).unwrap();
    assert!(rep.recovery.is_proved());

    // Raw sample-only helpers (`recover::sample`).
    let enc_samples: Vec<(u64, u64)> = (0..32u64)
        .map(|i| {
            let x = i.wrapping_mul(0x9e37_79b9) & 0xffff_ffff;
            let y =
                (((x ^ 0x1234_5678).wrapping_mul(0x5555_5557)).wrapping_add(0x99)) ^ 0xabcd_ef01;
            (x, y & 0xffff_ffff)
        })
        .collect();
    let enc = sample::lift_encoding(&enc_samples, 32, 64).expect("raw lift_encoding");
    for &(x, y) in &enc_samples {
        assert_eq!(enc.at(x) & 0xffff_ffff, y);
    }

    let q = sample::fit_quotient(32, 32, 32, |x| Some(0x30u64.wrapping_add(x / 10)))
        .expect("raw fit_quotient");
    assert_eq!(q.d, 10);
    assert_eq!(q.k, 0x30);
    assert_eq!(q.a, 1);
    assert_eq!(q.b, 0);

    // Additional Chain variants (shifted, xorshift, sentinel alignment) & CostPolicy gating.
    let e_shift = cx
        .parse(
            "let t = ((x ^ 7) + 2 * (x & 7)) >>u 4; ((t ^ 3) + 2 * (t & 3))",
            &opt,
        )
        .unwrap();
    let p_shift = recover_chain(&mut cx, e_shift, None, &cfg)
        .unwrap()
        .recovery
        .proved()
        .cloned()
        .expect("shifted chain");
    assert_eq!(p_shift.family, Family::Chain);
    assert_proved_eq(&mut cx, e_shift, p_shift.expr);

    let e_xshr = cx
        .parse(
            "let s = x >>u 13; let xr = (x | s) - (x & s); ((xr * 5) ^ 11) + 2 * ((xr * 5) & 11)",
            &opt,
        )
        .unwrap();
    let p_xshr = recover_chain(&mut cx, e_xshr, None, &cfg)
        .unwrap()
        .recovery
        .proved()
        .cloned()
        .expect("xorshift chain");
    assert_eq!(p_xshr.family, Family::Chain);
    assert_proved_eq(&mut cx, e_xshr, p_xshr.expr);

    let e_align = cx
        .parse(
            "let lo = x & 0xff; let z = (lo | 0) == 0; let al = ((lo ^ 15) + 2 * (lo & 15)) & 0xfffffff0; select(z, 0x100, al)",
            &opt,
        )
        .unwrap();
    let p_align = recover_chain(&mut cx, e_align, None, &cfg)
        .unwrap()
        .recovery
        .proved()
        .cloned()
        .expect("sentinel alignment chain");
    assert_eq!(p_align.family, Family::Chain);
    assert_proved_eq(&mut cx, e_align, p_align.expr);

    // CostPolicy::StrictlySmaller must reject already-minimal expressions.
    let minimal = cx.parse("x + 1", &opt).unwrap();
    assert!(
        recover(
            &mut cx,
            minimal,
            &Config::default().with_cost(CostPolicy::StrictlySmaller)
        )
        .unwrap()
        .is_none()
    );
}
