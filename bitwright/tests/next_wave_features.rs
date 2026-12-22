//! End-to-end integration tests for the next-wave tracks:
//! - Track 1: Difference-bound / zone domain in `Assumptions` + `Memory::load_under`
//! - Track 2: SIMD / packed-lane proving & SWAR passes
//! - Track 3: Word-level propagation local search
//! - Track 4: Lazy `QF_ABV` array theory lemmas
//! - Track 5: Hardware / RTL (`rtl`: AIGER, BTOR2, BMC, k-induction, EqSat)
//! - Track 6: ML FP8 E4M3FN, ULP distance, and quantization helpers

#![cfg(all(feature = "prove", feature = "smtlib"))]

use bitwright::engine::Engine;
use bitwright::memory::{Endian, Memory};
use bitwright::prove::{self, Config as ProveConfig, Outcome};
use bitwright::{Assumptions, BitVec, Context, ParseOptions, Query, Truth, Width};

#[test]
fn track1_dbm_zone_transitive_bounds_alias_memory_and_wrap_soundness() {
    // 1. Transitive unsigned loop bounds:
    //    `i + 4 <=u j && i <=u i + 4 && j + 4 <=u n && j <=u j + 4` => `i + 8 <=u n` & `i <u n`.
    let mut cx = Context::new();
    let o64 = ParseOptions::width(Width::W64);
    let mut a = Assumptions::new();
    for s in ["i + 4 <=u j", "i <=u i + 4", "j + 4 <=u n", "j <=u j + 4"] {
        let p = cx.parse(s, &o64).unwrap();
        a.assume_true(&mut cx, p).unwrap();
    }
    let i_plus_8 = cx.parse("i + 8", &o64).unwrap();
    let n = cx.parse("n", &o64).unwrap();
    let i = cx.parse("i", &o64).unwrap();
    assert_eq!(
        cx.prove_under(Query::Cmp(bitwright::CmpOpExt::Ule, i_plus_8, n), &a)
            .unwrap()
            .truth,
        Truth::True,
        "DBM zone must prove i + 8 <=u n transitively"
    );
    assert_eq!(
        cx.prove_under(Query::Cmp(bitwright::CmpOpExt::Ult, i, n), &a)
            .unwrap()
            .truth,
        Truth::True
    );

    // 2. Wrap-safe GEP pointer alias disambiguation WITHOUT proving `p + k` doesn't wrap,
    //    plus `Memory::load_under` eliminating spurious aliasing selects.
    let mut cx2 = Context::new();
    let mut a2 = Assumptions::new();
    for s in ["p + 16 <=u q", "p <=u p + 16"] {
        let p = cx2.parse(s, &o64).unwrap();
        a2.assume_true(&mut cx2, p).unwrap();
    }
    let p = cx2.parse("p", &o64).unwrap();
    let q = cx2.parse("q", &o64).unwrap();
    for off in [0u64, 4, 8, 12] {
        let pk = cx2.parse(&format!("p + {off}"), &o64).unwrap();
        assert_eq!(
            cx2.prove_under(Query::Eq(pk, q), &a2).unwrap().truth,
            Truth::False,
            "p + {off} != q must be proved wrap-safely"
        );
    }
    // Without `q <=u q + 3`, `p = 0, q = u64::MAX` wraps `q + 1 == p`: zone domain MUST NOT over-prove!
    let q_plus_1 = cx2.parse("q + 1", &o64).unwrap();
    assert_ne!(
        cx2.prove_under(Query::Eq(p, q_plus_1), &a2).unwrap().truth,
        Truth::False,
        "without q <=u q + 3, p = 0 and q = u64::MAX gives q + 1 == p"
    );
    // Adding non-wrapping 4-byte store range `q <=u q + 3` disambiguates all 4 bytes of `[p..p+4)` vs `[q..q+4)`.
    let q_nw = cx2.parse("q <=u q + 3", &o64).unwrap();
    a2.assume_true(&mut cx2, q_nw).unwrap();
    let mut mem = Memory::new("m", Width::W64, Width::W8, Endian::Little);
    let v0 = mem.initial();
    let val_p = cx2.symbol("vp", Width::W32).unwrap();
    let val_q = cx2.symbol("vq", Width::W32).unwrap();
    let v1 = mem.store(&mut cx2, v0, p, val_p).unwrap();
    let v2 = mem.store(&mut cx2, v1, q, val_q).unwrap();
    let loaded = mem.load_under(&mut cx2, v2, p, 4, &a2).unwrap();
    assert_eq!(
        loaded, val_p,
        "Memory::load_under must bypass non-aliasing store at q via zone domain"
    );

    // 3. LLVM range-check composition: `(x - y) <=u 4 && (y - z) <=u 4` => `U(x) - U(z) <= 8`,
    //    and with `z <=u x` proves `x <=u z + 8` when `z <=u z + 8`.
    let mut cx3 = Context::new();
    let o32 = ParseOptions::width(Width::W32);
    let mut a3 = Assumptions::new();
    for s in ["(x - y) <=u 4", "(y - z) <=u 4", "z <=u z + 8"] {
        let e = cx3.parse(s, &o32).unwrap();
        a3.assume_true(&mut cx3, e).unwrap();
    }
    let x = cx3.parse("x", &o32).unwrap();
    let z8 = cx3.parse("z + 8", &o32).unwrap();
    assert_eq!(
        cx3.prove_under(Query::Cmp(bitwright::CmpOpExt::Ule, x, z8), &a3)
            .unwrap()
            .truth,
        Truth::True
    );

    // 4. Negative-cycle infeasibility & tight opposing offset deduction.
    let mut cx4 = Context::new();
    let mut a4 = Assumptions::new();
    for s in ["a + 4 <=u b", "a <=u a + 4", "b <=u a + 4"] {
        let e = cx4.parse(s, &o32).unwrap();
        a4.assume_true(&mut cx4, e).unwrap();
    }
    let b = cx4.parse("b", &o32).unwrap();
    let a_plus_4 = cx4.parse("a + 4", &o32).unwrap();
    assert_eq!(
        cx4.prove_under(Query::Eq(b, a_plus_4), &a4).unwrap().truth,
        Truth::True
    );
    let mut a4_bad = a4.clone();
    let bad = cx4.parse("b + 1 <=u a", &o32).unwrap();
    let bad_nw = cx4.parse("b <=u b + 1", &o32).unwrap();
    a4_bad.assume_true(&mut cx4, bad).unwrap();
    a4_bad.assume_true(&mut cx4, bad_nw).unwrap();
    assert!(a4_bad.is_infeasible());

    // 5. Wrap-around soundness torture tests: MUST NOT over-prove without no-wrap!
    let mut cx5 = Context::new();
    let o8 = ParseOptions::width(Width::W8);
    let mut aw = Assumptions::new();
    let p_wrap = cx5.parse("x + 1 <=u y", &o8).unwrap();
    aw.assume_true(&mut cx5, p_wrap).unwrap();
    let x8 = cx5.parse("x", &o8).unwrap();
    let y8 = cx5.parse("y", &o8).unwrap();
    // Counterexample: x = 255, y = 0 => (255 + 1) = 0 <=u 0, yet x >= y and x != y is false at x=255, y=255!
    assert_ne!(
        cx5.prove_under(Query::Cmp(bitwright::CmpOpExt::Ult, x8, y8), &aw)
            .unwrap()
            .truth,
        Truth::True,
        "x + 1 <=u y without no-wrap MUST NOT prove x <u y"
    );
    assert_ne!(
        cx5.prove_under(Query::Eq(x8, y8), &aw).unwrap().truth,
        Truth::False,
        "x + 1 <=u y without no-wrap MUST NOT prove x != y (x = 255, y = 255 satisfies 0 <=u 255)"
    );

    // Signed wrap-around: `x + 1 <=s y` without `nsw` (`x = 127, y = -128` -> `-128 <=s -128`) MUST NOT prove `x <s y`.
    let mut aws = Assumptions::new();
    let ps_wrap = cx5.parse("x + 1 <=s y", &o8).unwrap();
    aws.assume_true(&mut cx5, ps_wrap).unwrap();
    assert_ne!(
        cx5.prove_under(Query::Cmp(bitwright::CmpOpExt::Slt, x8, y8), &aws)
            .unwrap()
            .truth,
        Truth::True,
        "x + 1 <=s y without nsw MUST NOT prove x <s y"
    );
}

fn repeat_byte(w: Width, byte: u8) -> BitVec {
    let mut limbs = [0u64; 8];
    let nbytes = usize::from(w.bits() / 8);
    for b in 0..nbytes {
        limbs[b / 8] |= u64::from(byte) << ((b % 8) * 8);
    }
    BitVec::wrapping_from_limbs(w, &limbs)
}

#[test]
fn track2_simd_512bit_single_lane_proving_and_swar_passes() {
    // 1. 512-bit AVX-512 64x8 SWAR add vs explicit `concat` of 64 lane adds (collapses to 1x8-bit proof!).
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W512).unwrap();
    let y = cx.symbol("y", Width::W512).unwrap();
    let mask_lo = cx.constant(&repeat_byte(Width::W512, 0x7f)).unwrap();
    let mask_hi = cx.constant(&repeat_byte(Width::W512, 0x80)).unwrap();
    let xl = cx.and(x, mask_lo).unwrap();
    let yl = cx.and(y, mask_lo).unwrap();
    let sum_l = cx.add(xl, yl).unwrap();
    let xy = cx.xor(x, y).unwrap();
    let hi = cx.and(xy, mask_hi).unwrap();
    let swar_add = cx.xor(sum_l, hi).unwrap();

    let mut concat_add = {
        let a0 = cx.extract(x, 0, Width::W8).unwrap();
        let b0 = cx.extract(y, 0, Width::W8).unwrap();
        cx.add(a0, b0).unwrap()
    };
    for lane in 1..64u16 {
        let ai = cx.extract(x, lane * 8, Width::W8).unwrap();
        let bi = cx.extract(y, lane * 8, Width::W8).unwrap();
        let si = cx.add(ai, bi).unwrap();
        concat_add = cx.concat(si, concat_add).unwrap();
    }
    // Disable simplifier so the single-lane prover itself proves the 512-bit equality!
    let cfg = ProveConfig::default().with_simplify(false);
    let out = prove::equal(&mut cx, swar_add, concat_add, &cfg).unwrap();
    assert!(
        matches!(out, Outcome::Proved(_)),
        "512-bit 64x8 SWAR add must prove via single-lane generalization, got {out:?}"
    );

    // 2. 512-bit AVX-512 64x8 SWAR floor-average (`(x & y) + (((x ^ y) & 0xfe..fe) >>u 1)`)
    //    exercises demanded-mask shift isolation across lane boundaries.
    let mask_fe = cx.constant(&repeat_byte(Width::W512, 0xfe)).unwrap();
    let one512 = cx.constant_u64(Width::W512, 1).unwrap();
    let x_and_y = cx.and(x, y).unwrap();
    let xy_fe = cx.and(xy, mask_fe).unwrap();
    let half_xy = cx.lshr(xy_fe, one512).unwrap();
    let swar_avg = cx.add(x_and_y, half_xy).unwrap();
    let one8 = cx.constant_u64(Width::W8, 1).unwrap();
    let mut concat_avg = {
        let a0 = cx.extract(x, 0, Width::W8).unwrap();
        let b0 = cx.extract(y, 0, Width::W8).unwrap();
        let ab = cx.and(a0, b0).unwrap();
        let ax = cx.xor(a0, b0).unwrap();
        let ah = cx.lshr(ax, one8).unwrap();
        cx.add(ab, ah).unwrap()
    };
    for lane in 1..64u16 {
        let ai = cx.extract(x, lane * 8, Width::W8).unwrap();
        let bi = cx.extract(y, lane * 8, Width::W8).unwrap();
        let ab = cx.and(ai, bi).unwrap();
        let ax = cx.xor(ai, bi).unwrap();
        let ah = cx.lshr(ax, one8).unwrap();
        let av = cx.add(ab, ah).unwrap();
        concat_avg = cx.concat(av, concat_avg).unwrap();
    }
    let out_avg = prove::equal(&mut cx, swar_avg, concat_avg, &cfg).unwrap();
    assert!(
        matches!(out_avg, Outcome::Proved(_)),
        "512-bit 64x8 SWAR pavgb must prove via demanded-mask single-lane generalization, got {out_avg:?}"
    );

    // 3. Buggy 256-bit SWAR with 1-bit typo in lane 19 must refute with a verified 256-bit counterexample.
    let mut cx2 = Context::new();
    let a256 = cx2.symbol("a", Width::W256).unwrap();
    let b256 = cx2.symbol("b", Width::W256).unwrap();
    let m7f = cx2.constant(&repeat_byte(Width::W256, 0x7f)).unwrap();
    let mut m80_bad_bv = repeat_byte(Width::W256, 0x80);
    // Flip bit 0 of lane 19 (bit 152) in the high mask to inject a subtle single-lane bug.
    let mut bad_limbs = [0u64; 8];
    for (i, &l) in m80_bad_bv.limbs().iter().enumerate() {
        bad_limbs[i] = l;
    }
    bad_limbs[152 / 64] ^= 1u64 << (152 % 64);
    m80_bad_bv = BitVec::wrapping_from_limbs(Width::W256, &bad_limbs);
    let m80_bad = cx2.constant(&m80_bad_bv).unwrap();
    let al = cx2.and(a256, m7f).unwrap();
    let bl = cx2.and(b256, m7f).unwrap();
    let sl = cx2.add(al, bl).unwrap();
    let ab = cx2.xor(a256, b256).unwrap();
    let hi_bad = cx2.and(ab, m80_bad).unwrap();
    let swar_bad = cx2.xor(sl, hi_bad).unwrap();
    let mut concat256 = {
        let p = cx2.extract(a256, 0, Width::W8).unwrap();
        let q = cx2.extract(b256, 0, Width::W8).unwrap();
        cx2.add(p, q).unwrap()
    };
    for lane in 1..32u16 {
        let p = cx2.extract(a256, lane * 8, Width::W8).unwrap();
        let q = cx2.extract(b256, lane * 8, Width::W8).unwrap();
        let s = cx2.add(p, q).unwrap();
        concat256 = cx2.concat(s, concat256).unwrap();
    }
    let eq_bad = cx2.eq(swar_bad, concat256).unwrap();
    let out_bad = prove::equal(&mut cx2, swar_bad, concat256, &cfg).unwrap();
    let Outcome::Refuted(ce) = out_bad else {
        panic!("expected Refuted for lane-19 typo, got {out_bad:?}");
    };
    assert_eq!(
        cx2.eval(&[eq_bad], &ce[..]).unwrap()[0],
        BitVec::from_bool(false)
    );

    // 4. Unmasked add vs lane add MUST refute (cross-lane carry leakage soundness check).
    let mut cx3 = Context::new();
    let u = cx3.symbol("u", Width::W32).unwrap();
    let v = cx3.symbol("v", Width::W32).unwrap();
    let plain_add = cx3.add(u, v).unwrap();
    let mut lane_add = {
        let p = cx3.extract(u, 0, Width::W8).unwrap();
        let q = cx3.extract(v, 0, Width::W8).unwrap();
        cx3.add(p, q).unwrap()
    };
    for lane in 1..4u16 {
        let p = cx3.extract(u, lane * 8, Width::W8).unwrap();
        let q = cx3.extract(v, lane * 8, Width::W8).unwrap();
        let s = cx3.add(p, q).unwrap();
        lane_add = cx3.concat(s, lane_add).unwrap();
    }
    assert!(matches!(
        prove::equal(&mut cx3, plain_add, lane_add, &cfg).unwrap(),
        Outcome::Refuted(_)
    ));

    // 5. 2-variable uniform SWAR folding (`concat(x_i + y_i)` and `sub`) in `Engine::standard()`.
    let eng = Engine::standard();
    let folded_add = eng.simplify(&mut cx, concat_add).unwrap().expr;
    assert!(
        matches!(cx.dag_size(&[folded_add], 100).unwrap(), bitwright::Bounded::Exact(n) if n <= 20),
        "uniform 64x8 concat add must fold to compact SWAR form: {}",
        cx.display(folded_add)
    );
    assert!(matches!(
        prove::equal(&mut cx, folded_add, concat_add, &cfg).unwrap(),
        Outcome::Proved(_)
    ));

    // Uniform 4x8 sub SWAR folding verified exact.
    let mut cx4 = Context::new();
    let sx = cx4.symbol("sx", Width::W32).unwrap();
    let sy = cx4.symbol("sy", Width::W32).unwrap();
    let mut concat_sub = {
        let p = cx4.extract(sx, 0, Width::W8).unwrap();
        let q = cx4.extract(sy, 0, Width::W8).unwrap();
        cx4.sub(p, q).unwrap()
    };
    for lane in 1..4u16 {
        let p = cx4.extract(sx, lane * 8, Width::W8).unwrap();
        let q = cx4.extract(sy, lane * 8, Width::W8).unwrap();
        let d = cx4.sub(p, q).unwrap();
        concat_sub = cx4.concat(d, concat_sub).unwrap();
    }
    let folded_sub = eng.simplify(&mut cx4, concat_sub).unwrap().expr;
    assert!(matches!(
        prove::equal(&mut cx4, folded_sub, concat_sub, &cfg).unwrap(),
        Outcome::Proved(_)
    ));

    // 6. Regression: mixed-width lane projections (64-bit Cmp in lane 0 + 8-bit slice in lane 1)
    //    must not collide on canonical symbol names, and asymmetric bswap masks must stay sound.
    let mut cx5 = Context::new();
    let o64 = ParseOptions::width(Width::W64);
    let mix_a = cx5
        .parse("(v0 & 0xffffff00) | zext<64>((v0 & ~1) == 2)", &o64)
        .unwrap();
    let mix_b = cx5
        .parse("(v0 & 0xffffff00) + zext<64>(v0 >>u 1 == 1)", &o64)
        .unwrap();
    assert!(matches!(
        prove::equal(&mut cx5, mix_a, mix_b, &cfg).unwrap(),
        Outcome::Proved(_)
    ));
    let o32 = ParseOptions::width(Width::W32);
    let bs_l = cx5.parse("bswap(b) & 0x00ff00ff", &o32).unwrap();
    let bs_r = cx5.parse("bswap(b) & 0xff00ff00", &o32).unwrap();
    assert!(matches!(
        prove::equal(&mut cx5, bs_l, bs_r, &cfg).unwrap(),
        Outcome::Refuted(_)
    ));
}

#[test]
fn track3_prop_local_search_wide_nonlinear_div_shift_and_fp() {
    use bitwright::fp::{FpFormat, FpOp, RoundingMode};
    use bitwright::solve::{Config as SolveConfig, Solver, Status};

    // 1. 256-bit nonlinear multiplication + division + shift SAT query — solved in milliseconds
    //    via word-level prop local search even with SAT conflict budget = 0!
    let mut cx = Context::new();
    let o256 = ParseOptions::width(Width::W256);
    let p_mul = cx
        .parse(
            "(x * y) == 0x123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef1",
            &o256,
        )
        .unwrap();
    let p_nz_x = cx.parse("x >u 1", &o256).unwrap();
    let p_nz_y = cx.parse("y >u 1", &o256).unwrap();
    // Use `local_search` directly with SAT disabled (`quick = None`, `prove.max_conflicts = 0`)
    // to prove prop local search itself finds the 256-bit solution!
    let ls_only = SolveConfig::default()
        .with_probes(0)
        .with_local_search(1024)
        .with_quick(None)
        .with_prove(ProveConfig::default().with_max_conflicts(0))
        .with_hensel(false)
        .with_halves(false);
    let mut s = Solver::new(ls_only.clone());
    s.assert(&cx, p_mul).unwrap();
    s.assert(&cx, p_nz_x).unwrap();
    s.assert(&cx, p_nz_y).unwrap();
    assert_eq!(s.check(&mut cx).unwrap(), Status::Sat);

    // 2. 256-bit unsigned division + remainder + variable shift constraint system!
    let mut cx2 = Context::new();
    let p_div = cx2.parse("udiv(a, b) == 42", &o256).unwrap();
    let p_rem = cx2.parse("urem(a, b) == 7", &o256).unwrap();
    let p_b = cx2.parse("b >u 100", &o256).unwrap();
    let mut s2 = Solver::new(ls_only.clone());
    for p in [p_div, p_rem, p_b] {
        s2.assert(&cx2, p).unwrap();
    }
    assert_eq!(s2.check(&mut cx2).unwrap(), Status::Sat);
    let a = cx2.symbol("a", Width::W256).unwrap();
    let b = cx2.symbol("b", Width::W256).unwrap();
    let av = s2.value(&mut cx2, a).unwrap().unwrap();
    let bv = s2.value(&mut cx2, b).unwrap().unwrap();
    assert_eq!(
        cx2.eval(
            &[p_div, p_rem, p_b],
            &[
                (bitwright::SymbolKey::from("a"), av),
                (bitwright::SymbolKey::from("b"), bv),
            ][..]
        )
        .unwrap(),
        [
            BitVec::from_bool(true),
            BitVec::from_bool(true),
            BitVec::from_bool(true),
        ]
    );

    // 3. 512-bit variable shift + odd multiplication SAT query.
    let mut cx3 = Context::new();
    let o512 = ParseOptions::width(Width::W512);
    let p_sh = cx3
        .parse(
            "((u << k) * 3) == 0x300000000000000000000000000000000000000000000000",
            &o512,
        )
        .unwrap();
    let p_k = cx3.parse("k >u 0", &o512).unwrap();
    let mut s3 = Solver::new(ls_only.clone());
    s3.assert(&cx3, p_sh).unwrap();
    s3.assert(&cx3, p_k).unwrap();
    assert_eq!(s3.check(&mut cx3).unwrap(), Status::Sat);

    // 4. IEEE-754 F64 arithmetic (`fp.add(fp.mul(x, 3.0), 1.0) == 10.0`) solved by prop local search!
    let mut cx4 = Context::new();
    let fx = cx4.symbol("fx", Width::W64).unwrap();
    let three = cx4.constant_u64(Width::W64, 3.0f64.to_bits()).unwrap();
    let one = cx4.constant_u64(Width::W64, 1.0f64.to_bits()).unwrap();
    let ten = cx4.constant_u64(Width::W64, 10.0f64.to_bits()).unwrap();
    let prod = cx4
        .fp(FpOp::Mul(RoundingMode::Rne), FpFormat::F64, &[fx, three])
        .unwrap();
    let sum = cx4
        .fp(FpOp::Add(RoundingMode::Rne), FpFormat::F64, &[prod, one])
        .unwrap();
    let eq_fp = cx4.eq(sum, ten).unwrap();
    let mut s4 = Solver::new(ls_only);
    s4.assert(&cx4, eq_fp).unwrap();
    assert_eq!(s4.check(&mut cx4).unwrap(), Status::Sat);
    let fxv = s4.value(&mut cx4, fx).unwrap().unwrap();
    assert_eq!(fxv.to_u64(), Some(3.0f64.to_bits()));
}

#[test]
fn track4_lazy_qf_abv_arrays_extensionality_memory_and_smtlib() {
    use bitwright::memory::{Endian, Memory};
    use bitwright::smtlib;
    use bitwright::solve::{Config as SolveConfig, Solver, Status};

    // 1. 120 symbolic stores on a 64-bit -> 32-bit array: lazy CEGAR proves ROW2 + ROW1
    //    without quadratic eager select chains!
    let mut cx = Context::new();
    let base = cx.array_symbol("A", Width::W64, Width::W32).unwrap();
    let target_idx = cx.symbol("idx_target", Width::W64).unwrap();
    let target_val = cx.constant_u64(Width::W32, 0xdead_beef).unwrap();
    let mut arr = cx.array_store(base, target_idx, target_val).unwrap();
    let mut solver = Solver::default();
    for k in 0..120u64 {
        let ik = cx.symbol(format!("i{k}"), Width::W64).unwrap();
        let vk = cx.symbol(format!("v{k}"), Width::W32).unwrap();
        let ne = cx.ne(ik, target_idx).unwrap();
        solver.assert(&cx, ne).unwrap();
        arr = cx.array_store(arr, ik, vk).unwrap();
    }
    let read_back = cx.array_select(arr, target_idx).unwrap();
    let ok_eq = cx.eq(read_back, target_val).unwrap();
    solver.push();
    let bad = cx.not(ok_eq).unwrap();
    solver.assert(&cx, bad).unwrap();
    assert_eq!(
        solver.check(&mut cx).unwrap(),
        Status::Unsat,
        "120 non-aliasing symbolic stores must preserve target value"
    );
    solver.pop(1).unwrap();
    solver.assert(&cx, ok_eq).unwrap();
    assert_eq!(solver.check(&mut cx).unwrap(), Status::Sat);
    assert_eq!(
        solver.value(&mut cx, read_back).unwrap().unwrap().to_u64(),
        Some(0xdead_beef)
    );

    // 2. Extensionality: `v == select(a, i) && store(a, i, v) != a` is UNSAT;
    //    `store(a, i, v) != a` alone is SAT with concrete differing witness!
    let mut cx2 = Context::new();
    let a = cx2.array_symbol("a", Width::W16, Width::W8).unwrap();
    let i = cx2.symbol("i", Width::W16).unwrap();
    let v = cx2.symbol("v", Width::W8).unwrap();
    let sel_ai = cx2.array_select(a, i).unwrap();
    let st = cx2.array_store(a, i, v).unwrap();
    let eq_st_a = cx2.array_eq(st, a).unwrap();
    let ne_st_a = cx2.not(eq_st_a).unwrap();
    let eq_v_sel = cx2.eq(v, sel_ai).unwrap();

    let mut s2 = Solver::default();
    s2.assert(&cx2, ne_st_a).unwrap();
    assert_eq!(s2.check(&mut cx2).unwrap(), Status::Sat);
    let a_val = s2.array_value(&mut cx2, a).unwrap().unwrap();
    let st_val = s2.array_value(&mut cx2, st).unwrap().unwrap();
    assert!(!a_val.extensional_eq(&st_val));

    s2.assert(&cx2, eq_v_sel).unwrap();
    assert_eq!(s2.check(&mut cx2).unwrap(), Status::Unsat);

    // 3. ArrConst pigeonhole consistency AND tiny 1-bit index domain exactness!
    let mut cx3 = Context::new();
    let v1 = cx3.symbol("v1", Width::W8).unwrap();
    let v2 = cx3.symbol("v2", Width::W8).unwrap();
    let j = cx3.symbol("j", Width::W16).unwrap();
    let w = cx3.symbol("w", Width::W8).unwrap();
    let c1 = cx3.array_const(Width::W16, v1).unwrap();
    let c2 = cx3.array_const(Width::W16, v2).unwrap();
    let c2s = cx3.array_store(c2, j, w).unwrap();
    let eq_c = cx3.array_eq(c1, c2s).unwrap();
    let ne_v = cx3.ne(v1, v2).unwrap();
    let mut s3 = Solver::default();
    s3.assert(&cx3, eq_c).unwrap();
    s3.assert(&cx3, ne_v).unwrap();
    assert_eq!(
        s3.check(&mut cx3).unwrap(),
        Status::Unsat,
        "const(v1) == store(const(v2), j, w) forces v1 == v2 by pigeonhole on 2^16 domain"
    );

    // Tiny 1-bit index domain: overwriting BOTH indices 0 and 1 turns const(0) into const(1)!
    let mut cx_tiny = Context::new();
    let z8 = cx_tiny.constant_u64(Width::W8, 0).unwrap();
    let o8 = cx_tiny.constant_u64(Width::W8, 1).unwrap();
    let i0 = cx_tiny.constant_u64(Width::W1, 0).unwrap();
    let i1 = cx_tiny.constant_u64(Width::W1, 1).unwrap();
    let t_c0 = cx_tiny.array_const(Width::W1, z8).unwrap();
    let t_c1 = cx_tiny.array_const(Width::W1, o8).unwrap();
    let t_s1 = cx_tiny.array_store(t_c0, i0, o8).unwrap();
    let t_s2 = cx_tiny.array_store(t_s1, i1, o8).unwrap();
    let t_eq = cx_tiny.array_eq(t_s2, t_c1).unwrap();
    let mut s_tiny = Solver::default();
    s_tiny.assert(&cx_tiny, t_eq).unwrap();
    assert_eq!(s_tiny.check(&mut cx_tiny).unwrap(), Status::Sat);

    // 5 pairwise-distinct (Array (_ BitVec 1) (_ BitVec 1)) arrays => UNSAT (only 2^2 = 4 exist)!
    let mut cx_ph = Context::new();
    let arrs: Vec<_> = (0..5)
        .map(|k| {
            cx_ph
                .array_symbol(format!("p{k}"), Width::W1, Width::W1)
                .unwrap()
        })
        .collect();
    let mut s_ph = Solver::default();
    for x in 0..5 {
        for y in (x + 1)..5 {
            let eq = cx_ph.array_eq(arrs[x], arrs[y]).unwrap();
            let ne = cx_ph.not(eq).unwrap();
            s_ph.assert(&cx_ph, ne).unwrap();
        }
    }
    assert_eq!(
        s_ph.check(&mut cx_ph).unwrap(),
        Status::Unsat,
        "only 4 distinct functions BitVec(1) -> BitVec(1) exist"
    );

    // 4. `Memory::lazy()` with 60 symbolic stores + `merge` + native QF_ABV export!
    let mut cx4 = Context::new();
    let mut mem = Memory::new("ram", Width::W64, Width::W8, Endian::Little).lazy();
    let m0 = mem.initial();
    let addr0 = cx4.symbol("addr0", Width::W64).unwrap();
    let val0 = cx4.constant_u64(Width::W8, 0x42).unwrap();
    let mut m_then = mem.store(&mut cx4, m0, addr0, val0).unwrap();
    let mut s4 = Solver::default();
    for k in 0..60u64 {
        let ak = cx4.symbol(format!("a{k}"), Width::W64).unwrap();
        let vk = cx4.symbol(format!("b{k}"), Width::W8).unwrap();
        let ne = cx4.ne(ak, addr0).unwrap();
        s4.assert(&cx4, ne).unwrap();
        m_then = mem.store(&mut cx4, m_then, ak, vk).unwrap();
    }
    let cond = cx4.symbol("cond", Width::W1).unwrap();
    let val_else = cx4.constant_u64(Width::W8, 0x99).unwrap();
    let m_else = mem.store(&mut cx4, m0, addr0, val_else).unwrap();
    let m_join = mem.merge(&mut cx4, cond, m_then, m_else).unwrap();
    let loaded = mem.load(&mut cx4, m_join, addr0, 1).unwrap();
    let expected = cx4.select(cond, val0, val_else).unwrap();
    let mismatch = cx4.ne(loaded, expected).unwrap();
    s4.assert(&cx4, mismatch).unwrap();
    assert_eq!(s4.check(&mut cx4).unwrap(), Status::Unsat);

    // Native QF_ABV export emits `(set-logic QF_ABV)` and native `store`/`select`/`ite`.
    let q_smt = smtlib::equivalence_query(&mut cx4, loaded, expected).unwrap();
    assert!(q_smt.starts_with("(set-logic QF_ABV)\n"), "{q_smt}");
    assert!(q_smt.contains("(select "));
    assert!(q_smt.contains("(store "));

    // 5. `smtlib::Session` handles 80 symbolic stores + `(get-model)` + `(get-value)` lazily.
    let mut script = String::from(
        "(set-logic QF_ABV)\n\
         (declare-const arr (Array (_ BitVec 32) (_ BitVec 8)))\n\
         (declare-const idx (_ BitVec 32))\n",
    );
    let mut cur = String::from("(store arr idx #x7a)");
    for k in 0..80 {
        script.push_str(&format!(
            "(declare-const k{k} (_ BitVec 32))\n\
             (declare-const v{k} (_ BitVec 8))\n\
             (assert (distinct k{k} idx))\n"
        ));
        cur = format!("(store {cur} k{k} v{k})");
    }
    script.push_str(&format!(
        "(declare-const out (_ BitVec 8))\n\
         (assert (= out (select {cur} idx)))\n\
         (check-sat)\n\
         (get-value (out))\n\
         (push)\n\
         (assert (distinct out #x7a))\n\
         (check-sat)\n\
         (pop)\n\
         (check-sat)\n\
         (get-model)\n"
    ));
    let mut cx5 = Context::new();
    let mut out = String::new();
    let summary = smtlib::run(&mut cx5, &script, &SolveConfig::default(), &mut out).unwrap();
    assert_eq!(
        (summary.sat, summary.unsat, summary.errors),
        (2, 1, 0),
        "{out}"
    );
    assert!(out.contains("((out #x7a))"), "{out}");
    assert!(
        out.contains("(define-fun arr () (Array (_ BitVec 32) (_ BitVec 8))"),
        "{out}"
    );
}

#[test]
fn track5_rtl_aiger_btor2_bmc_kinduction_sec_and_eqsat() {
    use bitwright::rtl::aiger::{Aiger, AndGate, Latch, Reset};
    use bitwright::rtl::btor2::{emit_btor2, parse_btor2};
    use bitwright::rtl::verify::{
        BmcConfig, KIndConfig, VerifyResult, bmc, check_seq_equiv, k_induction,
    };
    use bitwright::rtl::{StateVar, TransitionSystem};

    // 1. AIGER 1.9 ASCII <-> Binary round-trip + TransitionSystem + Aig bridge.
    let aag = "\
aag 5 1 2 1 2 1 1
2
4 5 0
6 10 1
8
11
3
8 2 4
10 6 5
i0 en
l0 toggle
l1 flag
o0 out
b0 err
c
round-trip test
";
    let parsed_ascii = Aiger::parse_ascii(aag).unwrap();
    assert_eq!(parsed_ascii.latches[0].reset, Reset::Zero);
    assert_eq!(parsed_ascii.latches[1].reset, Reset::One);
    let bin = parsed_ascii.to_binary().unwrap();
    let parsed_bin = Aiger::parse_binary(&bin).unwrap();
    assert_eq!(parsed_bin.inputs.len(), 1);
    assert_eq!(parsed_bin.latches.len(), 2);
    assert_eq!(parsed_bin.ands.len(), 2);
    assert_eq!(parsed_bin.bad.len(), 1);
    assert_eq!(parsed_bin.constraints.len(), 1);
    // Binary AIGER invariant: every AND gate has `lhs > rhs0 >= rhs1`.
    for g in &parsed_bin.ands {
        assert!(g.lhs > g.rhs0 && g.rhs0 >= g.rhs1, "{g:?}");
    }
    let re_ascii = parsed_bin.to_ascii();
    assert_eq!(Aiger::parse_ascii(&re_ascii).unwrap(), parsed_bin);

    // Bridge Aig <-> Aiger preserves semantics even when `Aig::and` stores `a <= b`.
    let mut raw_aig = bitwright::prove::aig::Aig::new();
    let a0 = raw_aig.input();
    let a1 = raw_aig.input();
    let g_and = raw_aig.and(a0, a1);
    let g_or = raw_aig.or(a0, a1);
    let exported = Aiger::from_aig(&raw_aig, &[a0, a1], &[g_and, g_or]);
    let exp_bin = exported.to_binary().unwrap();
    let re_loaded = Aiger::parse_binary(&exp_bin).unwrap();
    let (aig2, ins2, outs2) = re_loaded.to_aig().unwrap();
    assert_eq!((ins2.len(), outs2.len()), (2, 2));
    for v0 in [false, true] {
        for v1 in [false, true] {
            let vals = aig2.eval_all(|k| if k == 0 { v0 } else { v1 });
            assert_eq!(bitwright::prove::aig::Aig::value(&vals, outs2[0]), v0 && v1);
            assert_eq!(bitwright::prove::aig::Aig::value(&vals, outs2[1]), v0 || v1);
        }
    }

    // 2. BTOR2 safe modulo-5 counter: proved SAFE for all cycles via k-induction!
    let safe_btor2 = "\
1 sort bitvec 4
2 sort bitvec 1
3 zero 1
4 one 1
5 constd 1 4
6 constd 1 5
7 state 1 cnt
8 init 1 7 3
9 input 2 en
10 eq 2 7 5
11 add 1 7 4
12 ite 1 10 3 11
13 ite 1 9 12 7
14 next 1 7 13
15 ugte 2 7 6
16 bad 15 cnt_ge_5
17 output 7 cnt_out
";
    let mut cx = Context::new();
    let ts_safe = parse_btor2(&mut cx, safe_btor2).unwrap();
    let res_safe = k_induction(&mut cx, &ts_safe, &KIndConfig::default().with_max_k(10)).unwrap();
    assert!(
        matches!(res_safe, VerifyResult::Safe { .. }),
        "mod-5 counter must be proved safe by k-induction, got {res_safe:?}"
    );
    // Round-trip emit -> parse -> k-induction!
    let emitted_btor = emit_btor2(&mut cx, &ts_safe).unwrap();
    let mut cx_rt = Context::new();
    let ts_rt = parse_btor2(&mut cx_rt, &emitted_btor).unwrap();
    assert!(matches!(
        k_induction(&mut cx_rt, &ts_rt, &KIndConfig::default().with_max_k(10)).unwrap(),
        VerifyResult::Safe { .. }
    ));

    // Also test TransitionSystem -> AIGER -> binary -> TransitionSystem -> k-induction!
    let aiger_from_ts = Aiger::from_transition_system(&mut cx, &ts_safe, 100_000).unwrap();
    let aiger_bin = aiger_from_ts.to_binary().unwrap();
    let aiger_back = Aiger::parse_binary(&aiger_bin).unwrap();
    let mut cx_aig = Context::new();
    let ts_from_aig = aiger_back.to_transition_system(&mut cx_aig).unwrap();
    assert!(matches!(
        k_induction(
            &mut cx_aig,
            &ts_from_aig,
            &KIndConfig::default().with_max_k(10)
        )
        .unwrap(),
        VerifyResult::Safe { .. }
    ));

    // 3. BTOR2 buggy counter reaching `cnt == 5` at cycle 5: BMC returns verified trace!
    let buggy_btor2 = "\
1 sort bitvec 4
2 sort bitvec 1
3 zero 1
4 one 1
5 constd 1 5
6 state 1 cnt
7 init 1 6 3
8 add 1 6 4
9 next 1 6 8
10 eq 2 6 5
11 bad 10 hit_5
";
    let mut cx_bug = Context::new();
    let ts_bug = parse_btor2(&mut cx_bug, buggy_btor2).unwrap();
    let res_bug = bmc(
        &mut cx_bug,
        &ts_bug,
        &BmcConfig::default().with_max_depth(8),
    )
    .unwrap();
    match res_bug {
        VerifyResult::Unsafe { depth, trace } => {
            assert_eq!(depth, 5);
            assert_eq!(trace.steps.len(), 6);
            assert_eq!(trace.bad_index, Some(0));
            assert_eq!(trace.steps[5].states[0].1.to_u64(), Some(5));
        }
        other => panic!("expected Unsafe at depth 5, got {other:?}"),
    }

    // 4. BTOR2 array-state memory: writes at `addr` with `0xab`, reads back next cycle.
    let arr_btor2 = "\
1 sort bitvec 8
2 sort bitvec 1
3 sort array 1 1
4 state 3 mem
5 zero 1
6 init 3 4 5
7 input 1 addr
8 consth 1 ab
9 write 3 4 7 8
10 next 3 4 9
11 state 1 prev_addr
12 init 1 11 5
13 next 1 11 7
14 state 2 wrote
15 zero 2
16 one 2
17 init 2 14 15
18 next 2 14 16
19 read 1 4 11
20 neq 2 19 8
21 and 2 14 20
22 bad 21 read_mismatch
";
    let mut cx_arr = Context::new();
    let ts_arr = parse_btor2(&mut cx_arr, arr_btor2).unwrap();
    let res_arr = k_induction(&mut cx_arr, &ts_arr, &KIndConfig::default().with_max_k(4)).unwrap();
    assert!(
        matches!(res_arr, VerifyResult::Safe { .. }),
        "array-state write-then-read invariant must prove safe, got {res_arr:?}"
    );

    // 5. Sequential Equivalence Checking (SEC): `ite(cnt == 3, 0, cnt + 1)` vs `(cnt + 1) & 3`.
    let mut cx_sec = Context::new();
    let en = cx_sec.symbol("en", Width::W1).unwrap();
    let c1 = cx_sec.symbol("c1", Width::W4).unwrap();
    let c2 = cx_sec.symbol("c2", Width::W4).unwrap();
    let z4 = cx_sec.zero(Width::W4).unwrap();
    let o4 = cx_sec.one(Width::W4).unwrap();
    let k3 = cx_sec.constant_u64(Width::W4, 3).unwrap();

    let c1_inc = cx_sec.add(c1, o4).unwrap();
    let c1_wrap = cx_sec.eq(c1, k3).unwrap();
    let c1_step = cx_sec.select(c1_wrap, z4, c1_inc).unwrap();
    let c1_next = cx_sec.select(en, c1_step, c1).unwrap();
    let mut lhs = TransitionSystem::new();
    lhs.add_input("en", en)
        .add_state(StateVar {
            name: "cnt".into(),
            symbol: c1,
            init: Some(z4),
            next: Some(c1_next),
        })
        .add_output("out", c1);

    let c2_inc = cx_sec.add(c2, o4).unwrap();
    let c2_mask = cx_sec.and(c2_inc, k3).unwrap();
    let c2_next = cx_sec.select(en, c2_mask, c2).unwrap();
    let mut rhs = TransitionSystem::new();
    rhs.add_input("en", en)
        .add_state(StateVar {
            name: "cnt".into(),
            symbol: c2,
            init: Some(z4),
            next: Some(c2_next),
        })
        .add_output("out", c2);

    assert!(matches!(
        check_seq_equiv(
            &mut cx_sec,
            &lhs,
            &rhs,
            &KIndConfig::default().with_max_k(8)
        )
        .unwrap(),
        VerifyResult::Safe { .. }
    ));

    // Break `rhs` (wrap at 7 instead of 3) -> SEC refutes at cycle 4!
    let k7 = cx_sec.constant_u64(Width::W4, 7).unwrap();
    let c2_bad_mask = cx_sec.and(c2_inc, k7).unwrap();
    let c2_bad_next = cx_sec.select(en, c2_bad_mask, c2).unwrap();
    let mut rhs_bad = rhs.clone();
    rhs_bad.states[0].next = Some(c2_bad_next);
    match check_seq_equiv(
        &mut cx_sec,
        &lhs,
        &rhs_bad,
        &KIndConfig::default().with_max_k(8),
    )
    .unwrap()
    {
        VerifyResult::Unsafe { depth, trace } => {
            assert_eq!(depth, 4);
            assert_eq!(trace.bad_index, Some(0));
        }
        other => panic!("expected SEC mismatch at depth 4, got {other:?}"),
    }

    // Silence unused imports check on AndGate / Latch by testing struct construction.
    let _ = (
        Latch {
            lit: 2,
            next: 3,
            reset: Reset::Undef,
        },
        AndGate {
            lhs: 4,
            rhs0: 2,
            rhs1: 2,
        },
    );
}

#[cfg(feature = "eqsat")]
#[test]
fn track5_rtl_eqsat_area_and_latency() {
    use bitwright::rtl::TransitionSystem;
    use bitwright::rtl::optimize::{HardwareCost, OptimizeConfig, optimize_system};
    use bitwright::rtl::verify::check_comb_equiv;

    let mut cx_opt = Context::new();
    let o32 = ParseOptions::width(Width::W32);
    let a = cx_opt.symbol("a", Width::W32).unwrap();
    let b = cx_opt.symbol("b", Width::W32).unwrap();
    let c = cx_opt.symbol("c", Width::W32).unwrap();
    let d = cx_opt.symbol("d", Width::W32).unwrap();
    let orig_chain = cx_opt.parse("((a + b) + c) + d", &o32).unwrap();
    let orig_fact = cx_opt.parse("a * b + a * c", &o32).unwrap();
    let mut ts_lat = TransitionSystem::new();
    for (n, s) in [("a", a), ("b", b), ("c", c), ("d", d)] {
        ts_lat.add_input(n, s);
    }
    ts_lat.add_output("sum4", orig_chain);
    let rep_lat = optimize_system(
        &mut cx_opt,
        &mut ts_lat,
        &OptimizeConfig::default().with_cost(HardwareCost::latency()),
    )
    .unwrap();
    assert_eq!(rep_lat.rejected_roots, 0);
    assert!(
        cx_opt.height(ts_lat.outputs[0].1).unwrap() < cx_opt.height(orig_chain).unwrap(),
        "latency extraction should balance 4-input adder chain from height 3 to 2"
    );
    assert!(matches!(
        check_comb_equiv(
            &mut cx_opt,
            &[orig_chain],
            &[ts_lat.outputs[0].1],
            &ProveConfig::default()
        )
        .unwrap(),
        Outcome::Proved(_)
    ));

    let mut ts_area = TransitionSystem::new();
    for (n, s) in [("a", a), ("b", b), ("c", c)] {
        ts_area.add_input(n, s);
    }
    ts_area.add_output("mac", orig_fact);
    let rep_area = optimize_system(
        &mut cx_opt,
        &mut ts_area,
        &OptimizeConfig::default().with_cost(HardwareCost::area()),
    )
    .unwrap();
    assert_eq!(rep_area.modified_roots, 1);
    assert_eq!(rep_area.verified_roots, 1);
    assert_eq!(rep_area.rejected_roots, 0);
    let want_fact = cx_opt.parse("a * (b + c)", &o32).unwrap();
    assert_eq!(ts_area.outputs[0].1, want_fact);
}

#[test]
fn track6_ml_fp8_e4m3fn_ulp_fma_quant_and_fp_rules() {
    use bitwright::engine::Engine;
    use bitwright::fp::ml::{
        E4m3Overflow, QuantScheme, SpecialPolicy, e4m3fn_is_nan, e4m3fn_is_nan_val,
        e4m3fn_max_finite, e4m3fn_nan, e4m3fn_to_fp, e4m3fn_to_fp_val, fma_exact_equal,
        fma_vs_unfused_within_ulps, fp_to_e4m3fn, fp_to_e4m3fn_val, ulp_distance_expr,
        verify_mixed_precision, verify_within_ulps, within_abs_error, within_rel_error,
        within_ulps,
    };
    use bitwright::fp::{FpCmpOp, FpFormat, FpOp, FpTest, RoundingMode};
    use bitwright::prove::{self, Config as ProveConfig, Outcome};
    use bitwright::{Assumptions, BitVec, Context, ParseOptions, SymbolKey, Width};

    let eval1 = |cx: &mut Context, e, pairs: &[(&str, BitVec)]| -> BitVec {
        let env: Vec<(SymbolKey, BitVec)> = pairs
            .iter()
            .map(|(n, v)| (SymbolKey::from(*n), *v))
            .collect();
        cx.eval(&[e], env.as_slice()).unwrap()[0]
    };

    // Independent mathematical f64 reference for OCP FP8 E4M3FN.
    fn ref_e4m3fn_to_f64(b: u8) -> f64 {
        let sign = if (b & 0x80) != 0 { -1.0 } else { 1.0 };
        let exp = (b >> 3) & 0x0f;
        let man = b & 0x07;
        if exp == 0x0f && man == 0x07 {
            return f64::NAN;
        }
        if exp == 0 {
            sign * f64::from(man) * 2.0f64.powi(-9)
        } else {
            sign * (1.0 + f64::from(man) / 8.0) * 2.0f64.powi(i32::from(exp) - 7)
        }
    }

    fn ref_f16_to_f64(bits: u16) -> f64 {
        let sign = if (bits & 0x8000) != 0 { -1.0 } else { 1.0 };
        let exp = (bits >> 10) & 0x1f;
        let man = bits & 0x03ff;
        if exp == 0x1f {
            return if man == 0 {
                sign * f64::INFINITY
            } else {
                f64::NAN
            };
        }
        if exp == 0 {
            sign * f64::from(man) * 2.0f64.powi(-24)
        } else {
            sign * (1.0 + f64::from(man) / 1024.0) * 2.0f64.powi(i32::from(exp) - 15)
        }
    }

    fn ref_bf16_to_f64(bits: u16) -> f64 {
        f64::from(f32::from_bits(u32::from(bits) << 16))
    }

    // Build exact sorted table of the 127 non-negative finite E4M3FN magnitudes (0x00..=0x7e)
    // plus virtual 0x7f = 480.0 for exact overflow tie-breaking.
    let mut mags = [0.0f64; 128];
    for (b, slot) in mags.iter_mut().enumerate().take(127) {
        *slot = ref_e4m3fn_to_f64(b as u8);
    }
    mags[127] = 480.0; // virtual overflow step (exp=15, man=7, odd LSB)

    let ref_f64_to_e4m3fn = |v: f64, rm: RoundingMode, ovf: E4m3Overflow| -> u8 {
        if v.is_nan() {
            return 0x7f;
        }
        let neg = v.is_sign_negative();
        let sbit = if neg { 0x80u8 } else { 0x00u8 };
        if v == 0.0 {
            return sbit;
        }
        if v.is_infinite() {
            return match ovf {
                E4m3Overflow::Nan => 0x7f,
                E4m3Overflow::Saturate => sbit | 0x7e,
            };
        }
        let a = v.abs();
        // Find bracket [mags[i], mags[i+1]] containing `a`, or above 448.0.
        if a > 448.0 {
            let overflows = match rm {
                RoundingMode::Rne => a > 464.0, // 448 (0x7e, even) wins exact tie at 464.0
                RoundingMode::Rna => a >= 464.0,
                RoundingMode::Rtp => !neg,
                RoundingMode::Rtn => neg,
                RoundingMode::Rtz => false,
                _ => unreachable!(),
            };
            return if overflows {
                match ovf {
                    E4m3Overflow::Nan => 0x7f,
                    E4m3Overflow::Saturate => sbit | 0x7e,
                }
            } else {
                sbit | 0x7e
            };
        }
        // Binary search in mags[0..=126].
        let hi = mags[..=126].partition_point(|&m| m < a);
        if mags[hi] == a {
            return sbit | (hi as u8);
        }
        let lo = hi - 1;
        let choose_hi = match rm {
            RoundingMode::Rne => {
                let d_lo = a - mags[lo];
                let d_hi = mags[hi] - a;
                d_hi < d_lo || (d_hi == d_lo && (hi & 1) == 0)
            }
            RoundingMode::Rna => {
                let d_lo = a - mags[lo];
                let d_hi = mags[hi] - a;
                d_hi <= d_lo
            }
            RoundingMode::Rtp => !neg,
            RoundingMode::Rtn => neg,
            RoundingMode::Rtz => false,
            _ => unreachable!(),
        };
        sbit | (if choose_hi { hi } else { lo } as u8)
    };

    // 1. Constants & new formats (Width::W4, F8_E5M2, F8_E4M3_IEEE, TF32).
    assert_eq!(Width::W4.bits(), 4);
    assert_eq!(FpFormat::F8_E5M2.width(), Width::W8);
    assert_eq!(FpFormat::F8_E4M3_IEEE.width(), Width::W8);
    assert_eq!(FpFormat::TF32.width(), Width::new(19).unwrap());
    assert_eq!(e4m3fn_max_finite(false).to_u64(), Some(0x7e));
    assert_eq!(e4m3fn_max_finite(true).to_u64(), Some(0xfe));
    assert_eq!(e4m3fn_nan(false).to_u64(), Some(0x7f));
    assert_eq!(e4m3fn_nan(true).to_u64(), Some(0xff));
    assert!(e4m3fn_is_nan_val(&e4m3fn_nan(false)).unwrap());
    assert!(e4m3fn_is_nan_val(&e4m3fn_nan(true)).unwrap());
    assert!(!e4m3fn_is_nan_val(&e4m3fn_max_finite(false)).unwrap());

    // 2. Exhaustive 65,536-value verification of F16 -> E4M3FN and BF16 -> E4M3FN across ALL 5
    // rounding modes and BOTH overflow policies!
    let all_rms = [
        RoundingMode::Rne,
        RoundingMode::Rna,
        RoundingMode::Rtp,
        RoundingMode::Rtn,
        RoundingMode::Rtz,
    ];
    for ovf in [E4m3Overflow::Nan, E4m3Overflow::Saturate] {
        for rm in all_rms {
            for bits in 0u16..=u16::MAX {
                let bv = BitVec::wrapping_from_u64(Width::W16, u64::from(bits));
                let got_f16 = fp_to_e4m3fn_val(&bv, FpFormat::F16, rm, ovf)
                    .unwrap()
                    .to_u64()
                    .unwrap() as u8;
                let want_f16 = ref_f64_to_e4m3fn(ref_f16_to_f64(bits), rm, ovf);
                assert_eq!(
                    got_f16, want_f16,
                    "F16->E4M3FN mismatch bits={bits:#06x} rm={rm:?} ovf={ovf:?}"
                );

                let got_bf16 = fp_to_e4m3fn_val(&bv, FpFormat::BF16, rm, ovf)
                    .unwrap()
                    .to_u64()
                    .unwrap() as u8;
                let want_bf16 = ref_f64_to_e4m3fn(ref_bf16_to_f64(bits), rm, ovf);
                assert_eq!(
                    got_bf16, want_bf16,
                    "BF16->E4M3FN mismatch bits={bits:#06x} rm={rm:?} ovf={ovf:?}"
                );
            }
        }
    }

    // 3. Exhaustive 256-value verification of E4M3FN -> F16/BF16/F32/F8_E5M2 concrete + symbolic!
    let mut cx = Context::new();
    let x8 = cx.symbol("x8", Width::W8).unwrap();
    let x8_is_nan = e4m3fn_is_nan(&mut cx, x8).unwrap();
    for fmt in [
        FpFormat::F16,
        FpFormat::BF16,
        FpFormat::F32,
        FpFormat::F8_E5M2,
    ] {
        let sym_to_fp = e4m3fn_to_fp(&mut cx, x8, fmt, RoundingMode::Rne).unwrap();
        for b in 0u8..=u8::MAX {
            let bv = BitVec::wrapping_from_u64(Width::W8, u64::from(b));
            let val = e4m3fn_to_fp_val(&bv, fmt, RoundingMode::Rne).unwrap();
            let eval_sym = eval1(&mut cx, sym_to_fp, &[("x8", bv)]);
            assert_eq!(
                eval_sym, val,
                "symbolic vs concrete e4m3fn_to_fp mismatch b={b:#04x} fmt={fmt:?}"
            );
            if fmt == FpFormat::F32 {
                let got_f32 = f32::from_bits(val.to_u64().unwrap() as u32);
                let want_f64 = ref_e4m3fn_to_f64(b);
                if want_f64.is_nan() {
                    assert!(got_f32.is_nan());
                    assert_eq!(eval1(&mut cx, x8_is_nan, &[("x8", bv)]).to_u64(), Some(1));
                } else {
                    assert_eq!(f64::from(got_f32), want_f64);
                    assert_eq!(got_f32.is_sign_negative(), want_f64.is_sign_negative());
                    assert_eq!(eval1(&mut cx, x8_is_nan, &[("x8", bv)]).to_u64(), Some(0));
                }
            }
        }
    }

    // Verify symbolic fp_to_e4m3fn agrees with concrete fp_to_e4m3fn_val on key boundary points
    // and proves E4M3FN -> F16 -> E4M3FN round-trip exactness on every finite value!
    let sym_f16 = e4m3fn_to_fp(&mut cx, x8, FpFormat::F16, RoundingMode::Rne).unwrap();
    let rt_e4m3 = fp_to_e4m3fn(
        &mut cx,
        sym_f16,
        FpFormat::F16,
        RoundingMode::Rne,
        E4m3Overflow::Nan,
    )
    .unwrap();
    let not_nan_x8 = cx.not(x8_is_nan).unwrap();
    let mut rt_assump = Assumptions::new();
    rt_assump.assume_true(&mut cx, not_nan_x8).unwrap();
    let rt_eq = cx.eq(rt_e4m3, x8).unwrap();
    assert!(
        matches!(
            prove::valid_under(&mut cx, rt_eq, Some(&rt_assump), &ProveConfig::default()).unwrap(),
            Outcome::Proved(_)
        ),
        "E4M3FN -> F16 -> E4M3FN must be exact for all 254 finite E4M3FN values"
    );

    // Also verify symbolic vs concrete fp_to_e4m3fn on critical F16 boundary values including 464.0.
    let f16_sym = cx.symbol("f16_sym", Width::W16).unwrap();
    let sym_to_e4_nan = fp_to_e4m3fn(
        &mut cx,
        f16_sym,
        FpFormat::F16,
        RoundingMode::Rne,
        E4m3Overflow::Nan,
    )
    .unwrap();
    let sym_to_e4_sat = fp_to_e4m3fn(
        &mut cx,
        f16_sym,
        FpFormat::F16,
        RoundingMode::Rna,
        E4m3Overflow::Saturate,
    )
    .unwrap();
    for bits in [
        0x0000u16, 0x8000, 0x0001, 0x3c00, 0x5800, 0x5f00, 0x5f40, 0x5f41, 0x7bff, 0x7c00, 0xfc00,
        0x7e00, 0xdf40, 0xdf41,
    ] {
        let bv = BitVec::wrapping_from_u64(Width::W16, u64::from(bits));
        assert_eq!(
            eval1(&mut cx, sym_to_e4_nan, &[("f16_sym", bv)]),
            fp_to_e4m3fn_val(&bv, FpFormat::F16, RoundingMode::Rne, E4m3Overflow::Nan).unwrap(),
        );
        assert_eq!(
            eval1(&mut cx, sym_to_e4_sat, &[("f16_sym", bv)]),
            fp_to_e4m3fn_val(
                &bv,
                FpFormat::F16,
                RoundingMode::Rna,
                E4m3Overflow::Saturate
            )
            .unwrap(),
        );
    }

    // 4. Zero-widening exact ULP distance, absolute/relative error, and FMA contraction checks.
    let pz16 = FpFormat::F16.zero(false);
    let nz16 = FpFormat::F16.zero(true);
    let p_min_sub = BitVec::wrapping_from_u64(Width::W16, 0x0001);
    let n_min_sub = BitVec::wrapping_from_u64(Width::W16, 0x8001);
    assert_eq!(
        FpFormat::F16
            .ulp_distance(&pz16, &nz16)
            .unwrap()
            .unwrap()
            .to_u64(),
        Some(0)
    );
    assert_eq!(
        FpFormat::F16
            .ulp_distance(&n_min_sub, &p_min_sub)
            .unwrap()
            .unwrap()
            .to_u64(),
        Some(2)
    );
    assert!(
        FpFormat::F16
            .ulp_distance(&FpFormat::F16.nan(), &pz16)
            .unwrap()
            .is_none()
    );

    // Symbolic ULP distance matches concrete ULP distance and verifies exactness on F8_E5M2!
    let fa = cx.symbol("fa", Width::W8).unwrap();
    let fb = cx.symbol("fb", Width::W8).unwrap();
    let sym_ulp = ulp_distance_expr(&mut cx, FpFormat::F8_E5M2, fa, fb).unwrap();
    for (a_u, b_u, want) in [
        (0x00u64, 0x80u64, 0u64),
        (0x81, 0x01, 2),
        (0x3c, 0x3f, 3),
        (0xbc, 0x3c, 2 * 0x3c),
    ] {
        let av = BitVec::wrapping_from_u64(Width::W8, a_u);
        let bv = BitVec::wrapping_from_u64(Width::W8, b_u);
        assert_eq!(
            eval1(&mut cx, sym_ulp, &[("fa", av), ("fb", bv)]).to_u64(),
            Some(want)
        );
        assert_eq!(
            FpFormat::F8_E5M2
                .ulp_distance(&av, &bv)
                .unwrap()
                .unwrap()
                .to_u64(),
            Some(want)
        );
    }

    // Prove `within_ulps(fa, fa, 0)` holds under MatchSpecials, while Strict refutes on NaN.
    assert!(matches!(
        verify_within_ulps(
            &mut cx,
            FpFormat::F8_E5M2,
            fa,
            fa,
            0,
            SpecialPolicy::MatchSpecials,
            None,
            &ProveConfig::default()
        )
        .unwrap(),
        Outcome::Proved(_)
    ));
    assert!(matches!(
        verify_within_ulps(
            &mut cx,
            FpFormat::F8_E5M2,
            fa,
            fa,
            0,
            SpecialPolicy::Strict,
            None,
            &ProveConfig::default()
        )
        .unwrap(),
        Outcome::Refuted(_)
    ));
    let _ = within_ulps(
        &mut cx,
        FpFormat::F8_E5M2,
        fa,
        fb,
        1,
        SpecialPolicy::FiniteOnly,
    )
    .unwrap();

    // Exact absolute and relative error predicates on F8_E5M2:
    // `a + 0` vs `a` has abs error <= 0 and rel error <= 0 for finite `a`.
    let fa_nan = cx.fp_test(FpFormat::F8_E5M2, FpTest::Nan, fa).unwrap();
    let fa_inf = cx.fp_test(FpFormat::F8_E5M2, FpTest::Infinite, fa).unwrap();
    let fa_spec = cx.or(fa_nan, fa_inf).unwrap();
    let fin_fa = cx.not(fa_spec).unwrap();
    let mut fin_a = Assumptions::new();
    fin_a.assume_true(&mut cx, fin_fa).unwrap();
    let zero8 = cx.constant(&FpFormat::F8_E5M2.zero(false)).unwrap();
    let fa_plus_0 = cx
        .fp(
            FpOp::Add(RoundingMode::Rne),
            FpFormat::F8_E5M2,
            &[fa, zero8],
        )
        .unwrap();
    let abs_ok = within_abs_error(
        &mut cx,
        FpFormat::F8_E5M2,
        fa,
        fa_plus_0,
        &FpFormat::F8_E5M2.zero(false),
        SpecialPolicy::FiniteOnly,
    )
    .unwrap();
    let rel_ok = within_rel_error(
        &mut cx,
        FpFormat::F8_E5M2,
        fa,
        fa_plus_0,
        &FpFormat::F8_E5M2.zero(false),
        SpecialPolicy::FiniteOnly,
    )
    .unwrap();
    assert!(matches!(
        prove::valid_under(&mut cx, abs_ok, Some(&fin_a), &ProveConfig::default()).unwrap(),
        Outcome::Proved(_)
    ));
    assert!(matches!(
        prove::valid_under(&mut cx, rel_ok, Some(&fin_a), &ProveConfig::default()).unwrap(),
        Outcome::Proved(_)
    ));

    // FMA contraction vs unfused `a * b + c` on F8_E5M2:
    // Exact equality is REFUTED (double-rounding / cancellation differs!), whereas with `c = -0`
    // FMA and unfused `a * b + (-0)` are within 0 ULPs!
    let fc = cx.symbol("fc", Width::W8).unwrap();
    let fma_eq_pred = fma_exact_equal(
        &mut cx,
        FpFormat::F8_E5M2,
        RoundingMode::Rne,
        fa,
        fb,
        fc,
        SpecialPolicy::MatchSpecials,
    )
    .unwrap();
    assert!(matches!(
        prove::valid(&mut cx, fma_eq_pred, &ProveConfig::default()).unwrap(),
        Outcome::Refuted(_)
    ));
    let nz8 = cx.constant(&FpFormat::F8_E5M2.zero(true)).unwrap();
    let fma_nz_pred = fma_vs_unfused_within_ulps(
        &mut cx,
        FpFormat::F8_E5M2,
        RoundingMode::Rne,
        fa,
        fb,
        nz8,
        0,
        SpecialPolicy::MatchSpecials,
    )
    .unwrap();
    assert!(matches!(
        prove::valid(&mut cx, fma_nz_pred, &ProveConfig::default()).unwrap(),
        Outcome::Proved(_)
    ));

    // 5. Affine integer quantization (`QuantScheme`): symmetric i4 and asymmetric u4 in F16!
    // Power-of-2 scale `0.5` (`0x3800` in F16):
    //   - `quant_roundtrip_exact`: every i4 value `q in [-8, 7]` round-trips through F16 exact!
    //   - `quant_error_within`: every finite F16 `x` in `[-4.0, 3.5]` quantizes with error <= `0.25`!
    let scale_half = BitVec::wrapping_from_u64(Width::W16, 0x3800); // 0.5 in F16
    let tol_quarter = BitVec::wrapping_from_u64(Width::W16, 0x3400); // 0.25 in F16
    let q_sym = QuantScheme::symmetric(
        FpFormat::F16,
        Width::W4,
        true,
        scale_half,
        RoundingMode::Rne,
    )
    .unwrap();
    let q_sym_var = cx.symbol("q4", Width::W4).unwrap();
    let rt_pred = q_sym.quant_roundtrip_exact(&mut cx, q_sym_var).unwrap();
    assert!(
        matches!(
            prove::valid(&mut cx, rt_pred, &ProveConfig::default()).unwrap(),
            Outcome::Proved(_)
        ),
        "symmetric i4 dequant -> quant round-trip in F16 must be exact"
    );

    let x_f16 = cx.symbol("x_f16", Width::W16).unwrap();
    let lo_f16 = cx.constant_u64(Width::W16, 0xc400).unwrap(); // -4.0 in F16
    let hi_f16 = cx.constant_u64(Width::W16, 0x4300).unwrap(); // +3.5 in F16
    let ge_lo = cx
        .fp_cmp(FpFormat::F16, FpCmpOp::Ge, x_f16, lo_f16)
        .unwrap();
    let le_hi = cx
        .fp_cmp(FpFormat::F16, FpCmpOp::Le, x_f16, hi_f16)
        .unwrap();
    let mut in_range = Assumptions::new();
    in_range.assume_true(&mut cx, ge_lo).unwrap();
    in_range.assume_true(&mut cx, le_hi).unwrap();
    let q_err = q_sym
        .quant_error_within(&mut cx, x_f16, &tol_quarter, SpecialPolicy::FiniteOnly)
        .unwrap();
    assert!(
        matches!(
            prove::valid_under(&mut cx, q_err, Some(&in_range), &ProveConfig::default()).unwrap(),
            Outcome::Proved(_)
        ),
        "symmetric i4 quantization error on [-4.0, 3.5] with scale 0.5 must be <= 0.25"
    );

    // Asymmetric u4 with zero-point = 5: exact round-trip for every u4 in [0, 15]!
    let zp5 = BitVec::wrapping_from_u64(Width::W4, 5);
    let q_asym = QuantScheme::asymmetric(
        FpFormat::F16,
        Width::W4,
        false,
        scale_half,
        zp5,
        RoundingMode::Rne,
    )
    .unwrap();
    let u4_var = cx.symbol("u4", Width::W4).unwrap();
    let rt_asym = q_asym.quant_roundtrip_exact(&mut cx, u4_var).unwrap();
    assert!(matches!(
        prove::valid(&mut cx, rt_asym, &ProveConfig::default()).unwrap(),
        Outcome::Proved(_)
    ));

    // verify_mixed_precision wrapper: F8_E5M2 reference vs F16 cast-down agrees within 0 ULPs!
    let f8_x = cx.symbol("f8_x", Width::W8).unwrap();
    let f8_to_f16 = cx
        .fp(
            FpOp::Convert {
                to: FpFormat::F16,
                rm: RoundingMode::Rne,
            },
            FpFormat::F8_E5M2,
            &[f8_x],
        )
        .unwrap();
    let f16_to_f8 = cx
        .fp(
            FpOp::Convert {
                to: FpFormat::F8_E5M2,
                rm: RoundingMode::Rne,
            },
            FpFormat::F16,
            &[f8_to_f16],
        )
        .unwrap();
    assert!(matches!(
        verify_mixed_precision(
            &mut cx,
            FpFormat::F8_E5M2,
            f8_x,
            f16_to_f8,
            0,
            SpecialPolicy::MatchSpecials,
            None,
            &ProveConfig::default()
        )
        .unwrap(),
        Outcome::Proved(_)
    ));

    // 6. Track 6 FP identities & core.bwr rules:
    //    - `convert_widen_compose` (O(1) construction-time): f16 -> f32 -> bf16 => f16 -> bf16
    //    - `convert_from_{s,u}bv_exact` (O(1) construction-time): convert(f32->bf16, from_sbv(i8)) => from_sbv(bf16, i8)
    //    - `convert_same` & `fma_zero_prod` in `core.bwr`
    let mut cx_r = Context::new();
    let o16 = ParseOptions::width(Width::W16);
    let e_compose = cx_r
        .parse(
            "fp.convert.rne.f32.bf16(fp.convert.rne.f16.f32(x:16))",
            &o16,
        )
        .unwrap();
    let want_compose = cx_r.parse("fp.convert.rne.f16.bf16(x:16)", &o16).unwrap();
    assert_eq!(e_compose, want_compose);

    let e_from_s = cx_r
        .parse("fp.convert.rne.f32.bf16(fp.from_sbv.rne.f32(i:8))", &o16)
        .unwrap();
    let want_from_s = cx_r.parse("fp.from_sbv.rne.bf16(i:8)", &o16).unwrap();
    assert_eq!(e_from_s, want_from_s);

    let e_from_u = cx_r
        .parse("fp.convert.rne.f32.bf16(fp.from_ubv.rne.f32(u:8))", &o16)
        .unwrap();
    let want_from_u = cx_r.parse("fp.from_ubv.rne.bf16(u:8)", &o16).unwrap();
    assert_eq!(e_from_u, want_from_u);

    let engine = Engine::standard();
    let o32 = ParseOptions::width(Width::W32);
    let e_same = cx_r
        .parse("fp.convert.rne.f32.f32(fp.from_sbv.rne.f32(j:32))", &o32)
        .unwrap();
    let want_same = cx_r.parse("fp.from_sbv.rne.f32(j:32)", &o32).unwrap();
    assert_eq!(engine.simplify(&mut cx_r, e_same).unwrap().expr, want_same);

    let e_fma0 = cx_r
        .parse(
            "fp.fma.rne.f32(fp.from_sbv.rne.f32(i:8), 0:32, fp.from_ubv.rne.f32(u:8 | 1))",
            &o32,
        )
        .unwrap();
    let want_fma0 = cx_r.parse("fp.from_ubv.rne.f32(u:8 | 1)", &o32).unwrap();
    assert_eq!(engine.simplify(&mut cx_r, e_fma0).unwrap().expr, want_fma0);
}
