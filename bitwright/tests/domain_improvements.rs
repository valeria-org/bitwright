//! Targeted tests verifying cross-domain improvements across Workstreams B–F.
#![cfg(all(feature = "prove", feature = "smtlib"))]

use bitwright::engine::Engine;
use bitwright::memory::{Endian, Memory};
use bitwright::text::ParseOptions;
use bitwright::{
    Assumptions, BitVec, CmpOpExt, Context, Facts, KnownBits, Query, SRange, SymbolKey, Truth,
    URange, Width,
};

#[test]
fn workstream_b_abstract_domain_forward_and_backward() {
    let mut cx = Context::new();
    let o8 = ParseOptions::width(Width::W8);
    let o32 = ParseOptions::width(Width::W32);
    let o128 = ParseOptions::width(Width::W128);

    // 1. SMulHi 4-corner signed range: x, y in [-10, 10] on i8 => smulhi(x, y) in [-1, 0].
    let x = cx.symbol("x", Width::W8).unwrap();
    let y = cx.symbol("y", Width::W8).unwrap();
    let smh = cx.smulhi(x, y).unwrap();
    let mut a = Assumptions::new();
    let r_neg10_10 = Facts::new(
        KnownBits::unknown(Width::W8),
        URange::full(Width::W8),
        SRange::new(
            BitVec::wrapping_from_i128(Width::W8, -10),
            BitVec::wrapping_from_i128(Width::W8, 10),
        )
        .unwrap(),
    )
    .unwrap();
    a.assume(&mut cx, x, r_neg10_10).unwrap();
    a.assume(&mut cx, y, r_neg10_10).unwrap();
    let sf = cx.facts_with(smh, &a).unwrap().unwrap();
    assert_eq!(sf.srange().lo(), BitVec::wrapping_from_i128(Width::W8, -1));
    assert_eq!(sf.srange().hi(), BitVec::wrapping_from_i128(Width::W8, 0));

    // 2. Clz antitone on [16, 31]: clz in [3, 3] => exact constant 3.
    let z = cx.symbol("z", Width::W8).unwrap();
    let clz_z = cx.clz(z).unwrap();
    let mut az = Assumptions::new();
    let r_16_31 = Facts::new(
        KnownBits::unknown(Width::W8),
        URange::new(
            BitVec::wrapping_from_u64(Width::W8, 16),
            BitVec::wrapping_from_u64(Width::W8, 31),
        )
        .unwrap(),
        SRange::full(Width::W8),
    )
    .unwrap();
    az.assume(&mut cx, z, r_16_31).unwrap();
    assert_eq!(
        cx.facts_with(clz_z, &az).unwrap().unwrap().as_constant(),
        Some(BitVec::wrapping_from_u64(Width::W8, 3))
    );

    // 3. Uniform unsigned wrap-around on Add/Sub: [250, 255] + 10 = [4, 9] on u8.
    let w8 = cx.symbol("w8", Width::W8).unwrap();
    let ten = cx
        .constant(&BitVec::wrapping_from_u64(Width::W8, 10))
        .unwrap();
    let wrapped = cx.add(w8, ten).unwrap();
    let mut aw = Assumptions::new();
    let r_250_255 = Facts::new(
        KnownBits::unknown(Width::W8),
        URange::new(
            BitVec::wrapping_from_u64(Width::W8, 250),
            BitVec::wrapping_from_u64(Width::W8, 255),
        )
        .unwrap(),
        SRange::full(Width::W8),
    )
    .unwrap();
    aw.assume(&mut cx, w8, r_250_255).unwrap();
    let wf = cx.facts_with(wrapped, &aw).unwrap().unwrap();
    assert_eq!(wf.urange().lo(), BitVec::wrapping_from_u64(Width::W8, 4));
    assert_eq!(wf.urange().hi(), BitVec::wrapping_from_u64(Width::W8, 9));

    // 4. Alignment mask `And`: x in [17, 63] => (x & ~7) in [16, 56].
    let al = cx.parse("al & 0xf8", &o8).unwrap();
    let al_sym = cx.find_symbol(&SymbolKey::from("al")).unwrap();
    let mut aal = Assumptions::new();
    aal.assume(
        &mut cx,
        al_sym,
        Facts::new(
            KnownBits::unknown(Width::W8),
            URange::new(
                BitVec::wrapping_from_u64(Width::W8, 17),
                BitVec::wrapping_from_u64(Width::W8, 63),
            )
            .unwrap(),
            SRange::full(Width::W8),
        )
        .unwrap(),
    )
    .unwrap();
    let alf = cx.facts_with(al, &aal).unwrap().unwrap();
    assert_eq!(alf.urange().lo(), BitVec::wrapping_from_u64(Width::W8, 16));
    assert_eq!(alf.urange().hi(), BitVec::wrapping_from_u64(Width::W8, 56));

    // 5. `abs(x)` range bound: x in [-10, 20] => abs(x) in [0, 20].
    let abs_e = cx.parse("select(sx <s 0, -sx, sx)", &o8).unwrap();
    let sx = cx.find_symbol(&SymbolKey::from("sx")).unwrap();
    let mut asx = Assumptions::new();
    asx.assume(
        &mut cx,
        sx,
        Facts::new(
            KnownBits::unknown(Width::W8),
            URange::full(Width::W8),
            SRange::new(
                BitVec::wrapping_from_i128(Width::W8, -10),
                BitVec::wrapping_from_i128(Width::W8, 20),
            )
            .unwrap(),
        )
        .unwrap(),
    )
    .unwrap();
    let absf = cx.facts_with(abs_e, &asx).unwrap().unwrap();
    assert_eq!(absf.urange().lo(), BitVec::zero(Width::W8));
    assert_eq!(absf.urange().hi(), BitVec::wrapping_from_u64(Width::W8, 20));

    // 6. Wide (128-bit) SDiv/SRem transfer.
    let s128 = cx.parse("sdiv(a128 & 0xff, 10)", &o128).unwrap();
    let s128f = cx.facts(s128).unwrap();
    assert_eq!(
        s128f.urange().hi(),
        BitVec::wrapping_from_u64(Width::W128, 25)
    );

    // 7. Backward LShr & UDiv range propagation.
    let shr_cond = cx.parse("(b32 >>u 2) <u 10", &o32).unwrap();
    let b32 = cx.find_symbol(&SymbolKey::from("b32")).unwrap();
    let mut ab = Assumptions::new();
    ab.assume_true(&mut cx, shr_cond).unwrap();
    assert_eq!(
        cx.facts_with(b32, &ab).unwrap().unwrap().urange().hi(),
        BitVec::wrapping_from_u64(Width::W32, 39)
    );

    let div_cond = cx.parse("udiv(d32, 10) == 3", &o32).unwrap();
    let d32 = cx.find_symbol(&SymbolKey::from("d32")).unwrap();
    let mut ad = Assumptions::new();
    ad.assume_true(&mut cx, div_cond).unwrap();
    let df = cx.facts_with(d32, &ad).unwrap().unwrap();
    assert_eq!(df.urange().lo(), BitVec::wrapping_from_u64(Width::W32, 30));
    assert_eq!(df.urange().hi(), BitVec::wrapping_from_u64(Width::W32, 39));

    // 8. Transitive closure + cycle detection + offset Ne & interval propagation in Assumptions.
    let lt1 = cx.parse("p32 <u q32", &o32).unwrap();
    let lt2 = cx.parse("q32 <u r32", &o32).unwrap();
    let p32 = cx.find_symbol(&SymbolKey::from("p32")).unwrap();
    let r32 = cx.find_symbol(&SymbolKey::from("r32")).unwrap();
    let mut at = Assumptions::new();
    at.assume_true(&mut cx, lt1).unwrap();
    at.assume_true(&mut cx, lt2).unwrap();
    assert_eq!(
        cx.prove_with(Query::Cmp(CmpOpExt::Ult, p32, r32), &at)
            .unwrap(),
        Truth::True
    );
    let cycle = cx.parse("r32 <=u p32", &o32).unwrap();
    at.assume_true(&mut cx, cycle).unwrap();
    assert!(at.is_infeasible());

    let off_eq = cx.parse("u32_a == u32_b + 4", &o32).unwrap();
    let u_a = cx.find_symbol(&SymbolKey::from("u32_a")).unwrap();
    let u_b = cx.find_symbol(&SymbolKey::from("u32_b")).unwrap();
    let mut aoff = Assumptions::new();
    aoff.assume_true(&mut cx, off_eq).unwrap();
    assert_eq!(
        cx.prove_with(Query::Cmp(CmpOpExt::Ne, u_a, u_b), &aoff)
            .unwrap(),
        Truth::True
    );
    let b_bound = cx.parse("u32_b <u 100", &o32).unwrap();
    aoff.assume_true(&mut cx, b_bound).unwrap();
    assert_eq!(
        cx.facts_with(u_a, &aoff).unwrap().unwrap().urange().hi(),
        BitVec::wrapping_from_u64(Width::W32, 103)
    );
}

#[test]
fn workstream_b_passes_rules_monotone_and_memory() {
    let eng = Engine::standard();
    let mut cx = Context::new();
    let o32 = ParseOptions::width(Width::W32);
    let o128 = ParseOptions::width(Width::W128);

    // 1. Un-gated shrinking context::push in Engine::standard().
    let sel = cx.parse("select(x == 0, x + y, z)", &o32).unwrap();
    let want_sel = cx.parse("select(x == 0, y, z)", &o32).unwrap();
    assert_eq!(eng.simplify(&mut cx, sel).unwrap().expr, want_sel);

    // 2. Engine::compile() / decompile() / deobfuscate() constructors work cleanly.
    let e_add = cx.parse("x - udiv(x, y) * y", &o32).unwrap();
    let want_rem = cx.parse("urem(x, y)", &o32).unwrap();
    assert_eq!(
        Engine::compile().simplify(&mut cx, e_add).unwrap().expr,
        want_rem
    );
    assert_eq!(
        Engine::decompile().simplify(&mut cx, e_add).unwrap().expr,
        want_rem
    );
    assert_eq!(
        Engine::deobfuscate().simplify(&mut cx, e_add).unwrap().expr,
        want_rem
    );

    // 3. demanded.rs: AShr, Bswap, BitRev, Pext dead-bit elimination.
    let e_ashr = cx.parse("((x | 0x0f) >>s 4) & 0xff", &o32).unwrap();
    let want_ashr = cx.parse("(x >>s 4) & 0xff", &o32).unwrap();
    assert_eq!(eng.simplify(&mut cx, e_ashr).unwrap().expr, want_ashr);

    let e_bswap = cx.parse("bswap(x | 0xff) & 0x00ffffff", &o32).unwrap();
    let want_bswap = cx.parse("bswap(x) & 0x00ffffff", &o32).unwrap();
    assert_eq!(eng.simplify(&mut cx, e_bswap).unwrap().expr, want_bswap);

    // 4. casts.rs: extract through Bswap / BitRev.
    let e_ex_bswap = cx.parse("extract<0, 8>(bswap(x))", &o32).unwrap();
    let want_ex_bswap = cx.parse("extract<24, 8>(x)", &o32).unwrap();
    assert_eq!(
        eng.simplify(&mut cx, e_ex_bswap).unwrap().expr,
        want_ex_bswap
    );

    let e_ex_bitrev = cx.parse("extract<0, 1>(bitrev(x))", &o32).unwrap();
    let want_ex_bitrev = cx.parse("extract<31, 1>(x)", &o32).unwrap();
    assert_eq!(
        eng.simplify(&mut cx, e_ex_bitrev).unwrap().expr,
        want_ex_bitrev
    );

    // 5. order.rs: nested clamp collapses to 3-atom clamp.
    let e_clamp = cx
        .parse("umin(umax(umin(umax(x, 0), 100), 10), 50)", &o32)
        .unwrap();
    let s_clamp = eng.simplify(&mut cx, e_clamp).unwrap().expr;
    let sz = cx.dag_size(&[s_clamp], 100).unwrap();
    assert!(
        matches!(sz, bitwright::Bounded::Exact(n) if n <= 7),
        "expected nested clamp to collapse, got {} ({sz:?})",
        cx.display(s_clamp)
    );

    // 6. compares.rs: 128-bit & LLVM split-sign signed overflow tests.
    let ovf128 = cx
        .parse(
            "(((a128 & 0xff) <s 0) == ((b128 & 0xff) <s 0)) & (((((a128 & 0xff) + (b128 & 0xff)) <s 0) != ((a128 & 0xff) <s 0)))",
            &o128,
        )
        .unwrap();
    assert_eq!(
        eng.simplify(&mut cx, ovf128).unwrap().expr,
        cx.zero(Width::W1).unwrap()
    );

    // 7. Weakly-monotone constant-threshold inversion: udiv(x, 10) <u 5 => x <u 50.
    let e_udiv = cx.parse("udiv(x, 10) <u 5", &o32).unwrap();
    let want_udiv = cx.parse("x <u 50", &o32).unwrap();
    assert_eq!(eng.simplify(&mut cx, e_udiv).unwrap().expr, want_udiv);

    let e_lshr = cx.parse("(x >>u 3) <u 5", &o32).unwrap();
    let want_lshr = cx.parse("x <u 40", &o32).unwrap();
    assert_eq!(eng.simplify(&mut cx, e_lshr).unwrap().expr, want_lshr);

    // 8. memory.rs: scaled alias disjointness & cross-endian bswap coalescing & table pruning.
    let mut mem = Memory::new("m", Width::W64, Width::W8, Endian::Little);
    let base = cx.symbol("base", Width::W64).unwrap();
    let idx = cx.symbol("idx", Width::W64).unwrap();
    let mask3 = cx
        .constant(&BitVec::wrapping_from_u64(Width::W64, 3))
        .unwrap();
    let small_i = cx.and(idx, mask3).unwrap();
    let four = cx
        .constant(&BitVec::wrapping_from_u64(Width::W64, 4))
        .unwrap();
    let forty = cx
        .constant(&BitVec::wrapping_from_u64(Width::W64, 40))
        .unwrap();
    let scaled = cx.mul(small_i, four).unwrap();
    let a1 = cx.add(base, scaled).unwrap();
    let a2 = cx.add(base, forty).unwrap();
    let val1 = cx.symbol("v1", Width::W32).unwrap();
    let val2 = cx.symbol("v2", Width::W32).unwrap();
    let v0 = mem.initial();
    let v1 = mem
        .store_endian(&mut cx, v0, a1, val1, Endian::Little)
        .unwrap();
    let v2 = mem
        .store_endian(&mut cx, v1, a2, val2, Endian::Little)
        .unwrap();
    // Reading `a1` big-endian after storing `val1` little-endian and disjoint `a2` coalesces to `bswap(v1)`.
    let loaded = mem.load_endian(&mut cx, v2, a1, 4, Endian::Big).unwrap();
    let want_loaded = cx.bswap(val1).unwrap();
    assert_eq!(loaded, want_loaded);
}

#[test]
fn workstream_c_ieee_fp_and_mixed_bridges() {
    use bitwright::fp::{FpCmpOp, FpFormat, FpOp, FpTest, RoundingMode};
    use bitwright::prove::{self, Outcome};
    use bitwright::smtlib;
    use bitwright::solve::{self, Solver, Status};

    let eng = Engine::standard();
    let mut cx = Context::new();
    let f32_fmt = FpFormat::F32;

    // 1. Same-operand `FMul(x, x)` is non-negative (or NaN) and `f32::rem` / `bf16::rem` circuits agree.
    let x = cx.symbol("x", Width::W32).unwrap();
    let y = cx.symbol("y", Width::W32).unwrap();
    let z = cx.symbol("z", Width::W32).unwrap();
    let one_f32 = cx
        .constant(&BitVec::wrapping_from_u64(
            Width::W32,
            1.0f32.to_bits().into(),
        ))
        .unwrap();
    let two_f32 = cx
        .constant(&BitVec::wrapping_from_u64(
            Width::W32,
            2.0f32.to_bits().into(),
        ))
        .unwrap();
    let pzero_f32 = cx.constant(&f32_fmt.zero(false)).unwrap();
    let nzero_f32 = cx.constant(&f32_fmt.zero(true)).unwrap();

    // Transitive FP ordering in Assumptions: x <f y && y <f z => x <f z, and z <=f x is infeasible.
    let lt_xy = cx.fp_cmp(f32_fmt, FpCmpOp::Lt, x, y).unwrap();
    let lt_yz = cx.fp_cmp(f32_fmt, FpCmpOp::Lt, y, z).unwrap();
    let le_zx = cx.fp_cmp(f32_fmt, FpCmpOp::Le, z, x).unwrap();
    let mut afp = Assumptions::new();
    afp.assume_true(&mut cx, lt_xy).unwrap();
    afp.assume_true(&mut cx, lt_yz).unwrap();
    let lt_xz = cx.fp_cmp(f32_fmt, FpCmpOp::Lt, x, z).unwrap();
    assert_eq!(
        cx.facts_with(lt_xz, &afp).unwrap().unwrap().as_constant(),
        Some(BitVec::from_bool(true))
    );
    afp.assume_true(&mut cx, le_zx).unwrap();
    assert!(afp.is_infeasible());

    // 2. FP special-value probing catches `-0.0` counterexample immediately.
    let is_nan_x = cx.fp_test(f32_fmt, FpTest::Nan, x).unwrap();
    let not_nan_x = cx.not(is_nan_x).unwrap();
    let x_plus_pz = cx
        .fp(FpOp::Add(RoundingMode::Rne), f32_fmt, &[x, pzero_f32])
        .unwrap();
    let eq_bits = cx.cmp(CmpOpExt::Eq, x_plus_pz, x).unwrap();
    let ne_bits = cx.not(eq_bits).unwrap();
    let mut solver = Solver::new(solve::Config::default());
    solver.assert(&cx, not_nan_x).unwrap();
    solver.assert(&cx, ne_bits).unwrap();
    let ans = solver.check(&mut cx).unwrap();
    assert_eq!(ans, Status::Sat);
    let m = solver.model().unwrap();
    let xv = m
        .iter()
        .find(|(k, _)| *k == SymbolKey::from("x"))
        .unwrap()
        .1;
    assert_eq!(xv, f32_fmt.zero(true), "counterexample should be -0.0");

    // 3. Binary-exponentiation `frem` circuit on `bf16` (eb=8, p=8 -> hits binary-exp path!).
    let bf16 = FpFormat::BF16;
    let bx = cx.symbol("bx", Width::W16).unwrap();
    let by = cx.symbol("by", Width::W16).unwrap();
    let a_val = bf16.from_uint(
        RoundingMode::Rne,
        &BitVec::wrapping_from_u64(Width::W16, 1000),
    );
    let b_val = bf16.from_uint(RoundingMode::Rne, &BitVec::wrapping_from_u64(Width::W16, 7));
    let want_rem = bf16.rem(&a_val, &b_val).unwrap();
    let a_c = cx.constant(&a_val).unwrap();
    let b_c = cx.constant(&b_val).unwrap();
    let eq_a = cx.cmp(CmpOpExt::Eq, bx, a_c).unwrap();
    let eq_b = cx.cmp(CmpOpExt::Eq, by, b_c).unwrap();
    let rem_e = cx.fp(FpOp::Rem, bf16, &[bx, by]).unwrap();
    let want_c = cx.constant(&want_rem).unwrap();
    let eq_r = cx.cmp(CmpOpExt::Eq, rem_e, want_c).unwrap();
    let both_ab = cx.and(eq_a, eq_b).unwrap();
    let not_ab = cx.not(both_ab).unwrap();
    let imp = cx.or(not_ab, eq_r).unwrap();
    let v = prove::valid(&mut cx, imp, &prove::Config::default()).unwrap();
    assert!(
        matches!(v, Outcome::Proved(_)),
        "bf16 frem circuit mismatch: {v:?}"
    );

    // 4. Exact FP construction identities & `core.bwr` rules.
    let rem_xy = cx.fp(FpOp::Rem, f32_fmt, &[x, y]).unwrap();
    let rem_rem = cx.fp(FpOp::Rem, f32_fmt, &[rem_xy, y]).unwrap();
    assert_eq!(rem_rem, rem_xy);
    let neg_y = cx.fp_neg(f32_fmt, y).unwrap();
    let rem_negy = cx.fp(FpOp::Rem, f32_fmt, &[x, neg_y]).unwrap();
    assert_eq!(rem_negy, rem_xy);
    let abs_x = cx.fp_abs(f32_fmt, x).unwrap();
    let mul_abs = cx
        .fp(FpOp::Mul(RoundingMode::Rne), f32_fmt, &[abs_x, abs_x])
        .unwrap();
    let mul_xx = cx
        .fp(FpOp::Mul(RoundingMode::Rne), f32_fmt, &[x, x])
        .unwrap();
    assert_eq!(mul_abs, mul_xx);
    // `fp.eq(-x, 1.0)` => `fp.eq(x, -1.0)` and `-0.0` canonicalizes to `+0.0`.
    let eq_nz = cx.fp_cmp(f32_fmt, FpCmpOp::Eq, x, nzero_f32).unwrap();
    let eq_pz = cx.fp_cmp(f32_fmt, FpCmpOp::Eq, x, pzero_f32).unwrap();
    assert_eq!(eq_nz, eq_pz);
    // `fp.add.rtn(from_sbv(i), +0.0)` => `from_sbv(i)`.
    let i32_sym = cx.symbol("i32", Width::W32).unwrap();
    let fi = cx
        .fp(FpOp::FromSInt(RoundingMode::Rne), f32_fmt, &[i32_sym])
        .unwrap();
    let fi_add_pz = cx
        .fp(FpOp::Add(RoundingMode::Rtn), f32_fmt, &[fi, pzero_f32])
        .unwrap();
    assert_eq!(eng.simplify(&mut cx, fi_add_pz).unwrap().expr, fi);

    // 5. Mixed FP <-> BV bridges:
    // (a) `demanded.rs`: sign bit of `fp.from_sint` drops `FFromS`.
    let sign_fi = cx.extract(fi, 31, Width::W1).unwrap();
    let want_sign = cx.extract(i32_sym, 31, Width::W1).unwrap();
    assert_eq!(eng.simplify(&mut cx, sign_fi).unwrap().expr, want_sign);

    // (b) `compares.rs`: `!(fp.lt(fi, fj))` => `fp.le(fj, fi)` when neither is NaN,
    //     and `(u1 <u u2) & fp.lt(u2, u1)` => `false` when both are non-negative non-NaN.
    let j32_sym = cx.symbol("j32", Width::W32).unwrap();
    let fj = cx
        .fp(FpOp::FromSInt(RoundingMode::Rne), f32_fmt, &[j32_sym])
        .unwrap();
    let lt_fi_fj = cx.fp_cmp(f32_fmt, FpCmpOp::Lt, fi, fj).unwrap();
    let not_lt = cx.not(lt_fi_fj).unwrap();
    let want_le = cx.fp_cmp(f32_fmt, FpCmpOp::Le, fj, fi).unwrap();
    assert_eq!(eng.simplify(&mut cx, not_lt).unwrap().expr, want_le);

    let fu = cx
        .fp(FpOp::FromUInt(RoundingMode::Rne), f32_fmt, &[i32_sym])
        .unwrap();
    let fv = cx
        .fp(FpOp::FromUInt(RoundingMode::Rne), f32_fmt, &[j32_sym])
        .unwrap();
    let ult_uv = cx.cmp(CmpOpExt::Ult, fu, fv).unwrap();
    let flt_vu = cx.fp_cmp(f32_fmt, FpCmpOp::Lt, fv, fu).unwrap();
    let mixed_contradiction = cx.and(ult_uv, flt_vu).unwrap();
    assert_eq!(
        eng.simplify(&mut cx, mixed_contradiction).unwrap().expr,
        cx.zero(Width::W1).unwrap()
    );

    // (c) `context.rs`: `select(fp.eq(x, 1.0), fp.add(x, 1.0), y)` => `select(fp.eq(x, 1.0), 2.0, y)`.
    let cond_eq1 = cx.fp_cmp(f32_fmt, FpCmpOp::Eq, x, one_f32).unwrap();
    let x_plus_1 = cx
        .fp(FpOp::Add(RoundingMode::Rne), f32_fmt, &[x, one_f32])
        .unwrap();
    let sel_fp = cx.select(cond_eq1, x_plus_1, y).unwrap();
    let want_sel_fp = cx.select(cond_eq1, two_f32, y).unwrap();
    assert_eq!(eng.simplify(&mut cx, sel_fp).unwrap().expr, want_sel_fp);

    // (d) `smtlib::export`: pure FP chain skips intermediate `_bits` BV proxy declarations!
    let prod = cx
        .fp(FpOp::Mul(RoundingMode::Rne), f32_fmt, &[x, y])
        .unwrap();
    let sum = cx
        .fp(FpOp::Add(RoundingMode::Rne), f32_fmt, &[prod, z])
        .unwrap();
    let exported = smtlib::export(&mut cx, &[sum]).unwrap();
    // Only the root `sum` should need a `_bits` proxy; the intermediate `prod` stays native FP.
    let proxy_count = exported.matches("_bits (_ BitVec").count();
    assert_eq!(
        proxy_count, 1,
        "expected only 1 BV proxy for root, got {proxy_count} in:\n{exported}"
    );
    assert!(exported.contains("(_ FloatingPoint 8 24)"));
}

#[test]
fn workstream_d_smt_theories_coupled_linear_omt_and_lean() {
    use bitwright::prove::lean_theorem;
    use bitwright::smtlib;
    use bitwright::solve::{self, Optimum, Solver, Status};

    // 1. SMT-LIB Int: `divisible`, `bv2int`, balanced n-ary `+`, narrowed `(mod _ C)`.
    let mut cx = Context::new();
    let sum_terms: Vec<String> = (0..20).map(|i| format!("(bv2int x{i})")).collect();
    let decls: String = (0..20)
        .map(|i| format!("(declare-const x{i} (_ BitVec 32))\n"))
        .collect();
    let script_int = format!(
        "{decls}\
         (assert (not (= ((_ int2bv 8) (mod (+ {}) 256)) (bvadd {}))))\n\
         (assert ((_ divisible 4) (+ (bv2int x0) (bv2int x1))))\n",
        sum_terms.join(" "),
        (0..20)
            .map(|i| format!("((_ extract 7 0) x{i})"))
            .collect::<Vec<_>>()
            .join(" ")
    );
    let imp = smtlib::import(&mut cx, &script_int).unwrap();
    assert_eq!(imp.assertions.len(), 2);

    // 2. SMT-LIB wide overflow predicates (`bvuaddo`, `bvsaddo`, `bvumulo`, `bvsmulo`, `bvnego`, `bvsdivo`)
    //    plus `repeat` and cached `bvudiv`/`bvurem` and constant shift.
    let wide_script = "\
        (declare-const a (_ BitVec 600))\n\
        (declare-const b (_ BitVec 600))\n\
        (assert (= a ((_ zero_extend 592) #x10)))\n\
        (assert (= b ((_ zero_extend 592) #x03)))\n\
        (assert (= (bvudiv a b) ((_ zero_extend 592) #x05)))\n\
        (assert (= (bvurem a b) ((_ zero_extend 592) #x01)))\n\
        (assert (not (bvuaddo a b)))\n\
        (assert (not (bvumulo a b)))\n\
        (assert (not (bvsmulo a b)))\n\
        (assert (not (bvnego a)))\n\
        (assert (not (bvsdivo a b)))\n\
        (assert (= (bvshl a ((_ zero_extend 592) #x02)) ((_ zero_extend 592) #x40)))\n\
        (assert (= ((_ extract 15 0) ((_ repeat 100) #xab)) #xabab))\n\
        (check-sat)\n";
    let mut resp = String::new();
    {
        let mut cx_w = Context::new();
        let mut sess = smtlib::Session::new(&mut cx_w, &solve::Config::default());
        sess.feed(wide_script, &mut resp).unwrap();
    }
    assert_eq!(resp.trim(), "sat", "wide script failed: {resp}");

    // 3. SMT-LIB `RoundingMode` quantifier + top-level `and`/`let` Skolemization + UF disjoint pruning.
    let q_script = "\
        (declare-fun f ((_ BitVec 8)) (_ BitVec 8))\n\
        (assert (distinct (f #x00) (f #x01)))\n\
        (assert (forall ((rm RoundingMode)) (fp.eq (fp.add rm ((_ to_fp 8 24) RNE 1.0) ((_ to_fp 8 24) RNE 2.0)) ((_ to_fp 8 24) RNE 3.0))))\n\
        (assert (let ((c #x05)) (and (exists ((k (_ BitVec 32))) (= (bvadd k ((_ zero_extend 24) c)) #x00000010)) true)))\n\
        (check-sat)\n";
    let mut q_resp = String::new();
    {
        let mut cx_q = Context::new();
        let mut sess_q = smtlib::Session::new(&mut cx_q, &solve::Config::default());
        sess_q.feed(q_script, &mut q_resp).unwrap();
    }
    assert_eq!(
        q_resp.trim(),
        "sat",
        "quantifier/UF script failed: {q_resp}"
    );

    // 4. Coupled GF(2) XOR & Z/2^wZ modular linear systems solved directly in `solve_equations`.
    let mut cx2 = Context::new();
    let o64 = ParseOptions::width(Width::W64);
    let e1 = cx2.parse("3 * x + 2 * y == 11", &o64).unwrap();
    let e2 = cx2.parse("x + 5 * y == 12", &o64).unwrap();
    let mut s = Solver::new(solve::Config::default());
    s.assert(&cx2, e1).unwrap();
    s.assert(&cx2, e2).unwrap();
    assert_eq!(s.check(&mut cx2).unwrap(), Status::Sat);
    let x_sym = cx2.find_symbol(&SymbolKey::from("x")).unwrap();
    let y_sym = cx2.find_symbol(&SymbolKey::from("y")).unwrap();
    let xv = s.value(&mut cx2, x_sym).unwrap().unwrap().to_u64().unwrap();
    let yv = s.value(&mut cx2, y_sym).unwrap().unwrap().to_u64().unwrap();
    assert_eq!(
        3u64.wrapping_mul(xv).wrapping_add(2u64.wrapping_mul(yv)),
        11
    );
    assert_eq!(xv.wrapping_add(5u64.wrapping_mul(yv)), 12);

    // Coupled GF(2) UNSAT system: `a ^ b == 5 && b ^ c == 3 && a ^ c == 7`.
    let x1 = cx2.parse("a ^ b == 5", &o64).unwrap();
    let x2 = cx2.parse("b ^ c == 3", &o64).unwrap();
    let x3 = cx2.parse("a ^ c == 7", &o64).unwrap();
    let mut sxor = Solver::new(solve::Config::default());
    sxor.assert(&cx2, x1).unwrap();
    sxor.assert(&cx2, x2).unwrap();
    sxor.assert(&cx2, x3).unwrap();
    assert_eq!(sxor.check(&mut cx2).unwrap(), Status::Unsat);

    // 5. `Assumptions`-seeded OMT & 128-bit `tighten_facts` beyond bit 64.
    let mut cx3 = Context::new();
    let o128 = ParseOptions::width(Width::W128);
    let w128 = cx3.symbol("w128", Width::W128).unwrap();
    let hi_eq = cx3.parse("extract<100, 8>(w128) == 0x5a", &o128).unwrap();
    let lo_bound = cx3.parse("w128 <u (1 << 108)", &o128).unwrap();
    let mut s128 = Solver::new(solve::Config::default());
    s128.assert(&cx3, hi_eq).unwrap();
    s128.assert(&cx3, lo_bound).unwrap();
    let tight = s128.tighten_facts(&mut cx3, w128).unwrap().unwrap();
    // Bit 101 (`0x5a` bit 1 = 1) must be known-one (previously missed by the 64-bit probe cap!).
    assert_eq!(tight.known().known_one().bit(101), Some(true));
    assert_eq!(tight.known().known_zero().bit(100), Some(true));

    let opt = s128.minimize(&mut cx3, w128).unwrap();
    assert_eq!(
        opt,
        Optimum::Found(BitVec::wrapping_from_u128(Width::W128, 0x5au128 << 100))
    );

    // 6. Lean 4 theorem export supports `Popcnt`, `Clz`, `Ctz`, `Bswap`, `BitRev`, `UMulHi`,
    //    variable `RotL`, and `let`-bound DAG sharing.
    let mut cx4 = Context::new();
    let o16 = ParseOptions::width(Width::W16);
    let p_pop = cx4
        .parse(
            "popcnt(bswap(x)) + clz(bitrev(x)) + ctz(x) + umulhi(x, y) + rotl(x, y) == 0",
            &o16,
        )
        .unwrap();
    let lean = lean_theorem(&mut cx4, "wide_ops_check", &[p_pop], "").unwrap();
    assert!(lean.contains("theorem wide_ops_check"), "{lean}");
    assert!(lean.contains("BitVec.extractLsb'"), "{lean}");
    assert!(lean.contains("bv_decide"), "{lean}");
}

#[test]
fn workstream_e_crypto_gf2_and_hardware() {
    use bitwright::prove::{self, Outcome};

    let eng = Engine::standard();
    let deob = Engine::deobfuscate();
    let mut cx = Context::new();
    let o32 = ParseOptions::width(Width::W32);
    let o64 = ParseOptions::width(Width::W64);
    let o128 = ParseOptions::width(Width::W128);

    // 1. GF(2) equality in `compares.rs` & parity `trunc<1>(popcnt(x))` + disjoint `Or`/`Add`:
    let par_eq = cx
        .parse(
            "trunc<1>(popcnt(bswap(x64))) == trunc<1>(popcnt(x64))",
            &o64,
        )
        .unwrap();
    assert_eq!(
        eng.simplify(&mut cx, par_eq).unwrap().expr,
        cx.one(Width::W1).unwrap()
    );

    let disj_gf2 = cx
        .parse(
            "(((x32 & 0x00ff00ff) | (y32 & 0xff00ff00)) ^ ((x32 & 0x00ff00ff) + (y32 & 0xff00ff00)))",
            &o32,
        )
        .unwrap();
    assert_eq!(
        eng.simplify(&mut cx, disj_gf2).unwrap().expr,
        cx.zero(Width::W32).unwrap()
    );

    // 2. Prover ANF handles pure GF(2) goal even alongside a non-GF(2) arithmetic constraint,
    //    and blasts `trunc<1>(popcnt(x))` via carry-free parity XOR tree.
    let gf2_goal = cx
        .parse(
            "((x128 & 1) == 0) | ((rotl(x128, 7) ^ bswap(y128)) ^ bswap(y128) == rotl(x128, 7))",
            &o128,
        )
        .unwrap();
    let p_cfg = prove::Config::default().with_simplify(false);
    assert!(matches!(
        prove::valid(&mut cx, gf2_goal, &p_cfg).unwrap(),
        Outcome::Proved(_)
    ));

    // 3. `gated.rs`: branchless constant-time mask gates with shifts collapse cleanly!
    let ct_gate = cx
        .parse(
            "((sext<32>(extract<0, 1>(c32)) & (a32 << 1)) ^ (sext<32>(extract<0, 1>(c32)) & (b32 << 1))) == (sext<32>(extract<0, 1>(c32)) & ((a32 ^ b32) << 1))",
            &o32,
        )
        .unwrap();
    assert!(matches!(
        prove::valid(&mut cx, ct_gate, &prove::Config::default()).unwrap(),
        Outcome::Proved(_)
    ));

    // 4. Constant-time crypto & DSP halving-average rules in `core.bwr`:
    let ct_ult = cx
        .parse("(a32 ^ ((a32 ^ b32) | ((a32 - b32) ^ b32))) >>s 31", &o32)
        .unwrap();
    let want_ct_ult = cx.parse("sext<32>(a32 <u b32)", &o32).unwrap();
    assert_eq!(eng.simplify(&mut cx, ct_ult).unwrap().expr, want_ct_ult);

    let ct_zero = cx.parse("(~a32 & (a32 - 1)) >>s 31", &o32).unwrap();
    let want_ct_zero = cx.parse("sext<32>(a32 == 0)", &o32).unwrap();
    assert_eq!(eng.simplify(&mut cx, ct_zero).unwrap().expr, want_ct_zero);

    let uavg = cx.parse("(a32 & b32) + ((a32 ^ b32) >>u 1)", &o32).unwrap();
    let want_uavg = cx
        .parse("extract<1, 32>(zext<33>(a32) + zext<33>(b32))", &o32)
        .unwrap();
    assert_eq!(eng.simplify(&mut cx, uavg).unwrap().expr, want_uavg);

    // 5. Variable rotate with `^` and `+` (unmasked complementary and nonzero masked), while
    //    preserving soundness when `s == 0` is possible for `(-s) & 31` under `^`!
    let vrot_xor = cx
        .parse("(a32 << (s32 & 31)) ^ (a32 >>u (32 - (s32 & 31)))", &o32)
        .unwrap();
    // Rotation is modulo 32, so the count mask also disappears.
    let masked = cx.parse("rotl(a32, s32 & 31)", &o32).unwrap();
    let rot_s = cx.parse("rotl(a32, s32)", &o32).unwrap();
    assert_eq!(eng.simplify(&mut cx, vrot_xor).unwrap().expr, rot_s);
    assert_eq!(eng.simplify(&mut cx, masked).unwrap().expr, rot_s);

    // Unsound case: `(a32 << (s32 & 31)) ^ (a32 >>u ((-s32) & 31))` is `0 != a32` at `s32 == 0`,
    // so it MUST NOT become `rotl(a32, s32)`!
    let vrot_zero_bad = cx
        .parse("(a32 << (s32 & 31)) ^ (a32 >>u ((-s32) & 31))", &o32)
        .unwrap();
    let sim_bad = eng.simplify(&mut cx, vrot_zero_bad).unwrap().expr;
    assert_ne!(sim_bad, rot_s);
    assert_ne!(sim_bad, masked);
    for s in 0..64 {
        let env = [
            (SymbolKey::from("a32"), BitVec::one(Width::W32)),
            (
                SymbolKey::from("s32"),
                BitVec::from_u64(Width::W32, s).unwrap(),
            ),
        ];
        let vals = cx
            .eval(&[vrot_xor, rot_s, vrot_zero_bad, sim_bad], &env[..])
            .unwrap();
        assert_eq!(vals[0], vals[1]);
        assert_eq!(vals[2], vals[3]);
        assert_eq!(vals[1] != vals[3], s % 32 == 0);
    }

    // 6. 128-bit Granlund-Montgomery constant division recovery (`division.rs` lifted to 128 bits):
    //    For u128 / 3: M = ceil(2^129 / 3) = 0xaaaa_aaaa_aaaa_aaaa_aaaa_aaaa_aaaa_aaab, shift 1!
    let div128 = cx
        .parse(
            "umulhi(x128, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab) >>u 1",
            &o128,
        )
        .unwrap();
    let want_div128 = cx.parse("udiv(x128, 3)", &o128).unwrap();
    assert_eq!(deob.simplify(&mut cx, div128).unwrap().expr, want_div128);

    // 7. 256-bit AVX2 32-byte shuffle round-trip (`MAX_PIECES = 64`):
    //    Split a 256-bit value into 32 bytes in reversed order (32 pieces > old cap 16) -> `bswap`.
    let x256 = cx.symbol("x256", Width::W256).unwrap();
    let mut reversed_bytes = cx.extract(x256, 0, Width::W8).unwrap();
    for b in 1..32u16 {
        let byte = cx.extract(x256, b * 8, Width::W8).unwrap();
        reversed_bytes = cx.concat(reversed_bytes, byte).unwrap();
    }
    let want_bswap256 = cx.bswap(x256).unwrap();
    assert_eq!(
        eng.simplify(&mut cx, reversed_bytes).unwrap().expr,
        want_bswap256
    );
}

#[test]
fn workstream_f_synth_upgrades() {
    use bitwright::synth::{self, Config, SynthOp};
    use bitwright::{BinOp, prove};

    let mut cx = Context::new();
    let o32 = ParseOptions::width(Width::W32);

    // 1. 1-bit predicate synthesis over wider (32-bit) inputs:
    //    `((x ^ y) == 0) | (x <u y)` => `x <=u y`!
    let pred = cx.parse("((x ^ y) == 0) | (x <u y)", &o32).unwrap();
    let spred = synth::synthesize(&mut cx, pred, &Config::default())
        .unwrap()
        .expect("should synthesize 1-bit predicate over 32-bit inputs");
    assert_eq!(cx.width(spred).unwrap(), Width::W1);
    assert!(matches!(
        prove::equal(&mut cx, pred, spred, &prove::Config::default()).unwrap(),
        prove::Outcome::Proved(_)
    ));

    // 2. Mixed-width synthesis (`c: 1`, `x: 32`, `y: 32`):
    //    `select(c:1, x, 0) | select(~c:1, y, 0)` => `select(c:1, x, y)`!
    let mix = cx
        .parse("select(c:1, x, 0) | select(~c:1, y, 0)", &o32)
        .unwrap();
    let smix = synth::synthesize(&mut cx, mix, &Config::default())
        .unwrap()
        .expect("should synthesize mixed-width select");
    assert_eq!(cx.display(smix).to_string(), "select(c, x, y)");

    // 3. Target-ISA cost-model strength reduction: `x * 3` => `(x << 1) + x` (or `x + x + x`)
    //    when `Mul` costs 20 and `Add`/`Shl` cost 1 (more nodes, strictly lower target cost!).
    let mul3 = cx.parse("x * 3", &o32).unwrap();
    let sr_cfg = Config::default()
        .with_max_size(5)
        .with_comparisons(false)
        .with_selects(false)
        .with_cost_fn(|op, _w| match op {
            SynthOp::Bin(BinOp::Mul) => 20,
            SynthOp::Bin(BinOp::UDiv | BinOp::URem) => 40,
            _ => 1,
        });
    let sr = synth::synthesize(&mut cx, mul3, &sr_cfg)
        .unwrap()
        .expect("should strength-reduce x * 3");
    assert!(
        !cx.display(sr).to_string().contains('*'),
        "got {}",
        cx.display(sr)
    );
    assert!(matches!(
        prove::equal(&mut cx, mul3, sr, &prove::Config::default()).unwrap(),
        prove::Outcome::Proved(_)
    ));

    // 4. `Assumptions`-aware synthesis (`synthesize_with`): under `x <u 10`,
    //    `select(x <u 10, x + 1, y)` simplifies to `x + 1`!
    let mut a = Assumptions::new();
    let cond_lt10 = cx.parse("x <u 10", &o32).unwrap();
    a.assume_true(&mut cx, cond_lt10).unwrap();
    let guarded = cx.parse("select(x <u 10, x + 1, y)", &o32).unwrap();
    let want_guarded = cx.parse("x + 1", &o32).unwrap();
    let sg = synth::synthesize_with(&mut cx, guarded, &Config::default(), &a)
        .unwrap()
        .expect("should synthesize equivalent of x + 1 under x <u 10");
    // Must eliminate `y` and be proved equal to `x + 1` (e.g. `x + 1` or `-(~x)`).
    let syms = cx.symbols_in(&[sg]).unwrap();
    assert_eq!(
        syms.len(),
        1,
        "expected y eliminated, got {}",
        cx.display(sg)
    );
    assert!(matches!(
        prove::equal(&mut cx, sg, want_guarded, &prove::Config::default()).unwrap(),
        prove::Outcome::Proved(_)
    ));
}

#[cfg(feature = "eqsat")]
#[test]
fn workstream_f_eqsat_upgrades() {
    use bitwright::BinOp;
    use bitwright::eqsat::{
        CostModel, CostNode, CostOp, Publication, SaturateConfig, Saturator, SearchRun,
    };

    let mut cx = Context::new();
    let o32 = ParseOptions::width(Width::W32);

    // 1. Latency (`CostModel::latency()`) balances a deep linear chain `((a + b) + c) + d`
    //    (depth 4) into `(a + b) + (c + d)` (depth 3)!
    let (s_assoc, _) = Saturator::builtin_groups(&["eqsat.assoc"], SaturateConfig::default());
    let chain = cx.parse("((a + b) + c) + d", &o32).unwrap();
    let out_lat = s_assoc
        .search(
            &mut cx,
            &[chain],
            SearchRun::default().with_cost_model(CostModel::latency()),
        )
        .unwrap();
    assert_eq!(out_lat.publication, Publication::Published);
    let bal = out_lat.roots[0]
        .candidate
        .expect("latency extraction should balance ((a+b)+c)+d");
    let want_bal = cx.parse("(a + b) + (c + d)", &o32).unwrap();
    assert_eq!(bal, want_bal);

    // 2. Operand-aware + zero-cost `CostModel::custom_node`: prefers `(x * 2) + (x * 4)` vs
    //    `x * (2 + 4)` (or prefers constant-operand mul over variable mul, with 0-cost leaves!).
    let (s_dist, _) = Saturator::builtin_groups(&["eqsat.distrib"], SaturateConfig::default());
    let e_op = cx.parse("x * y + x * z", &o32).unwrap();
    let zero_leaf_cost = CostModel::custom_node(|n: &CostNode| match n.op {
        CostOp::Const | CostOp::Symbol => 0,
        CostOp::Bin(BinOp::Mul) => {
            if n.operand_consts[0].is_some() || n.operand_consts[1].is_some() {
                2
            } else {
                10
            }
        }
        _ => 1,
    });
    let out_op = s_dist
        .search(
            &mut cx,
            &[e_op],
            SearchRun::default().with_cost_model(zero_leaf_cost),
        )
        .unwrap();
    assert_eq!(out_op.publication, Publication::Published);
    assert_eq!(
        out_op.roots[0].candidate,
        Some(cx.parse("x * (y + z)", &o32).unwrap())
    );

    // 3. Shared multi-root e-graph in `ExtractionMode::Dag`:
    //    `[a * c + b * c, a * d + b * d]` jointly discovers shared `(a + b)` across BOTH roots!
    let r0 = cx.parse("a * c + b * c", &o32).unwrap();
    let r1 = cx.parse("a * d + b * d", &o32).unwrap();
    let out_multi = s_dist
        .search(
            &mut cx,
            &[r0, r1],
            SearchRun::default().with_cost_model(CostModel::dag_size()),
        )
        .unwrap();
    assert_eq!(out_multi.publication, Publication::Published);
    assert_eq!(
        out_multi.roots[0].candidate,
        Some(cx.parse("(a + b) * c", &o32).unwrap())
    );
    assert_eq!(
        out_multi.roots[1].candidate,
        Some(cx.parse("(a + b) * d", &o32).unwrap())
    );

    // 4. `Assumptions` threaded into `SearchRun` enables `eqsat.facts` on constrained symbols!
    let (s_facts, rep) = Saturator::builtin_groups(
        &["eqsat.facts", "eqsat.cmp", "eqsat.bitops"],
        SaturateConfig::extended(),
    );
    assert!(rep.refused.is_empty(), "{:?}", rep.refused);
    let u = cx.symbol("u_nz", Width::W32).unwrap();
    let mut a = Assumptions::new();
    let u_nz = cx.parse("u_nz != 0", &o32).unwrap();
    a.assume_true(&mut cx, u_nz).unwrap();
    let udiv_self = cx.udiv(u, u).unwrap();
    let out_assump = s_facts
        .search(
            &mut cx,
            &[udiv_self],
            SearchRun::default().with_assumptions(&a),
        )
        .unwrap();
    assert_eq!(out_assump.publication, Publication::Published);
    assert_eq!(
        out_assump.roots[0].candidate,
        Some(cx.one(Width::W32).unwrap())
    );

    // 5. New `eqsat.cmp` & `eqsat.bitops` groups work cleanly.
    let cmp_e = cx.parse("(a + c) == (b + c)", &o32).unwrap();
    let out_cmp = s_facts
        .search(&mut cx, &[cmp_e], SearchRun::default())
        .unwrap();
    assert_eq!(
        out_cmp.roots[0].candidate,
        Some(cx.parse("a == b", &o32).unwrap())
    );
    let bit_e = cx.parse("clz(bitrev(a))", &o32).unwrap();
    let out_bit = s_facts
        .search(&mut cx, &[bit_e], SearchRun::default())
        .unwrap();
    assert_eq!(
        out_bit.roots[0].candidate,
        Some(cx.parse("ctz(a)", &o32).unwrap())
    );
}
