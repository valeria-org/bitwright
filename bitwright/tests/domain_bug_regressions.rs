//! Regression tests for bugs B1–B14 across lifting, LLVM/Alive2 verification,
//! SMT-LIB (QF_BVFP / QF_ABV), `Assumptions`, `cases`, `eqsat`, `functional_def`,
//! bitwise rotation, and nested unexpanded `ExtOp` refinement.

#![cfg(all(
    feature = "prove",
    feature = "smtlib",
    feature = "eqsat",
    feature = "mba"
))]

use bitwright::cases;
use bitwright::engine::Engine;
use bitwright::eqsat::{self, SaturateConfig};
use bitwright::lift;
use bitwright::smtlib;
use bitwright::solve::{Config as SolveConfig, Solver};
use bitwright::transform::{self, Verdict};
use bitwright::{Assumptions, BitVec, Context, ParseOptions, SymbolKey, Width};

#[test]
fn b1_lift_llvm_predicates_diamond_cfg_stores_and_loads() {
    let ir = "
define i32 @f(i1 %c, ptr %p, i32 %x, i32 %y) {
entry:
  br i1 %c, label %then, label %else
then:
  store i32 %x, ptr %p
  br label %merge
else:
  store i32 %y, ptr %p
  br label %merge
merge:
  %r = load i32, ptr %p
  ret i32 %r
}
";
    let mut cx = Context::new();
    let blk = lift::llvm(&mut cx, ir, None).unwrap();
    let ret = blk
        .outputs
        .iter()
        .find(|(k, _)| k == "ret")
        .expect("function returns i32")
        .1;
    let eval_at = |cx: &mut Context, c: bool, x: u64, y: u64| -> u64 {
        let env = [
            (SymbolKey::from("c"), BitVec::from_bool(c)),
            (
                SymbolKey::from("p"),
                BitVec::wrapping_from_u64(Width::W64, 0x1000),
            ),
            (
                SymbolKey::from("x"),
                BitVec::wrapping_from_u64(Width::W32, x),
            ),
            (
                SymbolKey::from("y"),
                BitVec::wrapping_from_u64(Width::W32, y),
            ),
        ];
        cx.eval(&[ret], &env[..]).unwrap()[0].to_u64().unwrap()
    };
    assert_eq!(
        eval_at(&mut cx, true, 0x1111_2222, 0x3333_4444),
        0x1111_2222
    );
    assert_eq!(
        eval_at(&mut cx, false, 0x1111_2222, 0x3333_4444),
        0x3333_4444
    );
}

#[test]
fn b2_b3_lift_vex_hlto_width_and_mixed_endian_memory() {
    let ir = "
IRSB {
   t0:Ity_I32   t1:Ity_I64   t2:Ity_I32
   t0 = GET:I32(eax)
   t1 = 32HLto64(t0,0x1)
   PUT(rax) = t1
   STle(0x1000) = 0x12345678:I32
   t2 = LDbe:I32(0x1000)
   PUT(ebx) = t2
   NEXT: PUT(rip) = 0x401000; Ijk_Ret
}
";
    let mut cx = Context::new();
    let blk = lift::vex(&mut cx, ir).unwrap();
    let rax = blk
        .outputs
        .iter()
        .find(|(k, _)| k == "rax")
        .expect("rax written")
        .1;
    let rbx = blk
        .outputs
        .iter()
        .find(|(k, _)| k == "rbx")
        .expect("rbx/ebx written")
        .1;
    let env = [
        (
            SymbolKey::from("rax"),
            BitVec::wrapping_from_u64(Width::W64, 0xabcd_ef01),
        ),
        (
            SymbolKey::from("rbx"),
            BitVec::wrapping_from_u64(Width::W64, 0),
        ),
    ];
    let vals = cx.eval(&[rax, rbx], &env[..]).unwrap();
    assert_eq!(vals[0].to_u64(), Some(0xabcd_ef01_0000_0001));
    assert_eq!(vals[1].to_u64().unwrap() & 0xffff_ffff, 0x7856_3412);
}

#[test]
fn b4_b5_b6_transform_negated_pre_undef_refinement_and_minnum_zeros() {
    let cfg = transform::Config::default();

    // B4: `!isConstant(%x)` must not collapse to `false` and make an invalid transform Valid.
    let neg_pre = "
Pre: !isConstant(%x)
%r = add i8 %x, 1
  =>
%r = %x
";
    let ts = transform::parse_transforms(neg_pre).unwrap();
    let rep = transform::verify(&ts[0], &cfg);
    assert!(
        matches!(rep.verdict(), Verdict::Invalid(_)),
        "expected Invalid, got {rep}"
    );

    // B5: `undef` and `freeze(poison)` refine any non-poison value at wide widths.
    for (src_fn, tgt_fn) in [
        (
            "define i32 @f(i32 noundef %x) {\n  ret i32 undef\n}",
            "define i32 @f(i32 noundef %x) {\n  ret i32 %x\n}",
        ),
        (
            "define i32 @f(i32 noundef %x) {\n  %p = add nuw i32 255, 4294967295\n  %r = freeze i32 %p\n  ret i32 %r\n}",
            "define i32 @f(i32 noundef %x) {\n  ret i32 %x\n}",
        ),
        (
            "define i32 @f(i32 noundef %x) {\n  %r = and i32 undef, %x\n  ret i32 %r\n}",
            "define i32 @f(i32 noundef %x) {\n  ret i32 %x\n}",
        ),
    ] {
        let reps = transform::validate(src_fn, Some(tgt_fn), &cfg).unwrap();
        assert_eq!(reps.len(), 1);
        let rep = &reps[0];
        assert!(
            matches!(rep.verdict(), Verdict::Valid),
            "expected Valid for:\n{src_fn}\n=>\n{tgt_fn}\ngot: {rep}"
        );
    }

    // B6: `llvm.minnum(-0.0, +0.0)` allows returning +0.0, whereas `llvm.minimum` requires -0.0.
    let minnum_ok = "
%r = call half @llvm.minnum.f16(half -0.0, half 0.0)
  =>
%r = 0.0
";
    let ts = transform::parse_transforms(minnum_ok).unwrap();
    let rep = transform::verify(&ts[0], &cfg);
    assert!(
        matches!(rep.verdict(), Verdict::Valid),
        "expected Valid for minnum(-0, +0) => +0, got {rep}"
    );

    let minimum_bad = "
%r = call half @llvm.minimum.f16(half -0.0, half 0.0)
  =>
%r = 0.0
";
    let ts = transform::parse_transforms(minimum_bad).unwrap();
    let rep = transform::verify(&ts[0], &cfg);
    assert!(
        matches!(rep.verdict(), Verdict::Invalid(_)),
        "expected Invalid for minimum(-0, +0) => +0, got {rep}"
    );
}

#[test]
fn b7_smtlib_fp_to_ubv_congruence_overflow_ieee_bv_nan_and_reserved() {
    let cfg = SolveConfig::default();

    // B7a: `fp.to_ubv` must be functionally congruent on NaN / out-of-range inputs.
    let mut out = String::new();
    smtlib::run(
        &mut Context::new(),
        "(set-logic QF_BVFP)
         (declare-const x Float32)
         (declare-const y Float32)
         (assert (= x y))
         (assert (fp.isNaN x))
         (assert (distinct ((_ fp.to_ubv 32) RNE x) ((_ fp.to_ubv 32) RNE y)))
         (check-sat)",
        &cfg,
        &mut out,
    )
    .unwrap();
    assert_eq!(out, "unsat\n");

    // B7b: `fp.to_ubv` when rounding overflows format to +inf (fp<2,3> max=3.5, RTP(3.5)=+inf)
    // is unspecified and may take distinct bit-vector values.
    let mut out = String::new();
    smtlib::run(
        &mut Context::new(),
        "(set-logic QF_BVFP)
         (define-fun max_f () (_ FloatingPoint 2 3) (fp #b0 #b10 #b11))
         (push)
         (assert (= ((_ fp.to_ubv 2) RTP max_f) #b00))
         (check-sat)
         (pop)
         (push)
         (assert (= ((_ fp.to_ubv 2) RTP max_f) #b11))
         (check-sat)
         (pop)",
        &cfg,
        &mut out,
    )
    .unwrap();
    assert_eq!(out, "sat\nsat\n");

    // B7c: `fp.to_ieee_bv` on NaN in session mode allows any NaN bit-pattern (and rejects non-NaN).
    let mut out = String::new();
    smtlib::run(
        &mut Context::new(),
        "(set-logic QF_BVFP)
         (declare-const x Float32)
         (assert (fp.isNaN x))
         (push)
         (assert (= (fp.to_ieee_bv x) #x7fc00001))
         (check-sat)
         (pop)
         (push)
         (assert (= (fp.to_ieee_bv x) #x3f800000))
         (check-sat)
         (pop)",
        &cfg,
        &mut out,
    )
    .unwrap();
    assert_eq!(out, "sat\nunsat\n");

    // B7d: FloatingPoint theory names must be mangled when exported as user symbols.
    let mut cx = Context::new();
    let rne_sym = cx.symbol("RNE", Width::W8).unwrap();
    let eq = cx.eq(rne_sym, rne_sym).unwrap();
    let exported = smtlib::export(&mut cx, &[eq]).unwrap();
    assert!(
        !exported.contains("(declare-const |RNE| ") && !exported.contains("(declare-const RNE "),
        "RNE should be mangled away from reserved FP keyword:\n{exported}"
    );
}

#[test]
fn b8_smtlib_array_model_cycle_and_push_pop_memory_rollback() {
    let cfg = SolveConfig::default();

    // B8a: Mutual equality `a == b` with `b == (const #x42)` must emit default `#x42`, not `#x00`.
    let mut out = String::new();
    smtlib::run(
        &mut Context::new(),
        "(set-logic QF_ABV)
         (declare-const a (Array (_ BitVec 8) (_ BitVec 8)))
         (declare-const b (Array (_ BitVec 8) (_ BitVec 8)))
         (assert (= a b))
         (assert (= b ((as const (Array (_ BitVec 8) (_ BitVec 8))) #x42)))
         (check-sat)
         (get-model)",
        &cfg,
        &mut out,
    )
    .unwrap();
    assert!(out.starts_with("sat\n"), "{out}");
    assert!(
        out.contains("((as const (Array (_ BitVec 8) (_ BitVec 8))) #x42)"),
        "array model should carry #x42 default:\n{out}"
    );
    assert!(
        !out.contains("((as const (Array (_ BitVec 8) (_ BitVec 8))) #x00)"),
        "array model must not fall back to #x00:\n{out}"
    );

    // B8b: Popped reads on an outer-scope array must not leak into subsequent models.
    let mut out = String::new();
    smtlib::run(
        &mut Context::new(),
        "(set-logic QF_ABV)
         (declare-const a (Array (_ BitVec 8) (_ BitVec 8)))
         (push)
         (assert (= (select a #x01) #x55))
         (check-sat)
         (pop)
         (assert (= (select a #x02) #x77))
         (check-sat)
         (get-model)",
        &cfg,
        &mut out,
    )
    .unwrap();
    assert!(out.starts_with("sat\nsat\n"), "{out}");
    assert!(
        !out.contains("#x55"),
        "popped read #x55 leaked into post-pop model:\n{out}"
    );
    assert!(out.contains("#x77"), "{out}");
}

#[test]
fn b9_assumptions_merge_preserves_offset_relations() {
    let mut cx = Context::new();
    let o = ParseOptions::width(Width::W32);
    // Create `a` BEFORE `b` so `id(a) < id(b)` and `merge(a, b)` moves `b` into `a`.
    let a = cx.symbol("a", Width::W32).unwrap();
    let b = cx.symbol("b", Width::W32).unwrap();
    let c = cx.symbol("c", Width::W32).unwrap();
    let four = cx.constant_u64(Width::W32, 4).unwrap();
    let c_plus_4 = cx.add(c, four).unwrap();
    let b_eq_c4 = cx.eq(b, c_plus_4).unwrap();
    let a_eq_b = cx.eq(a, b).unwrap();
    let a_eq_c = cx.eq(a, c).unwrap();
    let _ = o;

    let mut assump = Assumptions::new();
    assump.assume_true(&mut cx, b_eq_c4).unwrap();
    assump.assume_true(&mut cx, a_eq_b).unwrap();
    assump.assume_true(&mut cx, a_eq_c).unwrap();
    assert!(
        assump.is_infeasible(),
        "b == c + 4 && a == b && a == c must be detected as infeasible"
    );
}

#[test]
fn b10_cases_collapses_identical_non_constant_branches() {
    let mut cx = Context::new();
    let o = ParseOptions::width(Width::W32);
    let e = cx
        .parse(
            "select(c:1, x ^ y, x | y) + select(c:1, 2 * (x & y), x & y)",
            &o,
        )
        .unwrap();
    let eng = Engine::standard();
    let tree = cases::decompose(&mut cx, &eng, e, None, &cases::Config::default()).unwrap();
    let cases::Case::Leaf(leaf) = tree.cases else {
        panic!("expected Case::Leaf(x + y), got split: {:?}", tree.cases);
    };
    let expected = cx.parse("x + y", &o).unwrap();
    assert_eq!(leaf, expected);
}

#[test]
fn b11_eqsat_umulhi_is_commutative() {
    let mut cx = Context::new();
    let o = ParseOptions::width(Width::W16);
    let e = cx.parse("umulhi(a, b) ^ umulhi(b, a)", &o).unwrap();
    let (searcher, _) = eqsat::Saturator::builtin(SaturateConfig::extended());
    let res = searcher
        .search(&mut cx, &[e], eqsat::SearchRun::default())
        .unwrap();
    let out = res.roots[0].candidate.unwrap_or(res.roots[0].input);
    assert_eq!(
        cx.as_const(out).unwrap(),
        Some(BitVec::zero(Width::W16)),
        "umulhi(a, b) ^ umulhi(b, a) should fold to 0 in eqsat, got {}",
        cx.display(out)
    );
}

#[test]
fn b12_functional_def_wide_gf2_and_upper_input_bits() {
    // B12a: Recover upper bits of a wider input in multi-input observational synthesis.
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W32).unwrap();
    let k = cx.symbol("k", Width::W8).unwrap();
    let y = cx.symbol("y", Width::W8).unwrap();
    let x_hi = cx.extract(x, 16, Width::W8).unwrap();
    let expected = cx.xor(x_hi, k).unwrap();
    let eq = cx.eq(y, expected).unwrap();
    let mut s = Solver::default();
    s.assert(&cx, eq).unwrap();
    let def = s
        .functional_def(&mut cx, y, &[x, k])
        .unwrap()
        .expect("should recover (extract<16,8>(x) ^ k)");
    assert_eq!(cx.width(def).unwrap(), Width::W8);

    // B12b: Recover a 72-bit GF(2) affine map (`total_in_bits > 64`).
    let mut cx2 = Context::new();
    let w72 = Width::new(72).unwrap();
    let a = cx2.symbol("a", w72).unwrap();
    let b = cx2.symbol("b", w72).unwrap();
    let one = cx2.constant_u64(w72, 1).unwrap();
    let sh = cx2.lshr(a, one).unwrap();
    let c = cx2.constant_u64(w72, 0x55).unwrap();
    let rhs = cx2.xor(a, sh).unwrap();
    let rhs = cx2.xor(rhs, c).unwrap();
    // Hide the direct syntactic equation behind a non-isolated comparison so Tier B.1 runs.
    let zero = cx2.zero(w72).unwrap();
    let diff = cx2.xor(b, rhs).unwrap();
    let pred = cx2.eq(diff, zero).unwrap();
    let mut s2 = Solver::default();
    s2.assert(&cx2, pred).unwrap();
    let def2 = s2
        .functional_def(&mut cx2, b, &[a])
        .unwrap()
        .expect("should recover 72-bit GF(2) affine map");
    assert_eq!(cx2.width(def2).unwrap(), w72);
}

#[test]
fn b13_bitwise_rotation_xor_must_not_fold_when_zero_shift_possible() {
    use bitwright::engine::Engine;
    use bitwright::text::ParseOptions;

    let mut cx = Context::new();
    let o32 = ParseOptions::width(Width::W32);
    // At `s == 0`, `(x << (s & 31)) ^ (x >>u ((-s) & 31))` evaluates to `x ^ x == 0`, NOT `x`.
    let e = cx
        .parse("(x << (s & 31)) ^ (x >>u ((-s) & 31))", &o32)
        .unwrap();
    let simplified = Engine::standard().simplify(&mut cx, e).unwrap().expr;
    let model = [
        (
            bitwright::SymbolKey::from("x"),
            bitwright::BitVec::wrapping_from_u64(Width::W32, 0x1234_5678),
        ),
        (
            bitwright::SymbolKey::from("s"),
            bitwright::BitVec::zero(Width::W32),
        ),
    ];
    let vals = cx.eval(&[e, simplified], &model[..]).unwrap();
    assert_eq!(vals[0], bitwright::BitVec::zero(Width::W32));
    assert_eq!(
        vals[1],
        vals[0],
        "simplifier miscompiled xor-rotate at s=0: {} -> {}",
        cx.display(e),
        cx.display(simplified)
    );
}

#[test]
fn b14_nested_unexpanded_ext_refinement_is_sound() {
    use std::sync::Arc;

    use bitwright::ext::{ExtOp, ExtSig, Invertible, Registry};
    use bitwright::prove::{Incremental, IncrementalAnswer, Limits};
    use bitwright::{BinOp, ContextConfig, KnownBits};

    struct Permute;
    impl ExtOp for Permute {
        fn name(&self) -> &str {
            "reg.perm"
        }
        fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
            match args {
                [k, x] if k == x => Ok(ExtSig::new(&[("y", *x)])),
                _ => Err("expected (k, x)".into()),
            }
        }
        fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
            let w = args[0].width();
            let xk = BitVec::apply_bin(BinOp::Xor, &args[1], &args[0]).unwrap();
            let c = BitVec::wrapping_from_u64(w, 5);
            out[0] = BitVec::apply_bin(BinOp::RotL, &xk, &c).unwrap();
        }
        fn invertible(&self, output: u8, arg: u8, _args: &[KnownBits]) -> Invertible {
            if output == 0 && arg == 1 {
                Invertible::Bijective
            } else {
                Invertible::No
            }
        }
        fn invert(&self, output: u8, arg: u8, args: &[BitVec], value: &BitVec) -> Option<BitVec> {
            if output != 0 || arg != 1 {
                return None;
            }
            let w = value.width();
            let c = BitVec::wrapping_from_u64(w, 5);
            let rot = BitVec::apply_bin(BinOp::RotR, value, &c).ok()?;
            BitVec::apply_bin(BinOp::Xor, &rot, &args[0]).ok()
        }
    }

    let reg = Arc::new(Registry::builder().register(Permute).unwrap().build());
    let mut cx = Context::with_registry(ContextConfig::default(), reg);
    let o64 = ParseOptions::width(Width::W64);
    let eq = cx
        .parse("@reg.perm(k1, @reg.perm(k2, secret) + 9) == target", &o64)
        .unwrap();
    let p_k1 = cx.parse("k1 == 0x1122334455667788", &o64).unwrap();
    let p_k2 = cx.parse("k2 == 0x99aabbccddeeff00", &o64).unwrap();
    let p_t = cx.parse("target == 0xfeedfacecafebabe", &o64).unwrap();

    // Direct `Incremental` must solve nested unexpanded `ExtOp`s without emitting unsound
    // forward clauses that yield false `Unsat`.
    let mut inc = Incremental::new(1 << 16);
    let IncrementalAnswer::Sat(model) = inc
        .solve(&mut cx, &[eq, p_k1, p_k2, p_t], Limits::conflicts(50_000))
        .unwrap()
    else {
        panic!("expected Sat for nested unexpanded ExtOp in Incremental");
    };
    assert_eq!(
        cx.eval(&[eq, p_k1, p_k2, p_t], &model[..]).unwrap(),
        [
            BitVec::from_bool(true),
            BitVec::from_bool(true),
            BitVec::from_bool(true),
            BitVec::from_bool(true),
        ]
    );
}
