//! Correctness regressions for SMT-LIB identities and floating-point bounds.
use bitwright::fp::ml::{QuantScheme, SpecialPolicy, within_rel_error};
use bitwright::fp::{FpOp, RoundingMode};
use bitwright::{Assumptions, BitVec, Context, Facts, FpFormat, Width};

#[cfg(all(feature = "smtlib", feature = "prove"))]
fn answers(script: &str) -> String {
    let mut out = String::new();
    let mut cx = Context::new();
    let summary = bitwright::smtlib::run(&mut cx, script, &Default::default(), &mut out).unwrap();
    assert_eq!(summary.errors, 0, "{out}");
    out
}

#[cfg(all(feature = "smtlib", feature = "prove"))]
#[test]
fn smt_fp_conversion_uses_mathematical_integer_bounds() {
    for (op, width, sign, mode, value, expected) in [
        ("ubv", 8, 0, "RTP", "#x04", "unsat"),
        ("ubv", 2, 0, "RTP", "#b00", "sat"),
        ("sbv", 3, 0, "RTP", "#b011", "sat"),
        ("sbv", 3, 1, "RTN", "#b100", "unsat"),
        ("sbv", 8, 1, "RTN", "#xfc", "unsat"),
        ("ubv", 8, 1, "RTN", "#x00", "sat"),
    ] {
        let q = format!(
            "(assert (distinct ((_ fp.to_{op} {width}) {mode} (fp #b{sign} #b10 #b11)) {value}))(check-sat)"
        );
        assert_eq!(answers(&q).trim(), expected, "{q}");
    }
}

#[cfg(all(feature = "smtlib", feature = "prove"))]
#[test]
fn smt_redeclared_constants_do_not_capture_live_symbols() {
    for (old, new) in [
        ("(_ BitVec 1)", "(_ BitVec 2)"),
        (
            "(Array (_ BitVec 1) (_ BitVec 1))",
            "(Array (_ BitVec 2) (_ BitVec 1))",
        ),
    ] {
        let q = format!(
            "(declare-const a!1 {new})(push 1)(declare-const a {old})(pop 1)
                        (declare-const a {new})(assert (distinct a a!1))(check-sat)"
        );
        assert_eq!(answers(&q).trim(), "sat", "{q}");
    }
}

#[cfg(all(feature = "smtlib", feature = "prove"))]
#[test]
fn smt_uninterpreted_applications_and_private_fp_choices_have_separate_identities() {
    assert_eq!(
        answers(
            "(declare-fun f ((_ BitVec 8)) (_ BitVec 8))
                        (declare-const f!1 (_ BitVec 8))
                        (assert (distinct (f #x00) f!1))(check-sat)"
        )
        .trim(),
        "sat"
    );
    assert_eq!(
        answers(
            "(declare-fun |!fp.to_ubv!rne!8.24!8| ((_ FloatingPoint 8 24)) (_ BitVec 8))
                        (assert (distinct (|!fp.to_ubv!rne!8.24!8| (_ NaN 8 24))
                                          ((_ fp.to_ubv 8) RNE (_ NaN 8 24))))(check-sat)"
        )
        .trim(),
        "sat"
    );
    // A user can spell even the usual fresh-key syntax in later declarations.
    assert_eq!(
        answers(
            "(declare-fun f ((_ BitVec 8)) (_ BitVec 8))
                        (assert (= (f #x00) #x00))(declare-const |$0| (_ BitVec 8))
                        (assert (distinct (f #x00) |$0|))(check-sat)"
        )
        .trim(),
        "sat"
    );
}

#[test]
fn finite_operands_can_round_to_either_infinity() {
    let f = FpFormat::new(2, 3).unwrap();
    for (sign, rm, raw) in [
        (false, RoundingMode::Rtp, 11),
        (true, RoundingMode::Rtn, 27),
    ] {
        let mut cx = Context::new();
        let x = cx.symbol("x", f.width()).unwrap();
        let round = cx.fp(FpOp::RoundToIntegral(rm), f, &[x]).unwrap();
        let input = BitVec::wrapping_from_u64(f.width(), raw);
        assert_eq!(f.round_to_integral(rm, &input).unwrap(), f.inf(sign));
        let mut assumptions = Assumptions::new();
        assumptions
            .assume(&mut cx, round, Facts::constant(&f.inf(sign)))
            .unwrap();
        assumptions
            .assume(&mut cx, x, Facts::constant(&input))
            .unwrap();
        assert!(!assumptions.is_infeasible());
    }
}

#[test]
fn quantization_keeps_integer_offsets_and_saturates_after_adding() {
    let f = FpFormat::F8_E4M3_IEEE;
    let w = Width::W8;
    let one = f.from_uint(RoundingMode::Rne, &BitVec::one(w));
    let mut cx = Context::new();
    for (signed, zp, input, result) in [
        (false, 17, 0, 17),
        (true, 239, 0, 239),
        (false, 250, 10, 255),
        (false, 17, -10, 7),
        (false, 17, -32, 0),
        (true, 128, 128, 0),
        (true, 127, -240, 143),
    ] {
        let q = QuantScheme::asymmetric(
            f,
            w,
            signed,
            one,
            BitVec::wrapping_from_u64(w, zp),
            RoundingMode::Rne,
        )
        .unwrap();
        let raw = f.from_sint(
            RoundingMode::Rne,
            &BitVec::wrapping_from_u64(Width::W16, input as u64),
        );
        let x = cx.constant(&raw).unwrap();
        let value = q.quantize(&mut cx, x).unwrap();
        assert_eq!(
            cx.as_const(value).unwrap(),
            Some(BitVec::wrapping_from_u64(w, result))
        );
    }
    for (signed, zp, input, result) in
        [(false, 16, 17, 1), (true, 239, 240, 1), (false, 18, 17, -1)]
    {
        let q = QuantScheme::asymmetric(
            f,
            w,
            signed,
            one,
            BitVec::wrapping_from_u64(w, zp),
            RoundingMode::Rne,
        )
        .unwrap();
        let x = cx.constant_u64(w, input).unwrap();
        let value = q.dequantize(&mut cx, x).unwrap();
        let expected = f.from_sint(
            RoundingMode::Rne,
            &BitVec::wrapping_from_u64(Width::W16, result as u64),
        );
        assert_eq!(cx.as_const(value).unwrap(), Some(expected));
    }
}

#[test]
fn quantization_at_512_bits_preserves_an_offset_and_its_neighbors() {
    let f = FpFormat::F8_E4M3_IEEE;
    let scale = f.from_uint(RoundingMode::Rne, &BitVec::one(Width::W8));
    let w = Width::new(512).unwrap();
    // Two odd neighbors of 2^511 lie many orders of magnitude outside the FP8 range.
    let mut limbs = [0; 8];
    limbs[0] = 17;
    limbs[7] = 1u64 << 63;
    let origin = BitVec::wrapping_from_limbs(w, &limbs);
    for signed in [false, true] {
        let q = QuantScheme::asymmetric(f, w, signed, scale, origin, RoundingMode::Rne).unwrap();
        let mut cx = Context::new();
        for (delta, low_limb) in [(-1, 16), (0, 17), (1, 18)] {
            let input = f.from_sint(
                RoundingMode::Rne,
                &BitVec::wrapping_from_u64(Width::W8, delta as u64),
            );
            let x = cx.constant(&input).unwrap();
            let code = q.quantize(&mut cx, x).unwrap();
            limbs[0] = low_limb;
            let expected = BitVec::wrapping_from_limbs(w, &limbs);
            assert_eq!(cx.as_const(code).unwrap(), Some(expected));
            let deq = q.dequantize(&mut cx, code).unwrap();
            assert_eq!(cx.as_const(deq).unwrap(), Some(input));
        }
    }
}

#[test]
fn binary128_relative_error_includes_exact_endpoints() {
    let f = FpFormat::F128;
    let tol = BitVec::wrapping_from_limbs(f.width(), &[0, 0x3ffe800000000000]);
    for sign in [0, 1u64 << 63] {
        let mut cx = Context::new();
        let expected = cx
            .constant(&BitVec::wrapping_from_limbs(
                f.width(),
                &[1, sign | 0x3ffe000000000000],
            ))
            .unwrap();
        for (mantissa, within) in [(0, false), (1, true), (2, true)] {
            let actual = cx
                .constant(&BitVec::wrapping_from_limbs(
                    f.width(),
                    &[mantissa, sign | 0x3ffc000000000000],
                ))
                .unwrap();
            let pred = within_rel_error(&mut cx, f, actual, expected, &tol, SpecialPolicy::Strict)
                .unwrap();
            assert_eq!(
                cx.as_const(pred).unwrap(),
                Some(BitVec::wrapping_from_u64(Width::W1, u64::from(within)))
            );
        }
    }
}

#[cfg(all(feature = "smtlib", feature = "prove"))]
#[test]
fn equivalent_fp_queries_do_not_change_the_checked_model() {
    // The first conversion is specified only by its equality to a. A new
    // solve to handle y could silently switch to a model with a and b swapped.
    let x = "((_ fp.to_ubv 8) RTZ x)";
    let y = "((_ fp.to_ubv 8) RTZ y)";
    for query in [
        format!("(get-value ({x} {y}))"),
        format!("(get-value ({x}))(get-value ({y}))(get-value ({x}))"),
    ] {
        let out = answers(&format!(
            "(set-logic ALL)
             (declare-const x (_ FloatingPoint 5 11))
             (declare-const y (_ FloatingPoint 5 11))
             (declare-const a (_ BitVec 8))
             (declare-const b (_ BitVec 8))
             (assert (fp.isNaN x)) (assert (= x y))
             (assert (distinct a b))
             (assert (bvult a #x02)) (assert (bvult b #x02))
             (assert (= {x} a))
             (check-sat)(get-model){query}(get-model)"
        ));
        let body = out.strip_prefix("sat\n(\n").expect("model");
        let (model, rest) = body.split_once("\n)\n").expect("definitions");
        let values = rest
            .strip_suffix(&format!("(\n{model}\n)\n"))
            .unwrap_or_else(|| panic!("model changed\n{out}"));
        let a = ["#x00", "#x01"]
            .into_iter()
            .find(|v| model.contains(&format!("(define-fun a () (_ BitVec 8) {v})")))
            .expect("one-bit choice");
        for term in [x, y] {
            assert!(values.contains(&format!("({term} {a})")), "{out}");
        }
    }
}

#[cfg(all(feature = "smtlib", feature = "prove"))]
#[test]
fn unspecified_fp_conversion_queries_preserve_freshness_and_scopes() {
    let x = "((_ fp.to_sbv 8) RNE x)";
    let alias = "((_ fp.to_sbv 8) RNE (_ +oo 5 11))";
    let out = answers(&format!(
        "(declare-const x (_ FloatingPoint 5 11))
         (assert (= x (_ +oo 5 11)))
         (check-sat)(get-value ({x}))(get-value ({alias}))
         (push 1)(assert (= {x} #x2a))(check-sat)(get-value ({alias}))(pop 1)
         (assert (= {alias} #x75))(check-sat)(get-value ({x}))"
    ));
    let rows: Vec<_> = out.lines().collect();
    assert_eq!(rows.len(), 7, "{out}");
    assert_eq!(rows[0], "sat");
    assert_eq!(rows[1], rows[2].replace(alias, x), "{out}");
    assert_eq!(rows[3], "sat");
    assert_eq!(rows[4], format!("(({alias} #x2a))"));
    assert_eq!(rows[5], "sat");
    assert_eq!(rows[6], format!("(({x} #x75))"));
}

#[cfg(all(feature = "smtlib", feature = "prove"))]
#[test]
fn fp_alias_and_wide_memory_reads_can_share_a_value_request() {
    let out = answers(
        "(set-logic ALL)
         (declare-const x (_ FloatingPoint 5 11))
         (declare-const y (_ FloatingPoint 5 11))
         (declare-const m (Array (_ BitVec 513) (_ BitVec 8)))
         (assert (= x y)) (assert (fp.isNaN x))
         (assert (= ((_ fp.to_ubv 8) RTZ x) #x29))
         (assert (= (select m (_ bv0 513)) #x2b))
         (check-sat)
         (get-value ((select m (_ bv0 513)) ((_ fp.to_ubv 8) RTZ y)))",
    );
    assert_eq!(
        out,
        "sat\n(((select m (_ bv0 513)) #x2b) (((_ fp.to_ubv 8) RTZ y) #x29))\n"
    );
}
