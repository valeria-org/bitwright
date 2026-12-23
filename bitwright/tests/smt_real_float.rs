//! Mixed real literals, rounding and total integer conversions.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn answers(s: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn the_undefined_integer_branch_remains_open_across_scopes() -> Result<(), Error> {
    // 2^32 is outside the unsigned 32-bit range. Converting the highest
    // integer back to binary32 also gives 2^32 under nearest-even.
    let s = "(set-logic QF_BVFPLRA)
    (declare-const x Float32)
    (assert (= x ((_ to_fp 8 24) RNE 4294967296)))
    (define-fun i () (_ BitVec 32) ((_ fp.to_ubv 32) RTZ x))
    (define-fun a () Bool (fp.eq (fp.roundToIntegral RTZ x) ((_ to_fp_unsigned 8 24) RNE i)))
    (push 1)(assert a)(assert (= i #xffffffff))(check-sat)(pop 1)
    (push 1)(assert (not a))(assert (= i #x00000000))(check-sat)(pop 1)
    (assert a)(assert (= i #x00000000))(check-sat)";
    assert_eq!(answers(s)?, "sat\nsat\nunsat\n");
    Ok(())
}

#[test]
fn numeric_equality_distinguishes_the_rounding_modes_but_not_zero_signs() -> Result<(), Error> {
    let s = "(set-logic QF_BVFPLRA)
    (declare-const x Float32)
    (define-fun y () Float32 (fp.roundToIntegral RTZ x))
    (define-fun z () Float32 ((_ to_fp 8 24) RTP ((_ fp.to_sbv 8) RTZ x)))
    (push 1)(assert (= x ((_ to_fp 8 24) RNE (- (/ 1 4)))))
    (assert (fp.eq z y))(assert (distinct z y))(check-sat)(pop 1)
    (push 1)(assert (fp.isNaN x))(assert (fp.eq z y))(check-sat)(pop 1)
    (push 1)(assert (= x ((_ to_fp 8 24) RNE (/ 3 2))))
    (assert (not (fp.eq z (fp.roundToIntegral RNE x))))(check-sat)(pop 1)";
    assert_eq!(answers(s)?, "sat\nunsat\nsat\n");
    Ok(())
}

#[test]
fn decimal_quotients_and_exact_floating_values_survive_scopes() -> Result<(), Error> {
    let script = "(set-logic QF_FPLRA)
    (push 1)
    (assert (not (fp.eq ((_ to_fp 5 11) RNE (/ 3.0 2.0)) ((_ to_fp 5 11) RNE 1.5))))
    (check-sat)(pop 1)
    (push 1)
    (assert (not (= (fp.to_real (_ +zero 5 11)) 0.0)))
    (check-sat)(pop 1)
    (define-fun y () Real (/ (- 7.5) 5.0))
    (define-fun z () Float64 ((_ to_fp 11 53) RNE y))
    (assert (= y (fp.to_real z) (- (/ 9.0 6))))
    (assert (= (fp.to_real (_ -zero 5 11)) 0.0))
    (assert (distinct 0.0 y (- y) (/ 0.01 0.4)))
    (check-sat)
    (get-value (y (fp.to_real z) (+ y 1.5)))";
    assert_eq!(
        answers(script)?,
        concat!(
            "unsat\nunsat\nsat\n",
            "((y (- (/ 3.0 2.0))) ((fp.to_real z) (- (/ 3.0 2.0))) ((+ y 1.5) 0.0))\n",
        )
    );
    Ok(())
}

#[test]
fn rounding_is_performed_only_once_on_the_exact_ratio() -> Result<(), Error> {
    // 1 + 2^-11 is exactly midway between two half-precision values.
    let script = "(set-logic QF_FPLRA)
    (define-fun r () Real (/ (/ 2049.0 10.00) (/ 204.8 1.0)))
    (assert (= ((_ to_fp 5 11) RNE r) ((_ to_fp 5 11) #x3c00)))
    (assert (= ((_ to_fp 5 11) RNA r) ((_ to_fp 5 11) #x3c01)))
    (assert (= ((_ to_fp 5 11) RTP r) ((_ to_fp 5 11) #x3c01)))
    (assert (= ((_ to_fp 5 11) RTN r) ((_ to_fp 5 11) #x3c00)))
    (assert (= ((_ to_fp 5 11) RTZ r) ((_ to_fp 5 11) #x3c00)))
    (assert (= ((_ to_fp 5 11) RTP (- r)) ((_ to_fp 5 11) #xbc00)))
    (assert (= ((_ to_fp 5 11) RTN (- r)) ((_ to_fp 5 11) #xbc01)))
    (check-sat)
    (push 1)
    (assert (>= (fp.to_real ((_ to_fp 5 11) RNE r)) r))
    (check-sat)(pop 1)";
    assert_eq!(answers(script)?, "sat\nunsat\n");
    Ok(())
}

#[test]
fn querying_a_real_conversion_does_not_freeze_a_symbolic_operand() -> Result<(), Error> {
    let s = "(set-logic QF_FPLRA)
    (declare-const x Float32)
    (push 1)(assert (= x ((_ to_fp 8 24) #x3e000000)))(check-sat)
    (get-value ((fp.to_real x) (+ (fp.to_real x) 0.875)))
    (pop 1)
    (assert (= x ((_ to_fp 8 24) #xbf800000)))(check-sat)
    (get-value ((fp.to_real x)))";
    assert_eq!(
        answers(s)?,
        concat!(
            "sat\n(((fp.to_real x) (/ 1.0 8.0)) ((+ (fp.to_real x) 0.875) 1.0))\n",
            "sat\n(((fp.to_real x) (- 1.0)))\n",
        )
    );
    Ok(())
}

#[test]
fn symbolic_real_comparisons_restore_exact_values_and_preserve_scope() -> Result<(), Error> {
    let s = "(set-logic QF_BVFPLRA)
    (declare-const x (_ FloatingPoint 3 4))
    (define-fun y () Real (fp.to_real x))
    (push 1)
    (assert (= x (_ -zero 3 4)))
    (assert (= (fp.to_real (_ +zero 5 11)) y 0.0))
    (check-sat)
    (get-value (y (fp.to_real x)))
    (pop 1)
    (assert (fp.isNormal x))
    (assert (< 1.0 y 1.2))
    (check-sat)
    (get-value (y (fp.to_real x) (+ y 1.0)))
    (push 1)(assert (distinct 0.0 y (/ 9.0 8.0)))(check-sat)(pop 1)";
    assert_eq!(
        answers(s)?,
        concat!(
            "sat\n((y 0.0) ((fp.to_real x) 0.0))\n",
            "sat\n((y (/ 9.0 8.0)) ((fp.to_real x) (/ 9.0 8.0)) ((+ y 1.0) (/ 17.0 8.0)))\n",
            "unsat\n",
        )
    );
    Ok(())
}

#[test]
fn real_choices_for_special_values_are_total_and_congruent() -> Result<(), Error> {
    let s = "(set-logic QF_BVFPLRA)
    (define-fun n () Real (fp.to_real (_ NaN 3 4)))
    (define-fun p () Real (fp.to_real (_ +oo 3 4)))
    (define-fun m () Real (fp.to_real (_ -oo 3 4)))
    (assert (= n (/ 1.0 3.0)))
    (assert (= p (- 4.5)))
    (assert (< p n m))
    (assert (= m 0.5))
    (assert (distinct n m p))
    (check-sat)
    (get-value (p n m (= (* n 3.0) 1.0)))
    (push 1)(assert (distinct n (fp.to_real (fp #b1 #b111 #b101))))
    (check-sat)(pop 1)
    (push 1)(assert (= (fp.to_real (_ NaN 4 3)) p))(check-sat)(pop 1)
    (check-sat)
    (get-value (n (fp.to_real (fp #b0 #b111 #b001))))";
    assert_eq!(
        answers(s)?,
        concat!(
            "sat\n((p (- (/ 9.0 2.0))) (n (/ 1.0 3.0)) (m (/ 1.0 2.0)) ((= (* n 3.0) 1.0) true))\n",
            "unsat\nsat\nsat\n",
            "((n (/ 1.0 3.0)) ((fp.to_real (fp #b0 #b111 #b001)) (/ 1.0 3.0)))\n"
        )
    );
    Ok(())
}

#[test]
fn conditional_projections_respect_cross_format_comparisons_and_inline_names() -> Result<(), Error>
{
    let s = "(set-logic QF_BVFPLRA)
    (declare-const a Float16)
    (declare-const b Float32)
    (declare-const k Bool)
    (define-fun u () Real (ite k (fp.to_real a) (fp.to_real b)))
    (assert (= a ((_ to_fp 5 11) RNE (- 1.5))))
    (assert (= b ((_ to_fp 8 24) RNE 2.0)))
    (assert (<= (fp.to_real a) (fp.to_real b)))
    (push 1)(assert k)(check-sat)
    (get-value (u (! (fp.to_real a) :named x)))
    (assert (> x u))(check-sat)(pop 1)
    (assert (>= u 2.0))(check-sat)(get-value (u k))";
    assert_eq!(
        answers(s)?,
        concat!(
            "sat\n((u (- (/ 3.0 2.0))) ((! (fp.to_real a) :named x) (- (/ 3.0 2.0))))\n",
            "unsat\nsat\n((u 2.0) (k false))\n"
        )
    );
    Ok(())
}

#[test]
fn the_smallest_double_accepts_a_full_denominator_without_a_decimal_point() -> Result<(), Error> {
    // 2^1074 is too large for a signed word but fits the real reader.
    let denominator = concat!(
        "2024022533073106183524953467189173070495566497641421183569013580274303395679",
        "9534689196038370143712449518707786431681191138980873738579347686701339994073",
        "8509921517424276566361364466907742093216341239767678472745068562007483424692",
        "6986181033556491595563408100565123587695523334146152305025321863275086460062",
        "63307707741093494784",
    );
    let script = format!(
        "(set-logic QF_BVFPLRA)
    (declare-const x Float64)
    (assert (= x ((_ to_fp 11 53) #x0000000000000001)))
    (assert (= (fp.to_real x) (/ 1 {denominator})))
    (check-sat)
    (get-value ((= (fp.to_real x) (/ 1 {denominator}))))
    (assert (< (fp.to_real x) (/ 1 {denominator})))
    (check-sat)"
    );
    assert_eq!(
        answers(&script)?,
        format!("sat\n(((= (fp.to_real x) (/ 1 {denominator})) true))\nunsat\n")
    );
    Ok(())
}

#[test]
fn projected_limits_round_outward_at_signed_underflow_and_overflow() -> Result<(), Error> {
    let script = "(set-logic QF_BVFPLRA)
    (declare-const x Float16)
    (define-fun y () Real (fp.to_real x))
    (define-fun tiny () Real (/ 1.0 33554432.0))
    (assert (fp.isZero x))
    (assert (and (< y tiny) (<= y tiny) (> y (- tiny)) (>= y (- tiny))
    (distinct y tiny) (distinct (- tiny) y) (= 0.0 y) (<= 0.0 y) (>= y 0.0)))
    (check-sat)
    (push 1)(assert (or (< tiny y) (>= (- tiny) y) (> y 0.0) (distinct 0.0 y)))
    (check-sat)(pop 1)
    (reset-assertions)
    (declare-const f Float16)
    (define-fun r () Real (fp.to_real f))
    (assert (or (= f ((_ to_fp 5 11) #x7bff)) (= f ((_ to_fp 5 11) #xfbff))))
    (assert (and (< (- 65505.0) r) (<= r 65505.0) (> 65505.0 r) (>= r (- 65505.0))))
    (check-sat)
    (assert (or (<= 65505.0 r) (= r 65505.0) (= (- 65505.0) r) (> (- 65505.0) r)))
    (check-sat)";
    assert_eq!(
        answers(script)?,
        concat!("sat\n", "unsat\n", "sat\n", "unsat\n",)
    );
    Ok(())
}

#[test]
fn a_named_infinity_can_have_a_new_real_value_after_pop() -> Result<(), Error> {
    let script = "(set-logic QF_BVFPLRA)
    (declare-const x Float16)
    (declare-const k Bool)
    (assert (= x (_ -oo 5 11)))
    (check-sat)
    (get-value ((= (! (fp.to_real x) :named v) (fp.to_real (_ -oo 5 11)))))
    (push 1)
    (assert (= v (- (/ 1.0 3.0))))
    (assert k)
    (assert (= (ite k v 0.0) (fp.to_real (_ -oo 5 11))))
    (check-sat)
    (get-value (v (= (* v 3.0) (- 1.0))))
    (pop 1)
    (assert (= v (/ 3.0 7.0)))
    (assert (not k))
    (check-sat)
    (get-value (v (fp.to_real x) (ite k 0.0 v)))
    (push 1)
    (assert (< (fp.to_real (_ -oo 5 11)) v))
    (check-sat)(pop 1)
    (check-sat)(get-value (v))";
    assert_eq!(
        answers(script)?,
        concat!(
            "sat\n",
            "(((= (! (fp.to_real x) :named v) (fp.to_real (_ -oo 5 11))) true))\n",
            "sat\n",
            "((v (- (/ 1.0 3.0))) ((= (* v 3.0) (- 1.0)) true))\n",
            "sat\n",
            "((v (/ 3.0 7.0)) ((fp.to_real x) (/ 3.0 7.0)) ((ite k 0.0 v) (/ 3.0 7.0)))\n",
            "unsat\n",
            "sat\n",
            "((v (/ 3.0 7.0)))\n",
        )
    );
    Ok(())
}
