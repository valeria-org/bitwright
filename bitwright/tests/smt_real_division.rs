//! Exact real quotients, cancellation and the unspecified function at zero.
#![cfg(all(feature = "smtlib", feature = "prove"))]

use bitwright::{Context, Error, smtlib, solve::Config};

fn run(s: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn nested_products_and_divisions_replay_in_dependency_order() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (assert (= x 5))(assert (= y (- 1.5)))
        (assert (= (/ x y) (- (/ 10 3))))
        (assert (= (/ x y 4) (- (/ 5 6))))
        (assert (= (/ (* x y) (/ x y)) (/ 9 4)))
        (check-sat)
        (get-value ((/ x y) (/ (* x y) (/ x y)) (/ x y 4)))
        (get-value ((= (* (/ x y) y) x) (/ y x)))")?;
    assert_eq!(
        out,
        "sat\n(((/ x y) (- (/ 10.0 3.0))) ((/ (* x y) (/ x y)) (/ 9.0 4.0)) ((/ x y 4) (- (/ 5.0 6.0))))\n(((= (* (/ x y) y) x) true) ((/ y x) (- (/ 3.0 10.0))))\n"
    );
    Ok(())
}

#[test]
fn cancellation_preserves_the_exceptional_value_at_zero() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (check-sat-assuming ((not (= x 0)) (not (= (/ (* 3 x) x) 3))))
        (check-sat-assuming ((= x 0) (= (/ x x) 12)))
        (get-value ((/ x x) (/ 0 0) (/ (* 3 x) x)))
        (push)
        (assert (= y 5))
        (assert (= x 0))
        (assert (= (/ y x) 2))
        (assert (= (/ 0 x) 7))
        (check-sat)
        (get-value ((/ 5 0) (/ x x)))
        (assert (distinct (/ (+ x y) x) (/ y 0)))
        (check-sat)
        (pop)
        (check-sat-assuming ((= y 0) (= (/ 5 y) 5)))
        (get-value ((/ 5 0) (/ 5.0 0.0)))")?;
    assert_eq!(
        out,
        "unsat\nsat\n(((/ x x) 12.0) ((/ 0 0) 12.0) ((/ (* 3 x) x) 12.0))\nsat\n(((/ 5 0) 2.0) ((/ x x) 7.0))\nunsat\nsat\n(((/ 5 0) 5.0) ((/ 5.0 0.0) 5.0))\n"
    );
    Ok(())
}

#[test]
fn nonzero_denominator_can_be_solved_or_canceled_through_an_equality() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const d Real)
        (assert (= x (+ y d)))
        (push)
        (assert (distinct (/ (- x y) d) 1))
        (check-sat)
        (check-sat-assuming ((distinct d 0)))
        (pop)
        (assert (= (/ x d) 4))
        (assert (= x 6))
        (assert (distinct d 0))
        (check-sat)
        (get-value (d (/ x d)))")?;
    assert_eq!(out, "sat\nunsat\nsat\n((d (/ 3.0 2.0)) ((/ x d) 4.0))\n");
    Ok(())
}

#[test]
fn linear_rational_scaling_is_left_associative() -> Result<(), Error> {
    let out = run("(set-logic QF_LRA)
        (declare-const x Real)
        (assert (= (/ x 2 3) 2))
        (check-sat)
        (get-value (x (/ x 4 2)))")?;
    assert_eq!(out, "sat\n((x 12.0) ((/ x 4 2) (/ 3.0 2.0)))\n");
    Ok(())
}

#[test]
fn scaled_quotient_bounds_follow_the_divisor_sign_and_keep_zero_free() -> Result<(), Error> {
    let output = run("(set-logic QF_NRA)
        (declare-const x Real) (declare-const y Real)
        (define-fun q () Real (/ y x))
        (assert (= (* 5 y) (* 3 x)))
        (check-sat-assuming ((distinct x 0) (distinct q (/ 3 5))))
        (check-sat-assuming ((< x 0) (< q 0.6)))
        (check-sat-assuming ((> x 0) (> q 0.6)))
        (check-sat-assuming ((= x 0) (= q (- 7))))
        (check-sat-assuming ((= x 0) (= q 11)))
        (check-sat-assuming ((= x (- 5)) (= q 0.6)))")?;
    assert_eq!(output, "unsat\nunsat\nunsat\nsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn strict_quotient_comparisons_against_an_affine_denominator() -> Result<(), Error> {
    let output = run("(set-logic QF_NRA)
        (declare-const x Real) (declare-const y Real)
        (define-fun d () Real (+ x 2))
        (define-fun q () Real (/ (- y 1) d))
        (assert (< (* 3 (- y 1)) (* 2 d)))
        (check-sat-assuming ((> d 0) (>= q (/ 2 3))))
        (check-sat-assuming ((< d 0) (<= q (/ 2 3))))
        (check-sat-assuming ((= d 0) (= q (/ 2 3))))
        (check-sat-assuming ((= x (- 5)) (= y (- 2)) (> q (/ 2 3))))")?;
    assert_eq!(output, "unsat\nunsat\nsat\nsat\n");
    Ok(())
}
