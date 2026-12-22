//! Closed product bounds and exact polynomial signs in real arithmetic.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn run(s: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn signed_products_inherit_bounds_through_affine_inequalities() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (define-fun p () Real (* x y x y x y))
        (assert (<= 0 z 1))(assert (<= 0 y z))(assert (<= (- y) x y))
        (check-sat-assuming ((> p 1)))
        (check-sat-assuming ((< p (- 1))))
        (check-sat-assuming ((= p 1) (= x 1) (= y 1) (= z 1)))
        (check-sat-assuming ((= p (- 1)) (= x (- 1)) (= y 1) (= z 1)))
        (reset-assertions)
        (assert (= y 2))(assert (= x 1))
        (check-sat-assuming ((> p 1)))")?;
    assert_eq!(out, "unsat\nunsat\nsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn mixed_degree_certificate_preserves_faces_and_guarded_exceptions() -> Result<(), Error> {
    // x*y*(1-x)*(1-y) + z*(1-z), expanded to hide its factorization.
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (declare-const b Bool)
        (define-fun p () Real (+ (* x y) (- (* x x y)) (- (* x y y))
                                  (* x x y y) z (- (* z z))))
        (define-fun box () Bool (and (<= 0 x 1) (<= 0 y 1) (<= 0 z 1)))
        (push 1)(assert box)
        (check-sat-assuming ((< p 0)))
        (check-sat-assuming ((<= p 0) (= x 1) (= z 1)))
        (check-sat-assuming ((= p (/ 5 16)) (= x (/ 1 2)) (= y x) (= z x)))
        (pop 1)
        (assert (or b box))
        (check-sat-assuming (b (= x 2) (= y (/ 1 2)) (= z 0) (< p 0)))")?;
    assert_eq!(out, "unsat\nsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn strict_polynomial_signs_keep_zero_endpoints() -> Result<(), Error> {
    // x*(1-x)^3 has zeros at both endpoints.
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)
        (assert (<= 0 x 1))
        (define-fun p () Real (+ x (* (- 3) x x) (* 3 x x x) (- (* x x x x))))
        (check-sat-assuming ((< p 0)))
        (check-sat-assuming ((<= p 0) (= x 0)))
        (check-sat-assuming ((<= p 0) (= x 1)))")?;
    assert_eq!(out, "unsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn fractional_rounding_and_overflow_cannot_discard_witnesses() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (define-fun lo () Real (- (/ 1 1048583)))
        (assert (<= lo x 0))(assert (= y (/ 1 2)))
        (check-sat-assuming ((= x lo) (< (* x y) 0)))
        (check-sat-assuming ((= x 0) (= (* x y) 0)))
        (check-sat-assuming ((= x lo) (= (* x y) (/ lo 2))))
        (reset-assertions)
        (assert (<= (- 1000000000000000000000000000) x 1000000000000000000000000000))
        (check-sat-assuming ((= (* x x) 1)))")?;
    assert_eq!(out, "sat\nsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn quadratic_coefficients_on_half_lines_distinguish_tangency() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (assert (<= x (- 1)))(assert (>= y 0))(assert (<= 0 z 1))
        (define-fun t () Real (- (- 1) x))
        (define-fun base () Real (+ (* t t) (* (- 2) t)))
        (define-fun w () Real (* (+ 1 y) (+ 1 z (- (* z z)))))
        (define-fun p () Real (* w (+ base 2)))
        (define-fun q () Real (* w (+ base 1)))
        (check-sat-assuming ((<= p 0)))
        (check-sat-assuming ((< q 0)))
        (check-sat-assuming ((<= q 0) (= x (- 2)) (= y 1) (= z (/ 1 2))))
        (check-sat-assuming ((< (* w (+ base (/ 1 2))) 0) (= x (- 2)) (= y 1) (= z (/ 1 2))))
        (check-sat-assuming ((<= (* p y) 0) (= x (- 2)) (= y 0) (= z 0)))")?;
    assert_eq!(out, "unsat\nunsat\nsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn nonnegative_slack_may_depend_on_an_earlier_product() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const d Real)
        (declare-const b Bool)
        (assert (> x 0))(assert (> y 0))
        (define-fun P () Real (* x x))
        (define-fun D () Real (+ 1 (* (- 2) d)))
        (define-fun right () Real (* x (+ x y)))
        (define-fun bound () Bool (<= D P))
        (push 1)(assert bound)
        (check-sat-assuming ((> D right)))
        (check-sat-assuming ((> (* D (+ 1 y)) (* right (+ 1 y)))))
        (check-sat-assuming ((= x 1) (= y 1) (= d 0) (= D P)))
        (pop 1)
        (assert (or b bound))
        (check-sat-assuming (b (= x 1) (= y 1) (= d (- 1)) (> D right)))")?;
    assert_eq!(out, "unsat\nunsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn asserted_slack_decides_guarded_comparisons() -> Result<(), Error> {
    // When D <= x*x, R <= -x*y and W >= 0. No guarded premise may
    // survive a pop or influence a query in which it can be bypassed.
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const d Real)
        (declare-const b Bool)
        (assert (>= x 0))(assert (>= y 0))
        (define-fun P () Real (* x x))
        (define-fun D () Real (- 1 (* 2 d)))
        (define-fun W () Real (+ x y))
        (define-fun R () Real (- D (* x W)))
        (define-fun bound () Bool (<= D P))
        (define-fun same () Bool (or (and (> W 0) (> R 0)) (and (< W 0) (< R 0))))
        (push 1)(assert bound)
        (check-sat-assuming (same))
        (check-sat-assuming ((not same) (= x 1) (= y 1) (= d 0)))
        (check-sat-assuming ((ite b same (not same)) b))
        (check-sat-assuming ((or (>= R 0) (< W 0)) (= x 1) (= y 0) (= d 0)))
        (pop 1)
        (check-sat-assuming (bound same))
        (assert (or b bound))
        (check-sat-assuming (b same (= x 1) (= y 1) (= d (- 1))))")?;
    assert_eq!(out, "unsat\nsat\nunsat\nsat\nunsat\nsat\n");
    Ok(())
}

#[test]
fn slack_retains_a_relation_after_interval_propagation() -> Result<(), Error> {
    // d >= 1 + y implies d >= 1. Keeping the relation also proves
    // d*(1+x) - (1+x+y) >= x*y.
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const d Real)
        (declare-const b Bool)
        (assert (<= 0 x 1))(assert (<= 0 y 1))
        (define-fun bound () Bool (>= d (+ 1 y)))
        (define-fun p () Real (- (* d (+ 1 x)) (+ 1 x y)))
        (push 1)(assert bound)
        (check-sat-assuming ((< p 0)))
        (check-sat-assuming ((<= p 0) (= x 0) (= y 1) (= d 2)))
        (pop 1)
        (check-sat-assuming (bound (< p 0)))
        (assert (or b bound))
        (check-sat-assuming (b (< p 0) (= x 0) (= y 1) (= d 1)))")?;
    assert_eq!(out, "unsat\nsat\nunsat\nsat\n");
    Ok(())
}

#[test]
fn positive_orders_allow_strict_slack_but_preserve_boundary_and_negative_roots() -> Result<(), Error>
{
    // When x is nonnegative, the square inequality entails x >= m.
    // The expanded p is (x - m)*(v - 3*u). Both factors may vanish.
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const u Real)(declare-const v Real)(declare-const t Real)
        (define-fun m () Real (* 2 t t))
        (define-fun p () Real (+ (* x v) (* 3 m u) (- (* m v)) (- (* 3 x u))))
        (define-fun sq () Bool (>= (* x x) (+ (* m m) (* u u))))
        (assert (>= t 0))(assert (>= u 0))(assert (>= v (* 3 u)))
        (check-sat-assuming ((>= x 0) sq (< p 0)))
        (check-sat-assuming ((>= x 0) sq (> t 0) (<= (+ p (* x t t)) 0)))
        (check-sat-assuming ((>= x 0) (= (* x x x x) (* m m m m)) (< p 0)))
        (check-sat-assuming ((>= x 0) sq (= x 0) (= u 0) (= v 1) (= t 0) (<= (+ p (* x t t)) 0)))
        (check-sat-assuming (sq (= x (- 2)) (= u 0) (= v 1) (= t 1) (< p 0)))
        (check-sat-assuming ((>= x 0) sq (= x 2) (= u 0) (= v 1) (= t 1) (<= p 0)))")?;
    assert_eq!(out, "unsat\nunsat\nunsat\nsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn inferred_product_bound_preserves_the_affine_relation() -> Result<(), Error> {
    // Substituting y = 2 + 3*z + t gives 3*x*z + (2+x)*t.
    // The product lower bound x*y >= 0 also gives y an upper
    // bound under the strict query, but loses this relation.
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const z Real)(declare-const y Real)
        (define-fun r () Real (- (+ (* x y) (* 2 y)) (+ (* 2 x) (* 6 z) 4)))
        (assert (<= 0 x 2))(assert (<= 0 z 2))
        (push 1)(assert (>= y (+ 2 (* 3 z))))
        (check-sat-assuming ((< r 0)))
        (check-sat-assuming ((<= r 0) (= x 0) (= z 1) (= y 5)))
        (check-sat-assuming ((< r 1) (= x (/ 1 4)) (= z 1) (= y 5)))
        (pop 1)
        (check-sat-assuming ((< r 0) (= x 0) (= z 1) (= y 4)))")?;
    assert_eq!(out, "unsat\nsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn propagated_finite_bounds_survive_slack_selection() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (assert (>= x 0))(assert (>= y 0))
        (push 1)(assert (<= (+ x y) 1))
        (check-sat-assuming ((> (* x x y) (* x y))))
        (check-sat-assuming ((> (* x x y) x)))
        (check-sat-assuming ((> (* x x y) y)))
        (pop 1)
        (check-sat-assuming ((> (* x x y) (* x y)) (= x 2) (= y 1)))")?;
    assert_eq!(out, "unsat\nunsat\nunsat\nsat\n");
    Ok(())
}

#[test]
fn cancel_a_free_coordinate_with_polynomial_coefficients() -> Result<(), Error> {
    // T*P+S*Q = -(S+T)*x*y. With the multiplier y in place of
    // T, y=0 allows a strict P even when Q0 is nonnegative.
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const d Real)
        (assert (>= x 0))(assert (>= y 0))
        (define-fun S () Real (+ 1 (* x x)))
        (define-fun T () Real (+ 1 (* y y)))
        (define-fun W () Real (+ 1 (* 2 x) (* (- 3) y)))
        (define-fun P () Real (- (* S d) (* S W) (* x y)))
        (define-fun Q () Real (- (* T W) (* T d) (* x y)))
        (define-fun Q0 () Real (- (* y W) (* y d) (* x y)))
        (check-sat-assuming ((>= P 0) (> Q 0)))
        (check-sat-assuming ((> P 0) (>= Q 0)))
        (check-sat-assuming ((>= P 0) (>= Q 0) (= x 0) (= y 0) (= d 1)))
        (check-sat-assuming ((> P 0) (>= Q0 0) (= x 1) (= y 0) (= d 4)))
        (check-sat-assuming ((> P 0) (>= Q0 0)))")?;
    assert_eq!(out, "unsat\nunsat\nsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn positive_slack_cannot_discard_zero_multipliers() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const d Real)
        (assert (>= x 0))(assert (>= y 0))
        (define-fun P () Real (* x x))
        (define-fun W () Real (+ 1 y))
        (define-fun R () Real (- (* W d) (* W P) (* x y)))
        (define-fun Z () Real (- (* y d) (* y P) (* x y)))
        (check-sat-assuming ((< d P) (>= R 0)))
        (check-sat-assuming ((< d P) (>= Z 0) (= y 0) (= x 0) (= d (- 1))))
        (check-sat-assuming ((<= d P) (>= R 0) (= y 0) (= x 0) (= d 0)))
        (check-sat-assuming ((<= d P) (>= R 0)))")?;
    assert_eq!(out, "unsat\nsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn irrational_square_bounds_and_one_sided_products() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const t Real)(declare-const x Real)(declare-const b Bool)
        (define-fun f () Real (* x (- (* x x) 1)))
        (push 1)(assert (>= t 0))(assert (= (* t t) 3))
        (check-sat-assuming ((<= t x) (<= f 3)))
        (check-sat-assuming ((<= x (- t)) (>= f (- 3))))
        (pop 1)
        (assert (or b (>= (* (- 2 (* 3 t)) (- 2 (* 3 t))) 2)))
        (check-sat-assuming ((not b) (>= t 1) (>= x t) (<= f 0.25)))
        (check-sat-assuming (b (= t 1) (= x 1) (<= f 0.25)))
        (check-sat-assuming ((not b) (= t 0) (= x 1) (<= f 0.25)))
        (check-sat-assuming ((not b) (= t 1.138072) (= x t) (> f 0.25)))")?;
    assert_eq!(out, "unsat\nunsat\nunsat\nsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn elevated_bernstein_coefficients_preserve_endpoints() -> Result<(), Error> {
    let out = run(
        "(set-logic QF_NRA)(declare-const x Real)(declare-const y Real)
        (define-fun p () Real (* x (- 1 x) (- 1 x)))
        (assert (<= 0 x 1))
        (check-sat-assuming ((> p 0.25)))
        (check-sat-assuming ((>= p 0.25)))
        (check-sat-assuming ((>= p (/ 4 27)) (= x (/ 1 3))))
        (check-sat-assuming ((> (* p y) (/ 1 4)) (<= 0 y 1)))
        (check-sat-assuming ((> (* p y) (/ 1 4)) (= y 2) (= x (/ 1 3))))",
    )?;
    assert_eq!(out, "unsat\nunsat\nsat\nunsat\nsat\n");
    Ok(())
}

#[test]
fn tight_polynomial_peak_requires_stationarity_and_keeps_boundary_zeros() -> Result<(), Error> {
    // p reaches exactly 4/27 at x = 1/3. Tilting p about the same
    // point leaves its value unchanged there but moves its maximum.
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const z Real)
        (define-fun p () Real (* x (- 1 x) (- 1 x)))
        (define-fun peak () Real (/ 4 27))
        (define-fun tilt () Real (* (/ 1 6) (- (/ 1 3) x)))
        (assert (<= 0 x 1))(assert (<= 0 z 1))
        (define-fun q () Real (* z (- 1 z)))
        (check-sat-assuming ((> (* p q) (/ 1 27))))
        (check-sat-assuming ((>= (* p q) (/ 1 27)) (= x (/ 1 3)) (= z (/ 1 2))))
        (check-sat-assuming ((> p peak)))
        (check-sat-assuming ((< (- (* z p)) (- peak))))
        (check-sat-assuming ((>= p peak) (= x (/ 1 3))))
        (check-sat-assuming ((> (+ p tilt) peak) (= x (/ 1 4))))
        (check-sat-assuming ((>= (* z (- p (/ 3 20))) 0) (= z 0)))")?;
    assert_eq!(out, "unsat\nsat\nunsat\nunsat\nsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn a_quadratic_extension_accepts_both_root_signs_and_included_endpoints() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const b Bool)
        (define-fun t () Real (* x x))
        (define-fun v () Real (+ 1 t))
        (define-fun f () Real (- (+ 1 (* 2 t)) (* v y)))
        (assert (and (>= x 0) (<= x 1)))
        (assert (or b (= (* y y) v)))
        (check-sat-assuming ((not b) (> x 0) (<= f 0)))
        (check-sat-assuming ((not b) (<= f 0) (= x 0) (= y 1)))
        (check-sat-assuming ((not b) (= x 0.75) (= y 1.25) (> f 0)))
        (check-sat-assuming ((not b) (= x 0.75) (= y (- 1.25)) (> f 0)))
        (check-sat-assuming (b (= x 0.75) (= y 2) (< f 0)))")?;
    assert_eq!(out, "unsat\nsat\nsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn positive_weights_preserve_a_strict_coordinate() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (declare-const u Real)(declare-const v Real)
        (declare-const p Real)(declare-const q Real)
        (declare-const a Real)(declare-const b Real)
        (assert (= a (+ (* x u) (* y p))))
        (assert (= b (+ (* x v) (* y q))))
        (assert (= a b))
        (assert (> u v))(assert (>= p q))
        (assert (> y 0))
        (check-sat-assuming ((> x 0)))
        (check-sat-assuming ((= x 0) (= p q)))
        (check-sat-assuming ((= x 0) (> p q)))")?;
    assert_eq!(out, "unsat\nsat\nunsat\n");
    Ok(())
}

#[test]
fn every_sign_branch_must_exclude_a_zero_divisor() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (declare-const w Real)(declare-const t Real)
        (assert (= t (* (- x 2) w w w)))
        (assert (= t (* (- y 2) w w w)))
        (assert (distinct x y))
        (check-sat-assuming ((or (> w 0) (< w 0))))
        (check-sat-assuming ((or (> w 0) (= w 0))))
        (get-value ((= w 0) (distinct x y) t))
        (check-sat-assuming ((< w 0)))")?;
    assert_eq!(
        out,
        "unsat\nsat\n(((= w 0) true) ((distinct x y) true) (t 0.0))\nunsat\n"
    );
    Ok(())
}

#[test]
fn a_strict_premise_requires_a_positive_multiplier() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const a Real)(declare-const b Real)
        (declare-const x Real)(declare-const y Real)
        (declare-const p Real)(declare-const q Real)
        (assert (= p (* a x)))(assert (= q (* b y)))
        (assert (>= a b))(assert (>= x y))(assert (> b 0))
        (assert (= p q))
        (check-sat-assuming ((> a b) (> y 0)))
        (check-sat-assuming ((> a b) (= y 0)))
        (check-sat-assuming ((> x y) (> y 0)))")?;
    assert_eq!(out, "unsat\nsat\nunsat\n");
    Ok(())
}

#[test]
fn shifted_bounds_restart_signs_on_both_branches() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (declare-const p Real)(declare-const q Real)
        (define-fun a () Real (+ x (* x p p) (* x q q)))
        (define-fun b () Real (+ y (* y p p) (* y q q)))
        (assert (= a b))
        (check-sat-assuming ((or (> x y) (< x y))))
        (check-sat-assuming ((or (> x y) (= x y))))
        (get-value ((= x y) (= a b)))
        (check-sat-assuming ((> x y)))")?;
    assert_eq!(out, "unsat\nsat\n(((= x y) true) ((= a b) true))\nunsat\n");
    Ok(())
}
