//! Exact signs and sparse consequences of quadratic inequalities.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn run(s: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn closed_facets_exclude_neither_the_origin_nor_boundary_zeros() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (assert (<= (- z) x z))(assert (<= (- z) y z))
        (define-fun q () Real (- (* 3 z z) (* x x) (* y y)))
        (check-sat-assuming ((> z 0) (= q 0)))
        (check-sat-assuming ((= q 0)))
        (get-value ((= z 0)))
        (check-sat-assuming ((> z 0) (= (+ (* x x) (* y y)) 0)))
        (check-sat-assuming ((> z 0) (= q (* z z))))
        (check-sat-assuming ((> z 0) (= y 0) (= q (* z z))))
        (check-sat-assuming ((> z 0) (= (- q) 0)))")?;
    assert_eq!(
        out,
        "unsat\nsat\n(((= z 0) true))\nsat\nsat\nunsat\nunsat\n"
    );
    Ok(())
}

#[test]
fn rank_deficiency_leaves_the_unbounded_axis_free() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (assert (<= (- z) x z))(assert (> z 0))
        (assert (= (+ (* z z) (* x x)) (* y y)))
        (check-sat)
        (check-sat-assuming ((= z 1) (= x 0) (= y 1)))
        (push 1)(assert (<= y 0))(assert (>= y 0))
        (check-sat)(pop 1)
        (check-sat-assuming ((= y z)))")?;
    assert_eq!(out, "sat\nsat\nunsat\nsat\n");
    Ok(())
}

#[test]
fn a_mandatory_sign_selects_the_correct_square_root() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (declare-const d Real)(assert (= (* d d) 2))
        (assert (<= (- z) x z))(assert (<= (- z) y z))
        (define-fun r () Real (- (+ (* x x) (* y y)) (* 2 z z)))
        (define-fun square () Real (* d z z))
        (check-sat-assuming ((> z 0) (>= d 0) (= r square)))
        (check-sat-assuming ((> z 0) (<= d 0) (= r (- square))))
        (check-sat-assuming ((> z 0) (>= d 0)
            (= r (- square (* (/ 1393 985) z z)))))
        (check-sat-assuming ((= z 1) (= x (+ 1 (/ d 2))) (= y (/ d 2)) (= r square)))
        (get-value ((< d 0) (= r square)))
        (check-sat-assuming ((>= d 0) (= r square) (= x 0) (= y 0) (= z 0)))")?;
    assert_eq!(
        out,
        "unsat\nunsat\nunsat\nsat\n(((< d 0) true) ((= r square) true))\nsat\n"
    );
    Ok(())
}

#[test]
fn irrational_normals_include_zero_on_a_ray() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (declare-const d Real)(assert (= (* d d) 2))
        (assert (<= (- z) (* d x) z))(assert (<= (- z) y z))
        (assert (> z 0))
        (define-fun q () Real (- (* (+ 1 d) z z) (* 2 x x) (* y y)))
        (check-sat-assuming ((>= d 0) (= q 0)))
        (check-sat-assuming ((>= d 0) (= q (* (- d 1) z z))
            (= z 1) (= y 1) (= x (/ d 2))))")?;
    assert_eq!(out, "unsat\nsat\n");
    Ok(())
}

#[test]
fn strict_quadratic_comparisons_allow_zero_polarization() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (assert (<= (- z) x z))(assert (<= (- z) y z))
        (define-fun q () Real (- (* 2 z z) (* x x) (* y y)))
        (check-sat-assuming ((< q 0)))
        (check-sat-assuming ((<= q 0) (= z 1) (= x 1) (= y 1)))
        (check-sat-assuming ((<= (+ q (* z z)) 0)))
        (check-sat-assuming ((<= (+ q (* z z)) 0) (> z 0)))
        (check-sat-assuming ((> (- q) 0)))
        (check-sat-assuming ((< (- q (* z z)) 0) (= z 1) (= x 1) (= y 1)))")?;
    assert_eq!(out, "unsat\nsat\nsat\nunsat\nunsat\nsat\n");
    Ok(())
}

#[test]
fn a_nonnegative_minor_bounds_a_strict_quadratic() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const d Real)(declare-const e Real)(declare-const c Real)
        (declare-const x Real)(declare-const y Real)
        (define-fun minor () Real (- (* d e) (* c c)))
        (define-fun p () Real (- (* 2 c x y) (* e x x) (* d y y)))
        (assert (> d 0))(assert (> e 0))
        (check-sat-assuming ((>= minor 0) (> p 0)))
        (check-sat-assuming ((>= minor 0) (> p (* minor x x))))
        (check-sat-assuming ((>= minor 0) (>= p 0)))
        (check-sat-assuming ((< minor 0) (> p 0)))
        (check-sat-assuming ((>= minor 0) (> x 0) (> p (* minor x))))")?;
    assert_eq!(out, "unsat\nunsat\nsat\nsat\nunsat\n");
    Ok(())
}

#[test]
fn a_zero_leading_coefficient_can_leave_a_positive_constant() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const e Real)
        (declare-const c Real)(declare-const v Real)
        (define-fun p () Real (- (+ (* 2 c x) v) (* e x x)))
        (assert (<= (+ (* c c) (* e v)) 0))
        (check-sat-assuming ((> e 0) (> p 0)))
        (check-sat-assuming ((>= e 0) (> p 0)))
        (get-value ((= e 0) (> v 0)))
        (check-sat-assuming ((< e 0) (> p 0)))
        (check-sat-assuming ((> e 0) (>= p 0)))")?;
    assert_eq!(
        out,
        "unsat\nsat\n(((= e 0) true) ((> v 0) true))\nsat\nsat\n"
    );
    Ok(())
}

// Expanded r = -(x² + x)q and p = -(x² + x + 1)q.
const SPARSE_BOUNDS: &str = "(set-logic QF_NRA)
    (declare-const x Real)
    (declare-const y Real)
    (declare-const z Real)
    (declare-const w Real)
    (assert (>= x 0))
    (assert (>= y 0))
    (assert (>= z 0))
    (assert (>= w 0))
    (define-fun q () Real (- (+ (* y y) (* y z) (* z z)) (* w w)))
    (define-fun r () Real
      (- (+ (* x x w w) (* x w w)) (* x x y y) (* x x y z) (* x x z z)
         (* x y y) (* x y z) (* x z z)))
    (define-fun p () Real (- r q))
    (assert (>= q 0))";

#[test]
fn a_zero_multiplier_cannot_transfer_strictness() -> Result<(), Error> {
    let out = run(&format!(
        "{SPARSE_BOUNDS}
        (check-sat-assuming ((> p 0)))
        (check-sat-assuming ((>= p 0)))
        (check-sat-assuming ((> q 0) (>= p 0)))
        (check-sat-assuming ((> q 0) (>= r 0)))
        (check-sat-assuming ((> x 0) (> q 0) (>= r 0)))"
    ))?;
    assert_eq!(out, "unsat\nsat\nunsat\nsat\nunsat\n");
    Ok(())
}

#[test]
fn sign_pruning_keeps_feasible_boundary_arms() -> Result<(), Error> {
    let out = run(&format!(
        "{SPARSE_BOUNDS}
        (push 1)
        (assert (or (and (< x 0) (> y 0)) (> p 0)))
        (assert (or (< (+ x y) 0) (> p 0)))
        (assert (or (< (+ x z) 0) (> p 0)))
        (assert (or (< (+ x w) 0) (> p 0)))
        (check-sat)
        (pop 1)
        (assert (or (and (<= x 0) (>= y 0)) (> p 0)))
        (assert (or (<= (+ x y) 0) (> p 0)))
        (assert (or (<= (+ x z) 0) (> p 0)))
        (assert (or (<= (+ x w) 0) (> p 0)))
        (check-sat)"
    ))?;
    assert_eq!(out, "unsat\nsat\n");
    Ok(())
}

#[test]
fn opposite_boolean_guards_conflict_only_on_the_same_branch() -> Result<(), Error> {
    let out = run(&format!(
        "{SPARSE_BOUNDS}
        (declare-const h Bool)
        (push 1)
        (assert (or h (> p 0)))
        (check-sat)
        (get-value (h))
        (assert (or (not h) (> p 0)))
        (check-sat)
        (pop 1)
        (assert (or (and h (> p 0)) (not h)))
        (check-sat)
        (get-value (h))"
    ))?;
    assert_eq!(out, "sat\n((h true))\nunsat\nsat\n((h false))\n");
    Ok(())
}
