//! Forced square consequences from a checked nonzero polynomial factor.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn run(s: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn exclusion_is_required_for_a_repeated_factor() -> Result<(), Error> {
    // (3x−5)(x²−2)² has a third real root unless 3x−5 is excluded.
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const a Bool)
        (assert (= (+ (- 20) (* 12 x) (* 20 x x) (* (- 12) x x x)
            (* (- 5) x x x x) (* 3 x x x x x)) 0))
        (assert (> x 0))(assert (> y 0))(assert (= (* y y) 2))
        (assert (=> a (distinct (* 3 x) 5)))
        (assert (distinct x y))
        (check-sat-assuming (a))
        (push 1)(assert (= (* 3 x) 5))
        (check-sat-assuming ((not a)))(get-value ((= (* 3 x) 5) (distinct x y)))
        (pop 1)(check-sat-assuming (a))")?;
    assert!(out.starts_with("unsat\nsat\n"), "{out}");
    assert_eq!(out.matches(" true)").count(), 2, "{out}");
    assert!(out.ends_with("\nunsat\n"), "{out}");
    Ok(())
}

#[test]
fn a_nonzero_remainder_or_an_inexact_fourth_power_cannot_force_a_square() -> Result<(), Error> {
    // x=3 and y=2 satisfy both cases. Discarding the lower-order
    // perturbation of either polynomial would force x²=4 instead.
    for p in [
        "(+ (* (- x 1) (- (* x x) 4)) (- 10))",
        "(* (- x 1) (+ (* (- (* x x) 4) (- (* x x) 4)) (* (- 5) x) (- 10)))",
    ] {
        let out = run(&format!(
            "(set-logic QF_NRA)
            (declare-const x Real)(declare-const y Real)
            (assert (= {p} 0))(assert (distinct x 1))
            (assert (>= x 0))(assert (>= y 0))(assert (= (* y y) 4))
            (assert (distinct x y))(assert (= x 3))
            (check-sat)(get-value ((distinct x y) (= {p} 0)))"
        ))?;
        assert!(out.starts_with("sat\n"), "{out}");
        assert_eq!(out.matches(" true)").count(), 2, "{out}");
    }
    Ok(())
}

#[test]
fn negative_discriminant_needs_an_active_exclusion() -> Result<(), Error> {
    // (x-2)(x²+1)² = 0 leaves exactly the root x=2.
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const a Bool)
        (assert (= (+ (- 2) x (* (- 4) x x) (* 2 x x x)
            (* (- 2) x x x x) (* x x x x x)) 0))
        (assert (=> a (distinct x 2)))
        (check-sat-assuming (a))
        (push 1)(assert (= x 2))
        (check-sat-assuming ((not a)))(get-value ((= x 2)))
        (pop 1)(check-sat-assuming (a))")?;
    assert!(out.starts_with("unsat\nsat\n"), "{out}");
    assert!(out.contains(" true)"), "{out}");
    assert!(out.ends_with("\nunsat\n"), "{out}");
    Ok(())
}

#[test]
fn strict_bounds_have_to_eliminate_both_roots() -> Result<(), Error> {
    // (x-2)(4x²-9)² = 0 with x != 2 leaves exactly ±3/2.
    // The second case has a repeated zero at the closed endpoint.
    for (p, exclusion, lower, endpoint) in [
        (
            "(+ (- 162) (* 81 x) (* 144 x x) (* (- 72) x x x) (* (- 32) x x x x) (* 16 x x x x x))",
            "(distinct x 2)",
            "(> x (- (/ 3 2)))",
            "(/ 3 2)",
        ),
        ("(- (* x x x) (* x x))", "(distinct x 1)", "(>= x 0)", "0"),
    ] {
        let out = run(&format!(
            "(set-logic QF_NRA)
            (declare-const x Real)(assert (= {p} 0))
            (assert {exclusion})(assert {lower})(assert (<= x {endpoint}))
            (push 1)(assert (< x {endpoint}))(check-sat)
            (pop 1)(assert (= x {endpoint}))(check-sat)(get-value ((= x {endpoint})))"
        ))?;
        assert!(out.starts_with("unsat\nsat\n"), "{out}");
        assert!(out.contains(" true)"), "{out}");
    }
    Ok(())
}

#[test]
fn residual_witness_replays_both_orientations_and_respects_assumptions() -> Result<(), Error> {
    // (3x−5)(x²−2)² with x!=5/3 leaves ±sqrt(2). Each query picks
    // a different sign and must produce a fresh, replayable model.
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const a Bool)
        (assert (= (+ (- 20) (* 12 x) (* 20 x x) (* (- 12) x x x)
            (* (- 5) x x x x) (* 3 x x x x x)) 0))
        (assert (distinct (* 3 x) 5))
        (assert (= a (> x 0)))
        (check-sat-assuming ((not a)))(get-value (x))
        (get-value ((= x @bw_real_1_0) (< x 0) (= (* x x) 2)))
        (check-sat-assuming (a))(get-value (x))
        (get-value ((= x @bw_real_2_0) (> x 0) (= (* x x) 2)))
        (get-value (@bw_real_1_0))")?;
    assert_eq!(out.lines().filter(|&s| s == "sat").count(), 2, "{out}");
    assert_eq!(out.matches(" true)").count(), 6, "{out}");
    assert!(
        out.lines().last().is_some_and(|s| s.starts_with("(error ")),
        "{out}"
    );
    Ok(())
}

#[test]
fn rational_residual_at_an_unspecified_division_value() -> Result<(), Error> {
    // (3x−5)(x²+2) has exactly the root x=5/3. At that point the
    // disjunction can only hold if both divisions give the same value.
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)
        (assert (= (+ (- 10) (* 6 x) (* (- 5) x x) (* 3 x x x)) 0))
        (assert (= (/ 0 0) 7))
        (assert (or (distinct (* 3 x) 5) (= (/ (- (* 3 x) 5) 0) 7)))
        (check-sat)
        (get-value ((= (* 3 x) 5) (= (/ (- (* 3 x) 5) 0) (/ 0 0)) (= (/ 0 0) 7)))")?;
    assert!(out.starts_with("sat\n"), "{out}");
    assert_eq!(out.matches(" true)").count(), 3, "{out}");
    Ok(())
}

#[test]
fn a_unique_real_root_is_local_to_its_guard() -> Result<(), Error> {
    // (x+2)⁴(x²+1) has one distinct real root despite its degree.
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const a Bool)
        (assert (=> a (= (+ 16 (* 32 x) (* 40 x x) (* 40 x x x)
          (* 25 x x x x) (* 8 x x x x x) (* x x x x x x)) 0)))
        (check-sat-assuming (a (distinct x (- 2))))
        (check-sat-assuming ((not a) (= x 3)))(get-value ((= x 3)))
        (check-sat-assuming (a (= x (- 2))))(get-value ((= x (- 2))))")?;
    assert!(out.starts_with("unsat\nsat\n"), "{out}");
    assert_eq!(out.matches(" true)").count(), 2, "{out}");
    Ok(())
}

#[test]
fn a_single_small_root_need_not_be_unique() -> Result<(), Error> {
    // The second rational root has a denominator outside the sample.
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)
        (assert (= (* (- x 1) (- (* 37 x) 2) (+ (* x x) 1)) 0))
        (assert (distinct x 1))
        (check-sat-assuming ((= (* 37 x) 2)))(get-value ((= (* 37 x) 2)))")?;
    assert!(out.starts_with("sat\n"), "{out}");
    assert!(out.contains(" true)"), "{out}");
    Ok(())
}

#[test]
fn an_exclusion_can_guide_a_second_root_without_destroying_the_first() -> Result<(), Error> {
    // (x−1)(37x−13)²(x²+1), with the simple root locally excluded.
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const a Bool)
        (assert (= (+ (- 169) (* 1131 x) (* (- 2500) x x)
          (* 2500 x x x) (* (- 2331) x x x x) (* 1369 x x x x x)) 0))
        (assert (=> a (distinct x 1)))
        (check-sat-assuming (a))(get-value ((= (* 37 x) 13)))
        (check-sat-assuming ((not a) (= x 1)))(get-value ((= x 1)))")?;
    assert_eq!(out.lines().filter(|&s| s == "sat").count(), 2, "{out}");
    assert_eq!(out.matches(" true)").count(), 2, "{out}");
    Ok(())
}

#[test]
fn duplicate_cuts_and_nonzeros_leave_the_second_root() -> Result<(), Error> {
    // x²(x−1)(x−2). Repeating the exclusion at x=0 and excluding the
    // non-root x=3 cannot remove the two genuine alternatives.
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const a Bool)
        (assert (= (+ (* 2 x x) (* (- 3) x x x) (* x x x x)) 0))
        (assert (distinct x 0))(assert (distinct (* 2 x) 0))
        (assert (distinct x 3))(assert (=> a (distinct x 2)))
        (check-sat-assuming (a (distinct x 1)))
        (check-sat-assuming (a))(get-value ((= x 1)))
        (check-sat-assuming ((not a) (distinct x 1)))(get-value ((= x 2)))")?;
    assert!(out.starts_with("unsat\nsat\n"), "{out}");
    assert_eq!(out.matches(" true)").count(), 2, "{out}");
    Ok(())
}

#[test]
fn strict_polynomial_needs_a_positive_final_pivot() -> Result<(), Error> {
    // At x=1 the unperturbed equation holds. The added positive x⁴
    // coefficient removes the only zero, even though it is very small.
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const a Bool)
        (assert (ite a (= (+ 1 (* (- 2) x) (* 2 x x) (* (- 2) x x x)
          (* (/ 100000000000000000001 100000000000000000000) x x x x)) 0)
          (= (+ 1 (* (- 2) x) (* 2 x x) (* (- 2) x x x) (* x x x x)) 0)))
        (check-sat-assuming (a))
        (check-sat-assuming ((not a)))(get-value ((= x 1)))")?;
    assert!(out.starts_with("unsat\nsat\n"), "{out}");
    assert!(out.contains(" true)"), "{out}");
    Ok(())
}

#[test]
fn the_only_surviving_root_changes_with_the_assumptions() -> Result<(), Error> {
    // x (4099x+1)² (12x²−12x+23), expanded and scaled by the importer.
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const a Bool)
        (assert (ite a (= (+ (* 23 x) (* 188542 x x) (* 386343059 x x x)
          (* (- 201523236) x x x x) (* 201621612 x x x x x)) 0) true))
        (assert (=> a (distinct x 0)))
        (check-sat-assuming (a (distinct x (- (/ 1 4099)))))
        (check-sat-assuming (a))(get-value ((= (* 4099 x) (- 1))))
        (check-sat-assuming ((not a) (= x 0)))(get-value ((= x 0)))")?;
    assert!(out.starts_with("unsat\nsat\n"), "{out}");
    assert_eq!(out.matches(" true)").count(), 2, "{out}");
    Ok(())
}
