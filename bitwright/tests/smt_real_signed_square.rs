//! Consequences of two signed, possibly irrational square roots.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn run(s: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn large_shifted_squares_force_the_relative_sign() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (define-fun a () Real (- y (/ 1 3)))
        (define-fun b () Real (+ z (/ 1 3)))
        (assert (= (* x x x x x) 2))
        (assert (= (* a a) 140737488355351))
        (assert (= (* b b) 140737488355351))
        (assert (> a 0))(assert (> b 0))
        (assert (distinct a b))
        (check-sat)")?;
    assert_eq!(out, "unsat\n");
    Ok(())
}

#[test]
fn comparisons_of_different_radicals() -> Result<(), Error> {
    // sqrt(3)-sqrt(2) is strictly between 1/4 and 1/3.
    for bad in [
        "(<= (+ y z) (/ 1 4))",
        "(>= (+ y z) (/ 1 3))",
        "(= (+ y z) 0)",
    ] {
        let out = run(&format!(
            "(set-logic QF_NRA)
            (declare-const y Real)(declare-const z Real)
            (assert (= (* y y) 3))(assert (= (* z z) 2))
            (assert (>= y 0))(assert (<= z 0))(assert {bad})
            (check-sat)"
        ))?;
        assert_eq!(out, "unsat\n", "{bad}");
    }
    Ok(())
}

#[test]
fn only_unconditional_signs_and_square_values_apply() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const y Real)(declare-const z Real)(declare-const a Bool)
        (assert (= (* y y) 4))(assert (>= y 0))
        (assert (=> a (>= z 0)))(assert (distinct y z))
        (push 1)(assert (= (* z z) 4))
        (check-sat-assuming (a))
        (check-sat-assuming ((not a)))
        (get-value ((= z (- 2))))
        (pop 1)
        (assert (=> a (= (* z z) 4)))(assert (= z 0))
        (check-sat-assuming ((not a)))
        (get-value ((= z 0)))")?;
    assert!(out.starts_with("unsat\nsat\n"), "{out}");
    assert_eq!(out.lines().filter(|&v| v == "sat").count(), 2, "{out}");
    assert_eq!(out.matches(" true)").count(), 2, "{out}");
    Ok(())
}

#[test]
fn an_interval_can_cross_the_center_and_still_choose_a_root() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (assert (= (* x x) 2))(assert (= (* y y) 8))
        (assert (> x (- 1)))(assert (<= y 2))
        (push 1)(assert (distinct (+ (* 2 x) y) 0))(check-sat)
        (pop 1)(check-sat)(get-value ((= (+ (* 2 x) y) 0)))")?;
    assert!(out.starts_with("unsat\nsat\n"), "{out}");
    assert!(out.contains(" true)"), "{out}");
    Ok(())
}

#[test]
fn two_unknown_signs_require_both_extremes() -> Result<(), Error> {
    // The maximum of x-y is 5, attained with opposite signs.
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (assert (= (* x x) 4))(assert (= (* y y) 9))
        (assert (>= x (- 2)))(assert (<= y 3))
        (push 1)(assert (> (- x y) 5))(check-sat)(pop 1)
        (push 1)(assert (>= (- x y) 5))(check-sat)
        (get-value ((= x 2) (= y (- 3))))(pop 1)
        (push 1)(assert (<= (- x y) (- 5)))(check-sat)
        (get-value ((= x (- 2)) (= y 3)))(pop 1)")?;
    assert!(out.starts_with("unsat\nsat\n"), "{out}");
    assert_eq!(out.matches(" true)").count(), 4, "{out}");
    Ok(())
}
