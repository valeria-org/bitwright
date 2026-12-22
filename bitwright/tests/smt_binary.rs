//! Conjunctions of linear bounds over shifted two-point domains.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn run(s: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn missing_bounds_are_not_machine_extrema() -> Result<(), Error> {
    // x = MAX + 1, y = 1 is a solution. It cannot be represented in
    // the current numerical model and may only yield unknown or SAT.
    for lower in [i128::MAX, i128::MAX - 1] {
        let out = run(&format!(
            "(set-logic QF_LIA)
            (declare-const x Int) (declare-const y Int)
            (assert (>= x {lower})) (assert (>= y 0)) (assert (<= y 1))
            (assert (= y 1)) (assert (>= (- x y) {}))
            (check-sat)",
            i128::MAX
        ))?;
        assert!(out == "unknown\n" || out == "sat\n", "{out}");
    }
    Ok(())
}

#[test]
fn a_bound_under_an_alternative_is_not_a_unit() -> Result<(), Error> {
    let out = run("(set-logic QF_LIA)
        (declare-const x Int) (declare-const y Int) (declare-const p Bool)
        (assert (<= 0 x)) (assert (or p (<= x 1)))
        (assert (>= y 0)) (assert (<= y 1))
        (assert (>= (+ (* 2 x) y) 4))
        (check-sat) (check-sat-assuming ((not p))) (check-sat)
        (push 1) (assert (not (> x 1))) (check-sat) (pop 1)
        (check-sat-assuming (p))")?;
    assert_eq!(out, "sat\nunsat\nsat\nunsat\nsat\n");
    Ok(())
}

#[test]
fn shifted_domains_negative_coefficients_and_nontrivial_weights() -> Result<(), Error> {
    let out = run("(set-logic QF_LIA)
        (declare-const x Int) (declare-const y Int) (declare-const z Int)
        (assert (and (>= x 9) (<= x 10) (>= y (- 4)) (<= y (- 3))))
        (assert (not (or (< z 0) (> z 1))))
        (assert (>= (+ (* 5 x) (* (- 3) y) (* 2 z)) 62))
        (assert (<= (+ (* 2 x) (* (- 4) y) (* 3 z)) 36))
        (check-sat) (get-value (x y z))
        (push 1) (assert (= y (- 3))) (check-sat) (pop 1)
        (check-sat-assuming ((= z 1))) (check-sat)")?;
    assert_eq!(out, "sat\n((x 10) (y (- 4)) (z 0))\nunsat\nunsat\nsat\n");
    Ok(())
}

#[test]
fn two_value_capacity_and_clausal_rows_share_one_search() -> Result<(), Error> {
    let mut text = String::from("(set-logic QF_LIA)\n");
    for i in 0..6 {
        text += &format!("(declare-const x{i} Int)(assert (>= x{i} 0))(assert (<= x{i} 1))");
    }
    for i in [0, 2, 4] {
        text += &format!("(assert (>= (+ x{i} x{}) 1))", i + 1);
    }
    text += "(assert (<= (+ x0 x1 x2 x3 x4 x5) 3))(check-sat)
        (push 1) (assert (not (>= (+ x0 x1 x2 x3 x4 x5) 3))) (check-sat)
        (pop 1)(check-sat)(check-sat-assuming ((= x1 1) (= x0 1)))";
    assert_eq!(run(&text)?, "sat\nunsat\nsat\nunsat\n");
    Ok(())
}

#[test]
fn comparing_a_wide_sum_does_not_require_a_wide_model() -> Result<(), Error> {
    let m = i128::MAX;
    let x = m - 1;
    let out = run(&format!(
        "(set-logic QF_LIA)
        (declare-const x Int) (declare-const y Int)
        (assert (>= x {x})) (assert (<= x {x}))
        (assert (>= y (- 5))) (assert (<= y (- 5)))
        (assert (>= (- x y) {m}))
        (check-sat) (get-value (x y))
        (assert (> (- x y) 12))
        (check-sat)
        (push 1) (assert (< (- x y) 12)) (check-sat)
        (pop 1) (check-sat)"
    ))?;
    assert_eq!(out, format!("sat\n((x {x}) (y (- 5)))\nsat\nunsat\nsat\n"));
    Ok(())
}
