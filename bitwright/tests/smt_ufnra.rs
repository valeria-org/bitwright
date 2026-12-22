#![cfg(all(feature = "smtlib", feature = "prove"))]

use bitwright::{Context, Error, smtlib, solve::Config};

fn run(script: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), script, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn product_and_quotient_arguments_share_the_same_call() -> Result<(), Error> {
    let out = run("(set-logic QF_UFNRA)
      (declare-const x Real) (declare-const d Real)
      (declare-fun f (Real) Real)
      (assert (= x 3)) (assert (= d 2))
      (assert (= (f (/ (* x x) d)) 7))
      (check-sat) (get-value ((f (/ 9 2)) (f (/ (* x x) d))))
      (push 1) (assert (distinct (f 4.5) 7)) (check-sat)
      (pop 1) (check-sat) (get-value ((f 4.5)))")?;
    assert_eq!(
        out.trim(),
        "sat\n(((f (/ 9 2)) 7.0) ((f (/ (* x x) d)) 7.0))\nunsat\nsat\n(((f 4.5) 7.0))"
    );
    Ok(())
}

#[test]
fn function_applications_inside_squares_keep_equal_results() -> Result<(), Error> {
    let out = run("(set-logic QF_UFNRA)
      (declare-const a Real) (declare-const b Real)
      (declare-fun f (Real) Real)
      (assert (= a b))
      (assert (= (* (f a) (f a)) 9))
      (check-sat-assuming ((= (f b) 4)))
      (check-sat-assuming ((= (f b) 3)))
      (get-value ((f a) (* (f a) (f b))))")?;
    assert_eq!(
        out.trim(),
        "unsat\nsat\n(((f a) 3.0) ((* (f a) (f b)) 9.0))"
    );
    Ok(())
}

#[test]
fn abstract_arguments_and_division_at_zero_have_separate_tables() -> Result<(), Error> {
    let out = run("(set-logic QF_UFNRA)
      (declare-sort U 0) (declare-const x U) (declare-const y U)
      (declare-fun value (U) Real)
      (declare-fun read (U Real) Bool)
      (assert (= x y))
      (assert (= (value x) 2))
      (assert (= (/ (* (value y) 3) 0) 4))
      (assert (read y (/ 6 0)))
      (check-sat) (get-value ((/ 6 0) (read x 4)))
      (check-sat-assuming ((not (read x 4))))
      (check-sat) (get-value ((read y (/ (* 3 (value x)) 0))))")?;
    assert_eq!(
        out.trim(),
        "sat\n(((/ 6 0) 4.0) ((read x 4) true))\nunsat\nsat\n(((read y (/ (* 3 (value x)) 0)) true))"
    );
    Ok(())
}
