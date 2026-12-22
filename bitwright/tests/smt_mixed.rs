//! Mixed linear integer and real arithmetic in solver sessions.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn run(s: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn negative_floors_are_scoped_and_fresh_reads_do_not_change_models() -> Result<(), Error> {
    let out = run("(set-logic QF_LIRA)
        (declare-const x Real) (declare-const i Int)
        (assert (= x (- (/ 7 3)))) (assert (= (to_int x) i))
        (check-sat) (get-model)
        (get-value (x i (to_real i) (is_int x) (is_int (to_real i))
                    (to_int (+ x (/ 1 4))) (to_int (- 2.0))))
        (get-model)
        (push 1) (assert (= i (- 2))) (check-sat) (pop 1)
        (check-sat) (get-value ((to_int x)))")?;
    let (a, rest) = out
        .strip_prefix("sat\n")
        .unwrap()
        .split_once("\n((x ")
        .unwrap();
    assert!(a.contains("(define-fun i () Int (- 3))"), "{a}");
    assert!(a.contains("(define-fun x () Real (- (/ 7.0 3.0)))"), "{a}");
    assert_eq!(
        rest,
        format!(
            "(- (/ 7.0 3.0))) (i (- 3)) ((to_real i) (- 3.0)) ((is_int x) false) ((is_int (to_real i)) true) ((to_int (+ x (/ 1 4))) (- 3)) ((to_int (- 2.0)) (- 2)))\n{a}\nunsat\nsat\n(((to_int x) (- 3)))\n"
        )
    );
    Ok(())
}

#[test]
fn strict_bounds_cannot_hide_a_fractional_integer_in_epsilon() -> Result<(), Error> {
    let out = run("(set-logic QF_LIRA)
        (declare-const i Int) (declare-const r Real)
        (assert (= (to_real i) r))
        (assert (> r 0))
        (check-sat-assuming ((< r 1))) (get-unsat-assumptions)
        (check-sat-assuming ((< r 1.5))) (get-value (i r))
        (reset-assertions)
        (assert (< (to_real i) 0)) (assert (> (to_real i) (- 1)))
        (check-sat)")?;
    assert_eq!(out, "unsat\n((< r 1))\nsat\n((i 1) (r 1.0))\nunsat\n");
    Ok(())
}

#[test]
fn integral_and_continuous_columns_share_a_tableau() -> Result<(), Error> {
    let out = run("(set-logic QF_LIRA)
        (declare-const r Real) (declare-const i Int)
        (assert (= (+ (* 2 r) i) 2))
        (assert (< 0 r 1)) (check-sat) (get-value (i r))
        (push 1) (assert (is_int r)) (check-sat) (pop 1)
        (assert (not (is_int r))) (check-sat)
        (assert (= (to_int r) i)) (check-sat)")?;
    assert_eq!(out, "sat\n((i 1) (r (/ 1.0 2.0)))\nunsat\nsat\nunsat\n");
    Ok(())
}

#[test]
fn integer_operations_keep_their_sorts_in_real_expressions() -> Result<(), Error> {
    let out = run("(set-logic QF_LIRA)
        (declare-const i Int) (declare-const x Real)
        (assert (= i (- 7)))
        (assert (= x (+ (div i 3) (/ (mod i 3) 2))))
        (assert ((_ divisible 2) (to_int x))) (check-sat)
        (get-value (i x (div i 3) (mod i 3) (abs i)))
        (check-sat-assuming (((_ divisible 3) (to_int x))))
        (check-sat)")?;
    assert_eq!(
        out,
        "sat\n((i (- 7)) (x (- 2.0)) ((div i 3) (- 3)) ((mod i 3) 2) ((abs i) 7))\nunsat\nsat\n"
    );
    Ok(())
}

#[test]
fn floor_definitions_do_not_escape_popped_scopes_or_failed_commands() -> Result<(), Error> {
    let out = run("(set-logic QF_LIRA)
        (declare-const r Real) (assert (= r 2.5)) (check-sat)
        (assert (= (+ (to_int r) (div 2 0)) 5))
        (get-value ((to_int r)))
        (push 1) (assert (= (to_int r) 3)) (check-sat) (pop 1)
        (assert (= (to_int r) 2)) (check-sat)
        (reset-assertions)
        (assert (= r 3.5)) (assert (= (to_int r) 2)) (check-sat)
        (reset) (set-logic QF_LIA)
        (declare-const r Int) (assert (= r 4)) (check-sat) (get-value (r))")?;
    assert!(
        out.starts_with("sat\n(error ")
            && out.ends_with("\n(((to_int r) 2))\nunsat\nsat\nunsat\nsat\n((r 4))\n"),
        "{out}"
    );
    Ok(())
}

#[test]
fn conditionals_and_defined_functions_preserve_promoted_sorts() -> Result<(), Error> {
    let out = run("(set-logic QF_LIRA)
        (define-fun a () Real 2)
        (define-fun f ((v Real)) Real (ite (> v 0) v 0))
        (define-fun g () Real 1)
        (declare-const p Bool) (declare-const i Int)
        (assert (= i 3))
        (assert (= (+ a (f i)) 5.0))
        (assert (is_int (ite p i (/ 5 2))))
        (check-sat) (get-value (p a (f i) (ite p i (/ 5 2)) (ite true 1 2.0) g))
        (check-sat-assuming ((not p)))")?;
    assert_eq!(
        out,
        "sat\n((p true) (a 2.0) ((f i) 3.0) ((ite p i (/ 5 2)) 3.0) ((ite true 1 2.0) 1.0) (g 1.0))\nunsat\n"
    );
    Ok(())
}

#[test]
fn mixed_functions_respect_numeric_congruence_and_result_sorts() -> Result<(), Error> {
    let out = run("(set-logic QF_UFLIRA)
        (declare-fun f (Real) Int)
        (declare-fun g (Int) Real)
        (declare-const i Int) (declare-const r Real)
        (assert (= (to_real i) r)) (assert (= i 3))
        (assert (= (g i) 0.125)) (assert (= (f r) 5))
        (check-sat)
        (get-value ((f i) (f 3.0) (g 3) (to_int (g 3))))
        (assert (distinct (f i) (f r))) (check-sat)")?;
    assert_eq!(
        out,
        "sat\n(((f i) 5) ((f 3.0) 5) ((g 3) (/ 1.0 8.0)) ((to_int (g 3)) 0))\nunsat\n"
    );
    Ok(())
}

#[test]
fn integral_real_terms_do_not_become_integers_implicitly() -> Result<(), Error> {
    for term in [
        "(div 2.0 3)",
        "(div 2 (to_real i))",
        "(mod (/ 4 2) 3)",
        "(mod (ite true 1 2.0) i)",
        "(to_real 3.0)",
        "(to_int i i)",
        "(is_int 1 2)",
        "((_ divisible 3) r)",
        "(h r)",
        "(div (f 2) 3)",
        "(to_int (* r r))",
    ] {
        let out = run(&format!(
            "(set-logic QF_UFLIRA)
            (declare-const i Int) (declare-const r Real)
            (declare-fun h (Int) Real)
            (define-fun f ((x Real)) Real x)
            (assert (= i 1)) (check-sat) (get-value ({term})) (get-value (i))"
        ))?;
        assert!(
            out.starts_with("sat\n(error ") && out.ends_with("\n((i 1))\n"),
            "{term} {out}"
        );
    }
    Ok(())
}

#[test]
fn an_unbounded_integer_lattice_can_exclude_a_rational_equality() -> Result<(), Error> {
    let out = run("(set-logic QF_LIRA)
        (declare-const i Int) (declare-const j Int) (declare-const r Real)
        (assert (and (> r 0.125) (< r 0.75)))
        (push 1)
        (assert (= (- (* 2.0 i) (* 4.0 j)) 1.0))
        (check-sat) (pop 1)
        (assert (= (+ (/ i 3) (/ j 5)) (/ 1 4)))
        (check-sat)")?;
    assert_eq!(out, "unsat\nunsat\n");
    Ok(())
}

#[test]
fn active_integer_differences_can_use_the_graph_solver_in_mixed_scopes() -> Result<(), Error> {
    let out = run("(set-logic QF_LIRA)
        (declare-const i Int) (declare-const j Int) (declare-const r Real)
        (assert (> (/ i 3) (/ 1 2))) (assert (< i 2.75))
        (assert (= (- (to_real i) j) 1.0))
        (check-sat) (get-value (i j))
        (push 1) (assert (= r (/ i 3))) (check-sat)
        (get-value (r)) (pop 1)
        (assert (< j 1)) (check-sat)")?;
    assert_eq!(out, "sat\n((i 2) (j 1))\nsat\n((r (/ 2.0 3.0)))\nunsat\n");
    Ok(())
}

#[test]
fn continuous_elimination_detects_impossible_integral_differences() -> Result<(), Error> {
    let out = run("(set-logic QF_LIRA)
        (declare-const x Real) (declare-const y Real) (declare-const b Bool)
        (assert (is_int (- x y)))
        (assert (=> b (is_int (+ (* 2 x) (* (- 2) y) (/ 1 3)))))
        (check-sat-assuming (b)) (check-sat)
        (push 1) (assert (is_int (+ x (/ 1 2)))) (assert (is_int y))
        (check-sat) (pop 1) (check-sat-assuming ((not b)))")?;
    assert_eq!(out, "unsat\nsat\nunsat\nsat\n");
    Ok(())
}
