//! Integer products with exact range inference and model checking.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn run(s: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn signed_products_nested_terms_and_value_queries() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const x Int)(declare-const y Int)
      (assert (and (>= x (- 6)) (<= x 4) (>= y 1) (<= y 3)))
      (assert (= (* y x) (- 15)))
      (check-sat)
      (get-value (x y (* x y) (* 2 x y x)))
      (push 1)
      (assert (= (* (+ x 1) (- y 2)) 4))
      (check-sat)
      (pop 1)
      (check-sat-assuming ((= (* (- y 2) (+ 1 x)) (- 4))))
      (get-value (x y))")?;
    assert_eq!(
        out.trim(),
        "sat\n((x (- 5)) (y 3) ((* x y) (- 15)) ((* 2 x y x) 150))\nunsat\nsat\n((x (- 5)) (y 3))"
    );
    Ok(())
}

#[test]
fn squares_tighten_their_operands_under_inequalities() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const n Int)
      (push 1)
      (assert (< (* n n) 0))
      (check-sat)
      (pop 1)
      (assert (< (* (- n 111) (- n 111)) 20))
      (check-sat-assuming ((> n 115)))
      (check-sat-assuming ((= (* n n) 11881)))
      (check-sat-assuming ((= (* n n) 11880)))
      (check-sat)")?;
    assert_eq!(out.trim(), "unsat\nunsat\nsat\nunsat\nsat");
    Ok(())
}

#[test]
fn temporary_ranges_cannot_disprove_an_unbounded_product() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const x Int)(declare-const y Int)
      (assert (= (* x y) 50000))
      (check-sat)
      (assert (= x 200))(assert (= y 250))
      (check-sat)
      (get-value (x y))")?;
    assert!(
        matches!(
            out.trim(),
            "unknown\nsat\n((x 200) (y 250))" | "sat\nsat\n((x 200) (y 250))"
        ),
        "{out}"
    );
    Ok(())
}

#[test]
fn boolean_overrides_cannot_escape_a_disjunction() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const b Bool)(declare-const x Int)(declare-const y Int)
      (assert (and (>= x (- 10)) (<= x 10)))
      (assert (and (>= y (- 1)) (<= y 2)))
      (assert (or b (< x 3)))
      (assert (or (not b) (= (* (+ x 1) y) 22)))
      (check-sat-assuming (b))
      (get-value (b x y))
      (check-sat-assuming ((not b) (= (* x y) 20)))
      (check-sat-assuming ((not b) (= (* x y) (- 20))))")?;
    assert_eq!(out.trim(), "sat\n((b true) (x 10) (y 2))\nunsat\nsat");
    Ok(())
}

#[test]
fn columns_of_popped_and_failed_commands_can_be_reused() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const a Int)(declare-const b Int)
      (assert (= a 4))(assert (= b 5))
      (push 1)
      (assert (= (* a b) 20))
      (check-sat)
      (pop 1)
      (assert (= (* a a) 16))
      (check-sat)
      (assert (= (* a b) false))
      (get-value ((* a a)))
      (assert (= (* b b) 25))
      (check-sat)
      (assert (= (* b a) 16))
      (check-sat)")?;
    let lines = out.lines().collect::<Vec<_>>();
    assert_eq!(lines.len(), 6, "{out}");
    assert!(lines[2].starts_with("(error "), "{out}");
    assert_eq!(&lines[..2], ["sat", "sat"]);
    assert_eq!(&lines[3..], ["(((* a a) 16))", "sat", "unsat"]);
    Ok(())
}

#[test]
fn product_width_accounts_for_signed_minimum_and_offset() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const x Int)(declare-const y Int)
      (assert (and (>= x (- 128)) (<= x 127) (>= y (- 3)) (<= y 4)))
      (assert (= (* x y) (- 512)))
      (check-sat)
      (get-value (x y))
      (push 1)
      (assert (= (* x y) 0))
      (check-sat)
      (pop 1)
      (check-sat)")?;
    assert_eq!(out.trim(), "sat\n((x (- 128)) (y 4))\nunsat\nsat");
    Ok(())
}

#[test]
fn infer_union_of_both_conditional_branches_and_finite_choices() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const x Int) (declare-const b Bool)
      (assert (or (= x (- 400)) (= x 700)))
      (define-fun y () Int (ite b (- x 4) (+ x 2)))
      (check-sat-assuming ((= (* x y) 161600)))
      (get-value (x y b))
      (check-sat-assuming ((= (* x y) 161601)))
      (check-sat-assuming ((= (* x y) 491400)))
      (get-value (x y b))
      (check-sat-assuming ((= (* x y) 159200) b))")?;
    assert_eq!(
        out.trim(),
        "sat\n((x (- 400)) (y (- 404)) (b true))\nunsat\nsat\n((x 700) (y 702) (b false))\nunsat"
    );
    Ok(())
}

#[test]
fn an_unconstrained_arm_cannot_provide_a_global_bound() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const x Int)(declare-const b Bool)
      (assert (or b (and (>= x 0) (<= x 4))))
      (assert (= (* x x) 289))
      (check-sat-assuming ((not b)))
      (check-sat-assuming (b))
      (get-value ((* x x)))")?;
    assert_eq!(out.trim(), "unsat\nsat\n(((* x x) 289))");
    Ok(())
}

#[test]
fn products_in_linear_definitions_keep_their_full_range() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const x Int)(declare-const y Int)(declare-const a Int)(declare-const b Int)
      (assert (and (>= x 0) (<= x 12) (>= y (- 13)) (<= y 12)))
      (assert (= a (* x y)))
      (assert (= b (+ a (* 3 x))))
      (check-sat-assuming ((= (* b x) 2160)))
      (get-value (x y a b))
      (check-sat-assuming ((= (* b x) 2161)))
      (check-sat-assuming ((= (* b x) (- 1440))))
      (get-value (x y a b))")?;
    assert_eq!(
        out.trim(),
        "sat\n((x 12) (y 12) (a 144) (b 180))\nunsat\nsat\n((x 12) (y (- 13)) (a (- 156)) (b (- 120)))"
    );
    Ok(())
}

#[test]
fn sign_and_magnitude_refutations_allow_unbounded_variables() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const x Int)(declare-const y Int)
      (check-sat-assuming ((> x 0) (> y 0) (< (* x y) x)))
      (check-sat-assuming ((> x 0) (< y 0) (> (* x y) y)))
      (check-sat-assuming ((= x (- 1)) (distinct (* x y) (- y))))
      (check-sat-assuming ((= (* x y) 0) (distinct x 0) (distinct y 0)))
      (check-sat-assuming ((= (* x y) 28) (= y 4)))
      (get-value (x y))")?;
    assert_eq!(out.trim(), "unsat\nunsat\nunsat\nunsat\nsat\n((x 7) (y 4))");
    Ok(())
}

#[test]
fn negative_products_keep_the_correct_rounding_and_scope() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const x Int)(declare-const y Int)
      (assert (! (> x 0) :named pos))
      (assert (! (= (* x y) (- 35)) :named area))
      (check-sat-assuming ((>= y 0)))
      (get-unsat-core)
      (get-unsat-assumptions)
      (check-sat-assuming ((= y (- 7))))
      (get-value (x y (* y x)))
      (check-sat-assuming ((>= x 6) (<= x 6)))
      (check-sat-assuming ((>= x 5) (<= x 7)))")?;
    assert_eq!(
        out.trim(),
        "unsat\n(pos area)\n((>= y 0))\nsat\n((x 5) (y (- 7)) ((* y x) (- 35)))\nunsat\nsat"
    );
    Ok(())
}

#[test]
fn zero_other_factor_does_not_constrain_a_variable() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const x Int)(declare-const y Int)
      (assert (and (>= x 0) (<= x 5) (<= y (- 300))))
      (assert (>= (* x y) (- 10)))
      (check-sat)
      (get-value (x (* x y)))
      (check-sat-assuming ((distinct x 0)))
      (check-sat-assuming ((= y (- 475))))")?;
    assert_eq!(out.trim(), "sat\n((x 0) ((* x y) 0))\nunsat\nsat");
    Ok(())
}

#[test]
fn wide_product_fails_closed_and_does_not_poison_next_check() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const x Int)(declare-const y Int)
      (assert (and (>= x 100000000000000000000) (<= x 100000000000000000032)))
      (assert (and (>= y 100000000000000000000) (<= y 100000000000000000032)))
      (check-sat)
      (check-sat-assuming ((> (* x y) 0)))
      (check-sat)")?;
    assert_eq!(out.trim(), "sat\nunknown\nsat");
    Ok(())
}

#[test]
fn product_search_honors_the_propagation_budget() -> Result<(), Error> {
    let mut cfg = Config::default();
    cfg.prove.max_propagations = 1;
    let mut out = String::new();
    smtlib::run(
        &mut Context::new(),
        "(set-logic QF_NIA)
      (declare-const x Int)(declare-const y Int)
      (assert (= (* x y) 60))
      (check-sat)
      (check-sat-assuming ((< x 10) (> y 1)))",
        &cfg,
        &mut out,
    )?;
    assert_eq!(out.trim(), "unknown\nunknown");
    Ok(())
}

#[test]
fn unused_product_definitions_read_the_chosen_model() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const x Int)(declare-const y Int)
      (define-fun a () Int (* x y))
      (define-fun b () Int (* a x))
      (define-fun c () Bool (= (* y y) 25))
      (assert (= x 4))(assert (= y 5))
      (check-sat)
      (get-value (x y a b c (* a y) (div b 3) (ite c b a)))
      (assert (>= a 20))
      (check-sat)
      (get-value (a b c))
      (check-sat-assuming ((= b 0)))
      (check-sat-assuming ((= b 80)))
      (get-value (a b c))")?;
    assert_eq!(
        out.trim(),
        "sat\n((x 4) (y 5) (a 20) (b 80) (c true) ((* a y) 100) ((div b 3) 26) ((ite c b a) 80))\nsat\n((a 20) (b 80) (c true))\nunsat\nsat\n((a 20) (b 80) (c true))"
    );
    Ok(())
}

#[test]
fn a_large_unused_definition_cannot_hide_a_small_value() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const x Int)(declare-const y Int)
      (define-fun large () Int (* x x))
      (define-fun small () Int (* y y))
      (assert (= x 100000000000000000000))
      (assert (= y 7))
      (check-sat)
      (get-value (y small))
      (get-value (large))
      (get-value (small))")?;
    let lines = out.lines().collect::<Vec<_>>();
    assert_eq!(lines.len(), 4, "{out}");
    assert_eq!(lines[0], "sat");
    assert_eq!(lines[1], "((y 7) (small 49))");
    assert!(lines[2].starts_with("(error "), "{out}");
    assert_eq!(lines[3], "((small 49))");
    Ok(())
}
