#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};
fn run(script: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), script, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn product_arguments_constrain_functions_even_outside_comparisons() -> Result<(), Error> {
    let out = run("(set-logic QF_UFNIA)
      (declare-const x Int) (declare-const y Int)
      (declare-fun f (Int) Int)
      (assert (= x 3)) (assert (= y 4))
      (assert (= (f (* x y)) 7))
      (check-sat)
      (get-value ((f 12) (f (* y x))))
      (push 1)
      (assert (= (f 12) 8))
      (check-sat)
      (pop 1)
      (check-sat)
      (get-value ((f 12)))")?;
    assert_eq!(
        out.trim(),
        "sat\n(((f 12) 7) ((f (* y x)) 7))\nunsat\nsat\n(((f 12) 7))"
    );
    Ok(())
}

#[test]
fn product_factors_must_survive_function_model_completion() -> Result<(), Error> {
    let out = run("(set-logic QF_UFNIA)
      (declare-const x Int) (declare-fun f (Int) Int)
      (assert (= (* x x) 4))
      (assert (and (= (f x) 0) (= (f 2) 1)))
      (check-sat)
      (get-value (x (f x) (f 2)))
      (check-sat-assuming ((= (f (- 2)) 1)))")?;
    assert_eq!(out.trim(), "sat\n((x (- 2)) ((f x) 0) ((f 2) 1))\nunsat");
    Ok(())
}

#[test]
fn function_results_in_products_keep_congruence() -> Result<(), Error> {
    let out = run("(set-logic QF_UFNIA)
      (declare-const x Int) (declare-const y Int)
      (declare-fun f (Int) Int)
      (assert (= x y))
      (assert (= (* (f x) (f x)) 9))
      (check-sat-assuming ((= (f y) 4)))
      (check-sat-assuming ((= (f y) 3)))
      (get-value ((f x) (* (f y) (f x))))")?;
    assert_eq!(out.trim(), "unsat\nsat\n(((f x) 3) ((* (f y) (f x)) 9))");
    Ok(())
}

#[test]
fn signed_symbolic_divisors_use_euclidean_remainders() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const x Int) (declare-const d Int)
      (assert (= x (- 17)))
      (define-fun q () Int (div x d))
      (define-fun r () Int (mod x d))
      (check-sat-assuming ((= d 5)))
      (get-value (q r (div x d) (mod x d)))
      (check-sat-assuming ((= d (- 5))))
      (get-value (q r (div x d) (mod x d)))
      (check-sat-assuming ((= d 5) (= q (- 3))))
      (check-sat-assuming ((= d (- 5)) (= r (- 2))))")?;
    assert_eq!(
        out.trim(),
        "sat\n((q (- 4)) (r 3) ((div x d) (- 4)) ((mod x d) 3))\nsat\n((q 4) (r 3) ((div x d) 4) ((mod x d) 3))\nunsat\nunsat"
    );
    Ok(())
}

#[test]
fn zero_division_uses_distinct_congruent_tables() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const x Int) (declare-const y Int)
      (assert (= x 7))
      (assert (= (div x 0) 9))
      (assert (= (mod x 0) (- 4)))
      (assert (= (div 8 0) 11))
      (check-sat)
      (get-value ((div 7 0) (mod 7 0) (div 8 0)))
      (push 1)
      (assert (= y x)) (assert (distinct (div y 0) 9))
      (check-sat)
      (pop 1)
      (check-sat-assuming ((= y 7) (distinct (mod y 0) (- 4))))
      (check-sat)
      (get-value ((div (* x 1) 0) (mod 7 0)))")?;
    assert_eq!(
        out.trim(),
        "sat\n(((div 7 0) 9) ((mod 7 0) (- 4)) ((div 8 0) 11))\nunsat\nunsat\nsat\n(((div (* x 1) 0) 9) ((mod 7 0) (- 4)))"
    );
    Ok(())
}

#[test]
fn zero_divisor_and_user_function_names_are_disjoint() -> Result<(), Error> {
    let out = run("(set-logic QF_UFNIA)
      (declare-const d Int) (declare-fun Div (Int Int) Int)
      (assert (= d 0)) (assert (= (Div 2 d) 3))
      (assert (= (div 2 d) 4))
      (check-sat)
      (get-value ((Div 2 0) (div 2 0)))
      (check-sat-assuming ((distinct (div 2 0) 4)))")?;
    assert_eq!(out.trim(), "sat\n(((Div 2 0) 3) ((div 2 0) 4))\nunsat");
    Ok(())
}

#[test]
fn congruent_polynomials_have_equal_remainders_only_under_the_matching_guard() -> Result<(), Error>
{
    let out = run("(set-logic QF_NIA)
      (declare-const d Int) (declare-const x Int) (declare-const y Int)
      (define-fun f ((a Int)) Int (ite (= d 0) 99 (mod a d)))
      (check-sat-assuming ((distinct d 0) (distinct (mod (* x y) d) (mod (* (f x) y) d))))
      (check-sat-assuming ((distinct d 0) (distinct (mod (+ x (* y d)) d) (mod x d))))
      (check-sat-assuming ((= d 0) (= x 5) (= y 3) (= (mod 15 0) 1) (= (mod 297 0) 0)
                           (distinct (mod (* x y) d) (mod (* (f x) y) d))))
      (get-value (x y d (mod 15 d) (mod 297 d)))
      (check-sat-assuming ((= d (- 2)) (= x (- 5)) (= y 3) (= (mod (+ x (* y d)) d) 1)))
      (check-sat-assuming ((= d 2) (= x 7)
                           (distinct (mod (ite (= d 2) 0 (mod x d)) d) (mod x d))))
      (check-sat-assuming ((= d 3) (= x 7)
                           (distinct (mod (mod x d) 2) (mod x 2))))")?;
    assert_eq!(
        out.trim(),
        "unsat\nunsat\nsat\n((x 5) (y 3) (d 0) ((mod 15 d) 1) ((mod 297 d) 0))\nsat\nsat\nunsat"
    );
    Ok(())
}

#[test]
fn residue_representatives_and_conditional_columns_roll_back() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const x Int) (declare-const d Int) (declare-const b Bool)
      (assert (= d 5))
      (push 1)
      (assert (= (ite b (+ x 1) (mod x d)) 4))
      (assert (= (mod x d) 4))
      (check-sat)
      (pop 1)
      (assert (not b)) (assert (= x 7))
      (declare-const y Int)
      (assert (= y 10))
      (assert (= (ite b (+ x 1) (mod x d)) 2))
      (check-sat)
      (get-value (x d y (ite b (+ x 1) (mod x d))))
      (push 1)
      (assert (distinct (mod (+ x (* d y)) d) 2))
      (check-sat)
      (pop 1)
      (check-sat)")?;
    assert_eq!(
        out.trim(),
        "sat\nsat\n((x 7) (d 5) (y 10) ((ite b (+ x 1) (mod x d)) 2))\nunsat\nsat"
    );
    Ok(())
}

#[test]
fn a_weaker_upper_bound_keeps_a_feasible_alternative() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const x Int) (declare-const y Int)
      (assert (<= 1 x)) (assert (<= x 4)) (assert (<= 0 y)) (assert (<= y 3))
      (assert (or (and (<= x 3) (= y 2)) (= y 0)))
      (assert (= (* x y) 4))
      (check-sat)
      (get-value (x y))
      (check-sat-assuming ((>= x 4)))")?;
    assert_eq!(out.trim(), "sat\n((x 2) (y 2))\nunsat");
    Ok(())
}

#[test]
fn choice_keys_preserve_both_mixed_sorts_and_scope() -> Result<(), Error> {
    let out = run("(set-logic QF_LIRA)
      (declare-const b Bool)
      (push 1)
      (assert (= (ite b 1.0 2.0) 2.0))
      (check-sat)
      (pop 1)
      (declare-const x Int)
      (assert (= x 0))
      (assert (= (ite b 1.0 2.0) 1.0))
      (assert (= (mod (ite b 1 2) 2) 1))
      (check-sat)
      (get-value (x b (ite b 1 2) (ite b 1.0 2.0)))
      (check-sat-assuming ((not b)))")?;
    assert_eq!(
        out.trim(),
        "sat\nsat\n((x 0) (b true) ((ite b 1 2) 1) ((ite b 1.0 2.0) 1.0))\nunsat"
    );
    Ok(())
}

#[test]
fn residue_degree_limit_does_not_merge_truncated_polynomials() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const x Int) (declare-const d Int)
      (define-fun square ((v Int)) Int (* v v))
      (define-fun p () Int (square (square (square (square x)))))
      (assert (= x 2)) (assert (= d 3))
      (assert (distinct (mod p d) (mod 0 d)))
      (check-sat)
      (get-value (p (mod p d)))")?;
    assert_eq!(out.trim(), "sat\n((p 65536) ((mod p d) 1))");
    Ok(())
}

#[test]
fn hidden_quotients_can_be_chosen_only_while_unobserved() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const x Int) (declare-const d Int)
      (assert (and (>= x (- 3)) (<= x 4) (>= d (- 2)) (<= d 3)))
      (define-fun r () Int (mod x d))
      (assert (=> (= d 0) (= r 17)))
      (check-sat-assuming ((distinct d 0) (or (< r 0) (>= r (abs d)))))
      (check-sat-assuming ((= d 0) (= x 2)))
      (get-value (x d r))
      (push 1)
      (assert (= d 0))
      (assert (= (div 2 0) 37))
      (check-sat-assuming ((= x 2)))
      (get-value (r (div x d) (div 2 d) (mod x 0)))
      (pop 1)
      (check-sat-assuming ((= d 0) (= (div x d) (- 9))))
      (get-value (r (div x d)))
      (check-sat-assuming ((= d 1) (= r 0)))")?;
    assert_eq!(
        out.trim(),
        "unsat\nsat\n((x 2) (d 0) (r 17))\nsat\n((r 17) ((div x d) 37) ((div 2 d) 37) ((mod x 0) 17))\nsat\n((r 17) ((div x d) (- 9)))\nsat"
    );
    Ok(())
}

#[test]
fn quotients_and_consecutive_multiples_follow_the_sign_of_the_divisor() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const x Int) (declare-const y Int) (declare-const d Int)
      (assert (< x y))
      (define-fun a () Int (div x d))
      (define-fun b () Int (div y d))
      (check-sat-assuming ((> d 0) (> a b)))
      (check-sat-assuming ((< d 0) (< a b)))
      (check-sat-assuming ((= d 0) (< a b)))
      (check-sat-assuming ((> d 1) (= a b)))
      (check-sat-assuming ((< d (- 1)) (= a b)))")?;
    assert_eq!(out.trim(), "unsat\nunsat\nsat\nsat\nsat");
    Ok(())
}

#[test]
fn reciprocal_bounds_require_positive_divisors() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const a Int) (declare-const b Int) (declare-const n Int)
      (define-fun p () Bool (<= b (div n a)))
      (define-fun q () Bool (<= a (div n b)))
      (check-sat-assuming ((> a 0) (> b 0) (xor p q)))
      (check-sat-assuming ((= a 0) (= b 2) (= n 3) (xor p q)))
      (check-sat-assuming ((= a (- 1)) (= b 2) (= n 3) (xor p q)))
      (check-sat-assuming ((>= n 0) (> a 0) (> b a) (> (div n b) (div n a))))
      (check-sat-assuming ((= n (- 7)) (= a 1) (= b 2) (> (div n b) (div n a))))")?;
    assert_eq!(out.trim(), "unsat\nsat\nsat\nunsat\nsat");
    Ok(())
}

#[test]
fn reduced_factor_cuts_keep_their_equality_and_range_conditions() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const a Int) (declare-const b Int)
      (declare-const t Int) (declare-const m Int)
      (define-fun x () Int (* b a))
      (define-fun s () Int (mod a m))
      (define-fun y () Int (mod (* b t) m))
      (assert (distinct x y))
      (check-sat-assuming ((<= 0 x) (< x m) (= t s)))
      (check-sat-assuming ((= a 4) (= b 3) (= m 5) (= t s)))
      (check-sat-assuming ((= a 1) (= b 2) (= m 5) (= t 2)))
      (check-sat-assuming ((= a (- 2)) (= b 1) (= m 5) (= t s)))")?;
    assert_eq!(out.trim(), "unsat\nsat\nsat\nsat");
    Ok(())
}

#[test]
fn a_private_division_table_does_not_enable_user_functions() -> Result<(), Error> {
    let out = run("(set-logic QF_NIA)
      (declare-const d Int) (assert (= (mod 11 d) 1))
      (declare-fun f (Int) Int)
      (check-sat-assuming ((= d 5)))
      (get-value ((mod 11 d) (div 11 d)))")?;
    assert!(out.starts_with("(error "), "{out}");
    assert!(
        out.trim().ends_with("sat\n(((mod 11 d) 1) ((div 11 d) 2))"),
        "{out}"
    );
    Ok(())
}

#[test]
fn product_arguments_track_witness_changes_and_reused_columns() -> Result<(), Error> {
    let out = run("(set-logic QF_UFNIA)
      (declare-const x Int) (declare-fun f (Int) Int)
      (define-fun y () Int (* x x))
      (assert (= (f y) 12))
      (check-sat-assuming ((= x 2)))
      (get-value (x y (f 4)))
      (check-sat-assuming ((= x 3)))
      (get-value (x y (f 9)))
      (push 1)
      (assert (= x 5))
      (define-fun p () Int (* x y))
      (assert (= (f p) 6))
      (check-sat)
      (get-value (y p (f 125)))
      (pop 1)
      (define-fun z () Int (* y y))
      (assert (= (f z) 7))
      (check-sat-assuming ((= x 2)))
      (get-value (x y z (f 16) (f (* 4 4))))
      (check-sat-assuming ((= x 1)))")?;
    assert_eq!(
        out.trim(),
        "sat\n((x 2) (y 4) ((f 4) 12))\nsat\n((x 3) (y 9) ((f 9) 12))\nsat\n((y 25) (p 125) ((f 125) 6))\nsat\n((x 2) (y 4) (z 16) ((f 16) 7) ((f (* 4 4)) 7))\nunsat"
    );
    Ok(())
}

#[test]
fn unused_overflow_does_not_block_later_product_arguments() -> Result<(), Error> {
    let out = run("(set-logic QF_UFNIA)
      (declare-const x Int) (declare-const y Int) (declare-fun f (Int) Int)
      (define-fun unused () Int (* x x))
      (assert (= x 100000000000000000000)) (assert (= y 3))
      (assert (= (f (* y y)) 7))
      (check-sat)
      (get-value (x y (f 9)))
      (check-sat-assuming ((distinct (f 9) 7)))")?;
    assert_eq!(
        out.trim(),
        "sat\n((x 100000000000000000000) (y 3) ((f 9) 7))\nunsat"
    );
    Ok(())
}

#[test]
fn product_function_refinement_respects_query_limits() -> Result<(), Error> {
    let mut cfg = Config::default();
    cfg.prove.max_propagations = 1;
    let mut out = String::new();
    smtlib::run(
        &mut Context::new(),
        "(set-logic QF_UFNIA)
      (declare-const x Int) (declare-fun f (Int) Int)
      (assert (= (f (* x x)) 5))
      (check-sat)
      (check-sat-assuming ((= (f 4) 1) (= x 2)))",
        &cfg,
        &mut out,
    )?;
    assert_eq!(out.trim(), "unknown\nunknown");
    Ok(())
}
