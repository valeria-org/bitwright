//! Exact linear arithmetic in SMT-LIB sessions.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn run(s: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn mirrored_extrema_respect_guard_offsets_and_scopes() -> Result<(), Error> {
    let out = run("(set-logic QF_LRA)
        (declare-const x Real)
        (declare-const y Real)
        (declare-const lo Real)
        (declare-const hi Real)
        (declare-const near Real)
        (assert (= lo (ite (<= x y) x y)))
        (assert (= hi (ite (not (<= x y)) x y)))
        (assert (= near (ite (<= (+ x 2) y) x y)))
        (push 1)
        (assert (= x 1))
        (assert (= y 2))
        (check-sat)
        (get-value (lo hi near))
        (check-sat-assuming ((distinct lo (ite (< y x) y x))))
        (pop 1)
        (push 1)
        (assert (= x 3))
        (assert (= y (- 2)))
        (check-sat)
        (get-value (lo hi near))
        (check-sat-assuming ((distinct hi (ite (< x y) y x))))
        (pop 1)
        (check-sat-assuming ((= x y) (distinct lo hi)))
        (reset-assertions)
        (assert (= x 5))
        (assert (= y 3))
        (assert (= lo (ite (< y x) y x)))
        (assert (= hi (ite (>= y x) y x)))
        (check-sat)
        (get-value (lo hi))
        (push 1)
        (assert (distinct
            (ite (<= (+ x 1) (- y 2)) (+ x 1) (- y 2))
            (ite (< (- (* 2 y) 4) (+ (* 2 x) 2)) (- y 2) (+ x 1))))
        (check-sat)
        (pop 1)
        (check-sat)")?;
    assert_eq!(
        out,
        "sat\n\
        ((lo 1.0) (hi 2.0) (near 2.0))\n\
        unsat\n\
        sat\n\
        ((lo (- 2.0)) (hi 3.0) (near (- 2.0)))\n\
        unsat\n\
        unsat\n\
        sat\n\
        ((lo 3.0) (hi 5.0))\n\
        unsat\n\
        sat\n"
    );
    Ok(())
}

#[test]
fn integer_splits_exclude_fractional_feasibility_and_are_scoped() -> Result<(), Error> {
    let out = run("(set-logic QF_LIA)
        (declare-const x Int) (declare-const y Int)
        (assert (! (= (+ x y) 4) :named lhs))
        (push 1) (assert (! (= (- x (* 3 y)) 2) :named rhs))
        (check-sat) (get-unsat-core)
        (pop 1)
        (assert (= (- x (* 3 y)) 0)) (check-sat)
        (get-value (x y (+ x y) (* 2 x 3)))
        (check-sat-assuming ((not (= (* 2 x) 6))))
        (get-unsat-assumptions)
        (check-sat)")?;
    assert_eq!(
        out,
        "unsat\n(lhs rhs)\nsat\n((x 3) (y 1) ((+ x y) 4) ((* 2 x 3) 18))\nunsat\n((not (= (* 2 x) 6)))\nsat\n"
    );
    Ok(())
}

#[test]
fn round_negative_bounds_inwards_for_strict_and_reversed_comparisons() -> Result<(), Error> {
    let out = run("(set-logic QF_LIA)
        (declare-const x Int) (declare-const y Int)
        (assert (= (+ x (* 2 y)) (- 1)))
        (assert (< (* (- 4) x) 5))
        (assert (>= 3 (* 4 x)))
        (check-sat) (get-value (x y))
        (push 1) (assert (not (< (- 4) (* 4 x)))) (check-sat) (pop 1)
        (assert (> (* 4 x) (- 4))) (check-sat)")?;
    assert_eq!(out, "sat\n((x (- 1)) (y 0))\nsat\nunsat\n");
    Ok(())
}

#[test]
fn strict_reals_have_exact_rational_witnesses_and_no_tolerance() -> Result<(), Error> {
    let out = run("(set-logic QF_LRA)
        (declare-const x Real) (declare-const y Real)
        (assert (< (* 3 x) 1)) (assert (> x 0))
        (assert (= (+ x (* 2 y)) (/ 10 3)))
        (assert (< (- 1 (* 3 x)) 0.000000000000000000001))
        (check-sat)
        (get-value ((+ x (* 2 y)) (< (* 3 x) 1) (> x 0) (> y (/ 3 2))))
        (push 1) (assert (<= y 1.5)) (check-sat) (pop 1)
        (assert (<= x 0.33333333333333333333)) (check-sat)")?;
    assert_eq!(
        out,
        "sat\n(((+ x (* 2 y)) (/ 10.0 3.0)) ((< (* 3 x) 1) true) ((> x 0) true) ((> y (/ 3 2)) true))\nunsat\nunsat\n"
    );
    Ok(())
}

#[test]
fn conditionals_are_definitions_and_value_queries_do_not_change_models() -> Result<(), Error> {
    let out = run("(set-logic QF_LIA)
        (declare-const x Int) (declare-const y Int) (declare-const p Bool)
        (define-fun choose ((c Bool) (a Int)) Int (ite c (+ a 2) (- a)))
        (assert (= (+ x y) 7))
        (assert (= (choose p x) 5))
        (check-sat-assuming (p)) (get-model)
        (get-value ((choose (< x y) x) (ite (<= x 2) 12 (* 2 y)) x y))
        (get-model)
        (check-sat-assuming ((not p))) (get-value (x y (choose p x)))")?;
    let (a, rest) = out
        .strip_prefix("sat\n")
        .unwrap()
        .split_once("\n(((choose")
        .unwrap();
    let (values, b) = rest.split_once('\n').unwrap();
    assert_eq!(
        values,
        " (< x y) x) 5) ((ite (<= x 2) 12 (* 2 y)) 8) (x 3) (y 4))"
    );
    assert_eq!(a.matches("define-fun").count(), 3);
    assert_eq!(
        b,
        format!("{a}\nsat\n((x (- 5)) (y 12) ((choose p x) 5))\n")
    );
    Ok(())
}

#[test]
fn linear_normalization_handles_deep_sums_and_catches_bad_arities() -> Result<(), Error> {
    let n = 8192;
    let s = format!(
        "(set-logic QF_LIA) (declare-const x Int)
        (assert (= {}0{} {n})) (check-sat) (get-value (x))",
        "(+ x ".repeat(n),
        ")".repeat(n)
    );
    assert_eq!(run(&s)?, "sat\n((x 1))\n");
    for term in [
        "(* x x)",
        "(ite true x false)",
        "(+ 1 (+ x))",
        "(* 1 (* x))",
        "(+ 1.0 x)",
    ] {
        let s = format!(
            "(set-logic QF_LIA) (declare-const x Int) (assert (= x 4)) (check-sat)
            (assert (= {term} 2)) (get-value (x))"
        );
        let out = run(&s)?;
        assert!(
            out.starts_with("sat\n(error ") && out.ends_with("((x 4))\n"),
            "{term} {out}"
        );
    }
    Ok(())
}

#[test]
fn signed_euclidean_division_shares_a_scoped_definition() -> Result<(), Error> {
    let out = run("(set-logic QF_LIA)
        (declare-const x Int)
        (assert (= x (- 17)))
        (check-sat)
        (get-value ((div x 5) (div x (- 5)) (mod x 5) (mod x (- 5))
                    ((_ divisible 5) x) ((_ divisible 17) x) (abs x) (div x 2 3)))
        (push 1)
        (assert (= (mod x 5) 3))
        (assert (= (+ (* (- 5) (div x (- 5))) (mod x 5)) x))
        (check-sat)
        (assert ((_ divisible 5) x)) (check-sat)
        (pop 1)
        (check-sat-assuming (((_ divisible 17) x)))
        (get-value ((mod (+ x 34) (- 17)) (div (abs x) (- 7))))
        (assert (= (mod x 5) 2)) (check-sat)")?;
    assert_eq!(
        out,
        concat!(
            "sat\n(((div x 5) (- 4)) ((div x (- 5)) 4) ((mod x 5) 3) ",
            "((mod x (- 5)) 3) (((_ divisible 5) x) false) (((_ divisible 17) x) true) ",
            "((abs x) 17) ((div x 2 3) (- 3)))\nsat\nunsat\nsat\n",
            "(((mod (+ x 34) (- 17)) 0) ((div (abs x) (- 7)) (- 2)))\nunsat\n"
        )
    );
    Ok(())
}

#[test]
fn integer_term_errors_query_rollback_and_reset_leave_no_stale_quotient() -> Result<(), Error> {
    let out = run("(set-logic QF_LIA)
        (declare-const x Int)
        (assert (= x 5)) (check-sat)
        (assert (= (+ (mod x 4) (div x 0)) 4))
        (get-value (x (div x 4)))
        (assert (= (mod x 4) 1)) (check-sat)
        (reset-assertions) (assert (= x 8))
        (assert (= (mod x 4) 1)) (check-sat)
        (reset) (set-logic QF_LIA)
        (declare-const x Int)
        (assert (= x 8)) (assert (= (div x 4) 2))
        (check-sat) (get-model)")?;
    assert!(out.starts_with("sat\n(error "), "{out}");
    assert!(
        out.ends_with("((x 5) ((div x 4) 1))\nsat\nunsat\nsat\n(\n  (define-fun x () Int 8)\n)\n"),
        "{out}"
    );
    for term in [
        "(abs x 2)",
        "(div x)",
        "(mod x 0)",
        "(mod x 2 3)",
        "(div x x)",
        "((_ divisible 0) x)",
    ] {
        let text = run(&format!(
            "(set-logic QF_LIA)(declare-const x Int)
            (assert (= x 1))(check-sat)(get-value ({term}))(get-value (x))"
        ))?;
        assert!(
            text.starts_with("sat\n(error ") && text.ends_with("((x 1))\n"),
            "{term} {text}"
        );
    }
    Ok(())
}

#[test]
fn unbounded_linear_equations_are_solved_over_integers() -> Result<(), Error> {
    let out = run("(set-logic QF_LIA)
        (declare-const x Int) (declare-const y Int) (declare-const z Int)
        (assert (= (+ (* 3 x) (* 5 y)) z))
        (assert (= (- (* 7 x) (* 3 y)) 16))
        (push 1) (assert (= z 1)) (check-sat) (pop 1)
        (assert (= z 32)) (check-sat) (get-value (x y z))
        (reset-assertions)
        (assert (= (mod x 6) 2)) (assert (= (mod x 9) 4))
        (check-sat)")?;
    assert_eq!(out, "unsat\nsat\n((x 4) (y 4) (z 32))\nunsat\n");
    Ok(())
}

#[test]
fn integer_search_escapes_unbounded_fractional_branches() -> Result<(), Error> {
    let mut cfg = Config::default();
    cfg.prove.max_propagations = 25_000;
    cfg.prove.max_conflicts = 100;
    for predicate in [
        "(ite p (= (- 7) (- (* 3 x) (* 2 y))) (<= 2 (div y 3)))",
        "(= (<= (- 5) (ite p (div z 2) (mod x 2))) (>= 5 (- (* 3 z) (* 2 y))))",
        "(and (= 74 (- (* (- 8) x) (* (- 7) y)))
              (= (- 59) (- (* 9 z) (* (- 7) y))) (>= (div y 9) (- 1)))",
    ] {
        let script = format!(
            "(set-logic QF_LIA)
            (declare-const x Int) (declare-const y Int) (declare-const z Int)
            (declare-const p Bool) (assert {predicate}) (check-sat)"
        );
        let mut out = String::new();
        smtlib::run(&mut Context::new(), &script, &cfg, &mut out)?;
        assert_eq!(out, "sat\n", "{predicate}");
    }
    Ok(())
}

#[test]
fn integer_cuts_are_conditional_on_their_boolean_branch() -> Result<(), Error> {
    for guard in ["p", "(not p)"] {
        let script = format!(
            "(set-logic QF_LIA)
            (declare-const x Int) (declare-const y Int) (declare-const p Bool)
            (assert (= (- x y) 0))
            (assert (ite {guard} (= (+ x y) 1) (= (+ x y) 6)))
            (check-sat) (get-value (x y))
            (check-sat-assuming ({guard}))
            (check-sat) (get-value (x y))"
        );
        let out = run(&script)?;
        assert_eq!(out, "sat\n((x 3) (y 3))\nunsat\nsat\n((x 3) (y 3))\n");
    }
    Ok(())
}

#[test]
fn equations_propagate_exact_fractions_under_temporary_assumptions() -> Result<(), Error> {
    let out = run("(set-logic QF_LRA)
        (declare-const x Real)
        (declare-const y Real)
        (declare-const z Real)
        (assert (= (+ x (* 3 y)) 2))
        (assert (= (+ y z) 0))
        (assert (= x 1))
        (check-sat)
        (get-value (x y z))
        (check-sat-assuming ((>= z 0)))
        (get-unsat-assumptions)
        (check-sat)
        (get-value (y z))
        (push 1)
        (assert (< y (/ 1 3)))
        (check-sat)
        (pop 1)
        (check-sat)")?;
    assert_eq!(
        out.trim(),
        "sat\n((x 1.0) (y (/ 1.0 3.0)) (z (- (/ 1.0 3.0))))\nunsat\n((>= z 0))\nsat\n((y (/ 1.0 3.0)) (z (- (/ 1.0 3.0))))\nunsat\nsat"
    );
    Ok(())
}

#[test]
fn finite_domains_require_integrality_and_leave_open_branches_to_search() -> Result<(), Error> {
    let out = run("(set-logic QF_LIA)
        (declare-const x Int)
        (declare-const y Int)
        (declare-const z Int)
        (declare-const p Bool)
        (assert (= x 3))
        (assert (or (= y 1) (= y 2)))
        (assert (= (* 2 z) (+ x y)))
        (check-sat)
        (get-value (x y z))
        (check-sat-assuming ((= y 2)))
        (check-sat-assuming ((not (= z 2))))
        (check-sat)
        (push 1)
        (assert (ite p (= y 2) (= z 2)))
        (check-sat)
        (get-value (z p))
        (pop 1)
        (reset)
        (set-logic QF_LIA)
        (declare-const x Int)
        (declare-const y Int)
        (assert (= (+ x y) 4))
        (assert (> x 3))
        (check-sat)
        (check-sat-assuming ((> y 1)))
        (check-sat)")?;
    assert_eq!(
        out.trim(),
        "sat\n((x 3) (y 1) (z 2))\nunsat\nunsat\nsat\nsat\n((z 2) (p false))\nsat\nunsat\nsat"
    );
    Ok(())
}

#[test]
fn flat_comparisons_keep_strictness_and_coalesce_duplicate_columns() -> Result<(), Error> {
    let out = run("(set-logic QF_LRA)
        (declare-const x Real) (declare-const y Real)
        (assert (>= (+ (* 2.5 x) (* x (- 2.5)) (* y 1.5)) 3.0))
        (assert (<= y 2)) (check-sat) (get-value (y))
        (push 1) (assert (< (+ x y (* (- 1) x)) 2.0)) (check-sat) (pop 1)
        (assert (> (+ x x (* (- 2) x)) (- 1.0))) (check-sat)
        (assert (< (* 0 x) 0)) (check-sat)")?;
    assert_eq!(out, "sat\n((y 2.0))\nunsat\nsat\nunsat\n");
    Ok(())
}

#[test]
fn assertion_temporaries_do_not_replace_quotients_or_declarations() -> Result<(), Error> {
    let out = run("(set-logic QF_LIA)
        (declare-const x Int)
        (assert (= (div x 3) 2))
        (assert (= (+ (* x 2) (* x (- 1))) 7))
        (define-fun y () Int (+ (* x 2) 1))
        (check-sat) (get-value (x y (div x 3) (mod x 3)))
        (push 1) (assert (= (mod x 3) 2)) (check-sat) (pop 1)
        (assert (let ((x 9)) (>= (* 2 x) 18)))
        (check-sat) (get-value (y (div x 3)))")?;
    assert_eq!(
        out,
        "sat\n((x 7) (y 15) ((div x 3) 2) ((mod x 3) 1))\nunsat\nsat\n((y 15) ((div x 3) 2))\n"
    );
    Ok(())
}

#[test]
fn guarded_bounds_apply_to_an_entire_linear_form() -> Result<(), Error> {
    for (logic, sort) in [("QF_LIA", "Int"), ("QF_LRA", "Real")] {
        let mut s = format!(
            "(set-logic {logic})(declare-const x0 {sort})(declare-const y {sort})
            (assert (= x0 0))(assert (= y 0))"
        );
        for i in 0..32 {
            let j = i + 1;
            s += &format!(
                "(declare-const x{j} {sort})(declare-const b{i} Bool)
                (assert (or b{i} (= x{j} (+ y x{i} 1))))
                (assert (or (not b{i}) (= x{j} (+ y x{i} 3))))"
            );
        }
        s += "(assert (>= x32 94))
            (check-sat)
            (check-sat-assuming ((not b1) (not b2)))
            (check-sat-assuming ((not b2)))
            (check-sat-assuming ((> x32 96)))";
        assert_eq!(run(&s)?, "sat\nunsat\nsat\nunsat\n");
    }
    Ok(())
}

#[test]
fn shared_activation_limits_follow_scopes_and_assumptions() -> Result<(), Error> {
    let out = run("(set-logic QF_LRA)
         (declare-const a Bool)
         (declare-const b Bool)
         (declare-const c Bool)
         (declare-const d Bool)
         (declare-const x Real)
         (declare-const y Real)
         (declare-const z Real)
         (declare-const t Real)
         (declare-const k Real)
         (assert (=> a (= x 1)))
         (assert (=> (not a) (= x 0)))
         (assert (=> b (= y 1)))
         (assert (=> (not b) (= y 0)))
         (assert (=> c (= z 1)))
         (assert (=> (not c) (= z 0)))
         (assert (=> d (= t 1)))
         (assert (=> (not d) (= t 0)))
         (assert (<= (+ x z) 1))
         (assert (<= (+ y t) 1))
         (assert (>= (+ x y) k))
         (assert (>= (+ z (* 2 t)) k))
         (push 1)
         (assert (! (>= k 2) :named quota))
         (check-sat)
         (get-unsat-core)
         (pop 1)
         (assert (= k 1))
         (check-sat)
         (get-value ((>= (+ x y) k) (>= (+ z (* 2 t)) k) (= a (= x 1)) (= d (= t 1))))
         (push 1)
         (assert (> (+ x y) k))
         (check-sat)
         (pop 1)
         (check-sat-assuming (a d))
         (check-sat-assuming (a c))
         (check-sat)")?;
    assert_eq!(
        out,
        concat!(
            "unsat\n(quota)\nsat\n",
            "(((>= (+ x y) k) true) ((>= (+ z (* 2 t)) k) true) ",
            "((= a (= x 1)) true) ((= d (= t 1)) true))\n",
            "unsat\nsat\nunsat\nsat\n",
        )
    );
    Ok(())
}
