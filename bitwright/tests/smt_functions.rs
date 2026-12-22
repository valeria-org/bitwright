//! Ground uninterpreted functions in numeric SMT-LIB sessions.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn run(s: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn congruence_uses_numeric_values_and_propagates_through_nested_calls() -> Result<(), Error> {
    for (logic, sort) in [
        ("QF_UFIDL", "Int"),
        ("QF_UFLIA", "Int"),
        ("QF_UFLRA", "Real"),
    ] {
        let out = run(&format!(
            "(set-logic {logic})
            (declare-const x {sort}) (declare-const y {sort})
            (declare-fun f ({sort}) {sort}) (declare-fun g ({sort} Bool) Bool)
            (assert (! (= (g (f (+ x 1)) (< x y)) true) :named yes))
            (assert (! (not (g (f y) true)) :named no))
            (check-sat)
            (push 1) (assert (! (= y (+ x 1)) :named link))
            (check-sat) (get-unsat-core)
            (pop 1) (check-sat)
            (check-sat-assuming ((= (+ x 1) y))) (get-unsat-assumptions)
            (check-sat)"
        ))?;
        let lines: Vec<_> = out.lines().collect();
        assert_eq!(lines.len(), 7, "{logic}: {out}");
        assert_eq!(&lines[..2], ["sat", "unsat"], "{logic}: {out}");
        assert!(
            ["yes", "no", "link"].iter().all(|n| lines[2].contains(n)),
            "{logic}: {out}"
        );
        assert_eq!(
            &lines[3..],
            ["sat", "unsat", "((= (+ x 1) y))", "sat"],
            "{logic}: {out}"
        );
    }
    Ok(())
}

#[test]
fn model_defaults_and_fresh_tuples_agree_for_numbers_and_predicates() -> Result<(), Error> {
    let out = run("(set-logic QF_UFLIA)
        (declare-fun f (Int Bool) Int) (declare-fun p (Int) Bool)
        (declare-fun unused (Bool) Int)
        (declare-const x Int)
        (assert (= x 4)) (assert (p 4)) (assert (= (f x (p x)) 7))
        (check-sat) (get-model)
        (get-value ((f (+ x 0) true) (p (+ x 1)) (f 4 false) (f 9 true) (unused true)))
        (get-value ((p x) (f (- 5 1) (= x 4)) (f x (not (p 9)))))
        (get-model) (check-sat)")?;
    assert!(
        out.contains("(define-fun unused ((x!0 Bool)) Int 0)"),
        "{out}"
    );
    assert!(
        out.contains("(ite (and (= x!0 4) (= x!1 true)) 7 0)"),
        "{out}"
    );
    assert!(out.contains("(((f (+ x 0) true) 7) ((p (+ x 1)) false) ((f 4 false) 0) ((f 9 true) 0) ((unused true) 0))"),"{out}");
    assert!(
        out.contains("(((p x) true) ((f (- 5 1) (= x 4)) 7) ((f x (not (p 9))) 7))"),
        "{out}"
    );
    let models: Vec<_> = out.lines().filter(|s| s.contains("define-fun")).collect();
    assert_eq!(models.len(), 8, "{out}");
    assert_eq!(models[..4], models[4..]);
    Ok(())
}

#[test]
fn exact_real_tuples_with_aliases_and_fractional_results() -> Result<(), Error> {
    let out = run("(set-logic QF_UFLRA)
        (define-sort R () Real)
        (declare-const a R) (declare-fun f (R) R)
        (define-fun offset ((x R)) R (f (+ x (/ 1 3))))
        (assert (= a (/ 1 3))) (assert (= (offset a) (/ (- 1) 7)))
        (check-sat) (get-value ((f (/ 4 6)) (offset (/ 2 6)) (f 0.6666)))
        (push 1) (assert (= (f (/ 2 3)) 0)) (check-sat)
        (pop 1) (check-sat)")?;
    assert!(out.starts_with("sat\n"), "{out}");
    assert_eq!(out.matches("(- (/ 1.0 7.0))").count(), 2, "{out}");
    assert!(out.ends_with("((f 0.6666) 0.0))\nunsat\nsat\n"), "{out}");
    Ok(())
}

#[test]
fn free_sorts_keep_their_identity_across_equality_ite_and_functions() -> Result<(), Error> {
    let out = run("(set-logic QF_UFLIA)
        (declare-sort |my sort| 0) (declare-const a |my sort|) (declare-const b |my sort|)
        (declare-fun f (|my sort|) Int) (declare-fun g (Int) |my sort|)
        (declare-const arg Int) (declare-const flag Bool)
        (assert (= (f a) 1)) (assert (= (f b) 2)) (assert (= arg 2))
        (assert (= (g arg) (ite flag a b))) (assert flag)
        (check-sat) (get-value ((= a b) (= a (g (+ 1 1))) (f (g 2)) (f b))) (get-model)
        (assert (= a b)) (check-sat)")?;
    assert!(
        out.starts_with("sat\n(((= a b) false) ((= a (g (+ 1 1))) true) ((f (g 2)) 1) ((f b) 2))"),
        "{out}"
    );
    assert!(
        out.contains("(define-fun a () |my sort| (as @bw!0!"),
        "{out}"
    );
    assert!(out.ends_with("unsat\n"), "{out}");
    Ok(())
}

#[test]
fn rejecting_an_application_does_not_change_the_model_or_congruence_set() -> Result<(), Error> {
    let out = run("(set-logic QF_UFLIA)
        (declare-sort A 0) (declare-sort B 0)
        (declare-const a A) (declare-const b B)
        (declare-fun f (Int) Int)
        (assert (= (f 0) 4)) (check-sat)
        (assert (= (f (f 2)) a))
        (assert (= (f 0) (f true)))
        (assert (= a b))
        (assert (<= a a))
        (assert (= (f a) 4))
        (get-value ((f 0) (f 2))) (check-sat)")?;
    assert_eq!(out.matches("(error").count(), 5, "{out}");
    assert!(out.ends_with("(((f 0) 4) ((f 2) 0))\nsat\n"), "{out}");
    Ok(())
}

#[test]
fn pushed_calls_rollback_and_reset_keeps_only_outer_functions() -> Result<(), Error> {
    let out = run("(set-logic QF_UFLIA)
        (declare-fun f (Int) Int) (declare-const x Int)
        (assert (= x 0)) (assert (= (f x) 4))
        (push 1) (declare-fun g (Int) Int)
        (assert (= (g x) 5)) (assert (distinct (f 0) 4)) (check-sat)
        (pop 1) (declare-fun g (Bool) Bool) (assert (g true))
        (check-sat) (get-value ((f 0) (g true) (g false)))
        (reset-assertions) (assert (= x 0)) (assert (= (f 0) 5))
        (check-sat) (get-value ((f x)))
        (reset) (set-logic QF_UFLRA)
        (declare-fun f (Real) Bool) (assert (f 0.5)) (check-sat)")?;
    assert_eq!(
        out,
        "unsat\nsat\n(((f 0) 4) ((g true) true) ((g false) false))\nsat\n(((f x) 5))\nsat\n"
    );
    Ok(())
}

#[test]
fn a_new_definition_requires_its_application_to_be_interpreted() -> Result<(), Error> {
    let out = run("(set-logic QF_UFLIA)
        (declare-fun f (Int) Int)
        (declare-const x Int)
        (assert (= x 3)) (assert (= (f x) 8)) (check-sat)
        (define-const alias Int (f 3))
        (get-value (alias (f 3) (f x))) (get-model)
        (check-sat) (get-value (alias (f 3) (f x)))")?;
    assert_eq!(out.matches("(error").count(), 2, "{out}");
    assert!(
        out.ends_with("sat\n((alias 8) ((f 3) 8) ((f x) 8))\n"),
        "{out}"
    );
    Ok(())
}

#[test]
fn pop_discards_interpreted_rows_before_reusing_a_name() -> Result<(), Error> {
    let out = run("(set-logic QF_UFLIA)
        (push 1) (declare-fun f (Int) Int) (assert (= (f 3) 9)) (check-sat)
        (pop 1) (declare-fun f (Bool Bool) Bool) (check-sat) (get-model)
        (get-value ((f true true)))")?;
    assert!(
        out.contains("(define-fun f ((x!0 Bool) (x!1 Bool)) Bool false)"),
        "{out}"
    );
    assert!(out.ends_with("(((f true true) false))\n"), "{out}");
    Ok(())
}

#[test]
fn explicit_tables_need_every_row_on_the_selected_path() -> Result<(), Error> {
    for (logic, sort) in [
        ("QF_UFIDL", "Int"),
        ("QF_UFLIA", "Int"),
        ("QF_UFLRA", "Real"),
    ] {
        let text = run(&format!(
            "(set-logic {logic})
        (declare-const x {sort}) (declare-const y {sort})
        (declare-fun f ({sort} {sort}) {sort})
        (assert (or (= x 1) (= x 2)))
        (assert (= y (ite (= x 1) 3 4)))
        (assert (= (f 1 3) 11)) (assert (= (f 2 3) 8))
        (assert (distinct (f x y) (ite (= x 1) 11 8)))
        (check-sat)
        (push 1) (assert (= (f 2 4) 8))
        (check-sat) (pop 1)
        (check-sat-assuming ((= x 1))) (check-sat-assuming ((= x 2)))
        (check-sat)"
        ))?;
        assert_eq!(text, "sat\nunsat\nunsat\nsat\nsat\n", "{logic}: {text}");
    }
    Ok(())
}

#[test]
fn a_disjunct_for_a_different_variable_does_not_close_a_domain() -> Result<(), Error> {
    let s = "(set-logic QF_UFLIA)
        (declare-const x Int) (declare-const y Int)
        (declare-fun f (Int) Int)
        (assert (or (= x 1) (= y 2)))
        (assert (= (f 1) 4)) (assert (= (f 2) 4))
        (assert (not (= (f x) 4))) (check-sat)
        (push 1) (assert (or (= x 1) (= x 2))) (check-sat)
        (pop 1) (check-sat)";
    assert_eq!(run(s)?, "sat\nunsat\nsat\n");
    Ok(())
}

#[test]
fn interpretation_limits_hide_incomplete_models() -> Result<(), Error> {
    let alias = "(set-logic QF_UFLIA) (declare-fun f (Int Int Int Int) Int)
        (define-const y Int (f 1 2 3 4)) (check-sat)";
    let conflict = "(set-logic QF_UFLIA)
        (declare-fun f (Int) Int) (declare-const x Int)
        (assert (= x 1)) (assert (= (f 1) 3))
        (assert (= (f x) 4)) (check-sat)";
    assert_eq!(run(alias)?, "sat\n");
    assert_eq!(run(conflict)?, "unsat\n");
    for (s, propagations, conflicts) in [(alias, 2, u64::MAX), (conflict, u64::MAX, 0)] {
        let mut cfg = Config::default();
        cfg.prove.max_propagations = propagations;
        cfg.prove.max_conflicts = conflicts;
        let mut cx = Context::new();
        let mut session = smtlib::Session::new(&mut cx, &cfg);
        let mut out = String::new();
        session.feed(s, &mut out)?;
        assert_eq!(out, "unknown\n");
        session.feed("(get-model)", &mut out)?;
        assert!(out.starts_with("unknown\n(error "), "{out}");
    }
    struct Expired;
    impl bitwright::engine::Clock for Expired {
        fn now_ticks(&self) -> u64 {
            0
        }
    }
    let mut out = String::new();
    smtlib::run_within(
        &mut Context::new(),
        conflict,
        &Config::default(),
        &Expired,
        0,
        &mut out,
    )?;
    assert_eq!(out, "unknown\n");
    Ok(())
}

#[test]
fn nested_aliases_disappear_after_an_assumption_expires() -> Result<(), Error> {
    for (logic, sort) in [
        ("QF_UFIDL", "Int"),
        ("QF_UFLIA", "Int"),
        ("QF_UFLRA", "Real"),
    ] {
        let nest = |v: &str| format!("{}{v}{}", "(f ".repeat(48), ")".repeat(48));
        let s = format!(
            "(set-logic {logic})
             (declare-const x {sort}) (declare-const y {sort})
             (declare-fun f ({sort}) {sort})
             (assert (distinct {} {}))
             (check-sat) (check-sat-assuming ((= x y))) (check-sat)
             (get-value ((= x y) (= (f x) (f y))))
             (check-sat-assuming ((= (f x) (f y)))) (check-sat)",
            nest("x"),
            nest("y")
        );
        let mut cfg = Config::default();
        cfg.prove.max_propagations = 250_000;
        let mut out = String::new();
        smtlib::run(&mut Context::new(), &s, &cfg, &mut out)?;
        assert_eq!(
            out, "sat\nunsat\nsat\n(((= x y) false) ((= (f x) (f y)) false))\nunsat\nsat\n",
            "{logic}"
        );
    }
    Ok(())
}

#[test]
fn translating_independent_arguments_preserves_strict_bounds_and_fixed_rows() -> Result<(), Error> {
    let s = "(set-logic QF_UFLRA)
        (declare-fun f (Real) Real)
        (declare-const x Real) (declare-const y Real)
        (declare-const a Real) (declare-const b Real)
        (assert (< (- x y) (/ 1 2))) (assert (> (- x y) (/ 1 3)))
        (assert (= (- a b) 4)) (assert (= a (- 7)))
        (assert (= (f (+ a b)) 5)) (assert (= (f a) 6))
        (assert (distinct (f x) (f y)))
        (assert (distinct (f (f x)) (f (f y))))
        (assert (distinct (f (f (f x))) (f (f (f y)))))
        (check-sat)
        (get-value ((< (- x y) (/ 1 2)) (> (- x y) (/ 1 3))
                    (= b (- 11)) (= (f (- 18)) 5) (= (f (- 7)) 6)))
        (check-sat-assuming ((= x y))) (check-sat)";
    let out = run(s)?;
    assert!(
        out.starts_with("sat\n") && out.ends_with("unsat\nsat\n"),
        "{out}"
    );
    assert_eq!(out.matches(" true)").count(), 5, "{out}");
    Ok(())
}

#[test]
fn distant_fixed_values_leave_room_for_later_arguments() -> Result<(), Error> {
    let s = "(set-logic QF_UFLIA)
        (declare-fun f (Int) Int)
        (declare-const a Int) (declare-const x Int) (declare-const y Int)
        (assert (= a 85070591730234615865843651857942052864))
        (assert (> (- x y) 4))
        (assert (distinct (f (f (f (f x)))) (f (f (f (f y))))))
        (check-sat)
        (push 1) (assert (= (f (* 2 x)) 0)) (check-sat)
        (pop 1) (check-sat)";
    assert_eq!(run(s)?, "sat\nsat\nsat\n");
    Ok(())
}

#[test]
fn keep_fixed_arguments_free_of_accidental_collisions() -> Result<(), Error> {
    for (a, arg) in [
        (i128::MAX - 1, i128::MAX.to_string()),
        (1, format!("(- {} (* {} y))", i128::MAX, i128::MAX - 2)),
    ] {
        let s = format!(
            "(set-logic QF_UFLIA)
            (declare-fun f (Int) Int)
            (declare-const a Int) (declare-const x Int) (declare-const y Int)
            (assert (= y 1)) (assert (= a {a}))
            (assert (= (f x) 0)) (assert (= (f {arg}) 1))
            (assert (= (f 20) 0)) (assert (= (f 21) 0)) (assert (= (f 22) 0))
            (assert (= (f 23) 0)) (assert (= (f 24) 0)) (assert (= (f 25) 0))
            (check-sat)"
        );
        assert_eq!(run(&s)?, "sat\n");
    }
    Ok(())
}
