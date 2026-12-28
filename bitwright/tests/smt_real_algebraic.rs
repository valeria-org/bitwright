//! Certified univariate roots and exact queries in their common real field.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn run(s: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    Ok(out)
}

const CUBE: &str = "(set-logic QF_NRA)
(declare-const x Real)
(assert (= (* x x x) 2))";

#[test]
fn cube_root_order_division_and_identity() -> Result<(), Error> {
    let out = run(&format!(
        "{CUBE}
        (check-sat)
        (get-value (x (* x x) (* x x x)))
        (get-value ((= (as @bw_real_1_0 Real) x)
                    (= @bw_real_1_1 (/ 2 x))
                    (= (/ 1 x) (/ (* x x) 2))
                    (= (/ 1 (- x 1)) (+ (* x x) x 1))))
        (get-value ((< 1 x (* x x) 2) (distinct x (* x x) (/ x 1)) (/ 1 0)))
        (get-value ((= (* @bw_real_1_0 @bw_real_1_1) 2)))"
    ))?;
    assert_eq!(
        out,
        "sat\n\
        ((x (as @bw_real_1_0 Real)) ((* x x) (as @bw_real_1_1 Real)) ((* x x x) 2.0))\n\
        (((= (as @bw_real_1_0 Real) x) true) ((= @bw_real_1_1 (/ 2 x)) true) ((= (/ 1 x) (/ (* x x) 2)) true) ((= (/ 1 (- x 1)) (+ (* x x) x 1)) true))\n\
        (((< 1 x (* x x) 2) true) ((distinct x (* x x) (/ x 1)) false) ((/ 1 0) 0.0))\n\
        (((= (* @bw_real_1_0 @bw_real_1_1) 2) true))\n"
    );
    Ok(())
}

#[test]
fn adjacent_dyadic_endpoints_are_compared_exactly() -> Result<(), Error> {
    let lo = "(/ 1597139675139416931391658226011 1267650600228229401496703205376)";
    let hi = "(/ 1597139675139416931391658226012 1267650600228229401496703205376)";
    let out = run(&format!(
        "{CUBE}
        (check-sat)
        (get-value ((< {lo} x {hi})))
        (get-value ((> {hi} x {lo})))
        (get-value ((< x {lo})))
        (get-value ((>= x {hi})))"
    ))?;
    let lines: Vec<_> = out.lines().collect();
    assert_eq!(lines.len(), 5, "{out}");
    assert_eq!(lines[0], "sat");
    assert!(lines[1..3].iter().all(|l| l.ends_with(" true))")), "{out}");
    assert!(lines[3..].iter().all(|l| l.ends_with(" false))")), "{out}");
    Ok(())
}

#[test]
fn select_the_middle_root_and_replay_related_values() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (declare-const b Bool)
        (assert (= (* x x x) (+ (* 3 x) 1)))
        (assert (< (- 1) x 0))
        (assert (= y (* x x)))
        (assert (= (* x z) 1))
        (assert (= b (< y 1)))
        (check-sat)
        (get-value ((= y (+ z 3)) (= z (/ 1 x)) (= (+ 1 (* 3 x)) (* x y))
            (distinct y z x) (< z x 0 y 1) b))")?;
    assert_eq!(
        out,
        "sat\n\
        (((= y (+ z 3)) true) ((= z (/ 1 x)) true) ((= (+ 1 (* 3 x)) (* x y)) true) ((distinct y z x) true) ((< z x 0 y 1) true) (b true))\n"
    );
    Ok(())
}

#[test]
fn shifted_quintic_and_fourth_basis_coordinate() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)
        (assert (= (+ (* 32 x x x x x) (* (- 144) x x x x)
                   (* 224 x x x) (* (- 140) x x) (* 30 x) (- 1)) 0))
        (assert (< 0 x (/ 1 10)))
        (check-sat)
        (get-value ((* x x x x) x))
        (get-value ((= @bw_real_1_0 (* x x x x))
                    (= (/ 1 x) (+ (* 32 x x x x) (* (- 144) x x x) (* 224 x x) (* (- 140) x) 30))
                    (< (* x x x x) (* x x x) (* x x) x)))")?;
    let lines: Vec<_> = out.lines().collect();
    assert_eq!(lines.len(), 3, "{out}");
    assert_eq!(lines[0], "sat");
    assert_eq!(
        lines[1],
        "(((* x x x x) (as @bw_real_1_0 Real)) (x (as @bw_real_1_1 Real)))"
    );
    assert_eq!(lines[2].matches(" true)").count(), 3, "{out}");
    Ok(())
}

#[test]
fn failed_reads_and_new_sat_epochs_do_not_reuse_names() -> Result<(), Error> {
    let out = run(&format!(
        "{CUBE}
        (check-sat)
        (get-value ((+ x 1) @bw_real_1_0))
        (get-value (@bw_real_1_0))
        (get-value (x))
        (get-value ((= (* x x x) 2)))
        (push 1)
        (assert (= x 0))
        (check-sat)
        (pop 1)
        (check-sat)
        (get-value (@bw_real_1_0))
        (get-value (x))
        (get-value ((= @bw_real_2_0 x)))"
    ))?;
    let lines: Vec<_> = out.lines().collect();
    assert_eq!(lines.len(), 10, "{out}");
    for i in [1, 2, 7] {
        assert!(lines[i].starts_with("(error "), "{out}");
    }
    assert_eq!(lines[0], "sat");
    assert_eq!(lines[3], "((x (as @bw_real_1_0 Real)))");
    assert!(lines[4].ends_with(" true))"));
    assert_eq!(&lines[5..7], &["unsat", "sat"]);
    assert_eq!(lines[8], "((x (as @bw_real_2_0 Real)))");
    assert_eq!(lines[9], "(((= @bw_real_2_0 x) true))");
    Ok(())
}

#[test]
fn independent_cube_roots_are_found_together() -> Result<(), Error> {
    let out = run(
        "(set-logic QF_NRA) (declare-const x Real) (declare-const y Real)
         (declare-const z Real) (assert (= (* x x x) 2)) (assert (= (* y y y) 3))
         (push) (assert (= (* z z z) 5)) (check-sat)
         (get-value ((< 1.25 x 1.26) (< 1.44 y 1.45) (< 1.70 z 1.71))) (pop)
         (assert (= (* z z z) (* x y y y 67))) (check-sat) (get-value ((< 6.326 z 6.327)))",
    )?;
    assert_eq!(
        out,
        "sat\n(((< 1.25 x 1.26) true) ((< 1.44 y 1.45) true) ((< 1.70 z 1.71) true))\n\
         sat\n(((< 6.326 z 6.327) true))\n"
    );
    Ok(())
}

#[test]
fn functions_of_irrational_numbers_stay_open() -> Result<(), Error> {
    for s in [
        "(set-logic QF_UFNRA) (declare-const x Real) (declare-fun f (Real) Real)
         (assert (= (* x x x) 2)) (assert (= (f x) 1))",
        "(set-logic QF_NRA) (declare-const x Real)
         (assert (= (* x x x) 2)) (assert (= (/ x 0) 1))",
    ] {
        let out = run(&format!("{s}(check-sat)(get-model)"))?;
        assert!(out.starts_with("unknown\n(error "), "{out}");
    }
    Ok(())
}

#[test]
fn the_common_generator_can_come_from_a_quadratic_relation() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (assert (= (* x x x) (+ (* 3 x) 1)))
        (assert (= (+ (* x x) (* y y)) 4))
        (assert (> x 1))(assert (> y 0))
        (check-sat)
        (get-value ((= (* x (- 1 (* y y))) 1)
                    (= (+ (* x x) (* y y)) 4)
                    (= (+ (* 6 y y y y) 3) (+ (* y y y y y y) (* 9 y y)))
                    (< 0 y 1 x 2)))")?;
    let lines: Vec<_> = out.lines().collect();
    assert_eq!(lines.len(), 2, "{out}");
    assert_eq!(lines[0], "sat");
    assert_eq!(lines[1].matches(" true)").count(), 4, "{out}");
    Ok(())
}

#[test]
fn a_linear_projection_and_one_more_square_use_the_same_real_root() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (assert (= (* x x x) 2))(assert (= (* y y) x))
        (assert (= (* z z) (* (- x y) (- x y))))
        (assert (< y 0))(assert (> z 0))
        (check-sat)
        (get-value ((= z (- x y)) (= x (* y y)) (= (* y y y y y y) 2) (< y 0 x z)))")?;
    assert_eq!(
        out,
        "sat\n(((= z (- x y)) true) ((= x (* y y)) true) ((= (* y y y y y y) 2) true) ((< y 0 x z) true))\n"
    );
    Ok(())
}

#[test]
fn high_basis_columns_and_abstract_values_remain_exact() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (assert (= (* x x x x x) 3))(assert (= (* y y) x))
        (assert (> y 0))(check-sat)
        (get-value ((* y y y y y y y y y) x y))
        (get-value ((= @bw_real_1_0 (/ 3 y))
                    (= (* @bw_real_1_2 @bw_real_1_2) @bw_real_1_1)
                    (< 1 y x @bw_real_1_0 3)))")?;
    let lines: Vec<_> = out.lines().collect();
    assert_eq!(lines.len(), 3, "{out}");
    assert_eq!(lines[0], "sat");
    assert_eq!(lines[1].matches("(as @bw_real_1_").count(), 3, "{out}");
    assert_eq!(lines[2].matches(" true)").count(), 3, "{out}");
    Ok(())
}

#[test]
fn discarded_zero_denominator_calls_can_use_model_completion() -> Result<(), Error> {
    let out = run(&format!(
        "{CUBE}
        (check-sat-assuming ((= (/ x 0) 3)))
        (check-sat)
        (get-value ((= (* x x x) 2) (/ x 0)))
        (reset-assertions)
        (assert (= (* x x x) 3))
        (check-sat)
        (get-value ((= (* x x x) 3) (/ x 0)))"
    ))?;
    assert_eq!(
        out,
        "unknown\nsat\n(((= (* x x x) 2) true) ((/ x 0) 0.0))\nsat\n(((= (* x x x) 3) true) ((/ x 0) 0.0))\n"
    );
    Ok(())
}

#[test]
fn tightly_separated_nonlinear_queries_and_assumptions() -> Result<(), Error> {
    // Adjacent dyadic endpoints around the square of the positive cube root of 2.
    let lo = "(/ 2012269896330410837114623732547 1267650600228229401496703205376)";
    let hi = "(/ 2012269896330410837114623732548 1267650600228229401496703205376)";
    let out = run(&format!(
        "{CUBE}
      (check-sat)
      (get-value ((< {lo} (* x x) {hi})))
      (get-value ((> {hi} (* x x) {lo})))
      (get-value ((<= (* x x) {lo})))
      (get-value ((>= (* x x) {hi})))
      (check-sat-assuming ((< {lo} (* x x) {hi})))
      (get-value ((= (* x x x) 2)))"
    ))?;
    let lines: Vec<_> = out.lines().collect();
    assert_eq!(lines.len(), 7, "{out}");
    assert_eq!(lines[0], "sat");
    assert!(lines[1..3].iter().all(|l| l.ends_with(" true))")), "{out}");
    assert!(lines[3..5].iter().all(|l| l.ends_with(" false))")), "{out}");
    assert_eq!(lines[5], "sat");
    assert!(lines[6].ends_with(" true))"));
    Ok(())
}

#[test]
fn repeated_and_rational_factors_recover_the_same_extension() -> Result<(), Error> {
    for term in [
        "(+ (* x x x x x x) (* (- 4) x x x) 4)",
        "(* (- (* 2 x) 1) p)",
        "(* p p (+ x 3))",
        "(* p p p)",
    ] {
        let out = run(&format!(
            "(set-logic QF_NRA)(declare-const x Real)
            (define-fun p () Real (- (* x x x) 2))
            (assert (= {term} 0))(assert (< 1 x 2))
            (check-sat)(get-value ((= p 0) (= (/ 2 x) (* x x))))"
        ))?;
        assert_eq!(
            out, "sat\n(((= p 0) true) ((= (/ 2 x) (* x x)) true))\n",
            "{term}"
        );
    }
    Ok(())
}

#[test]
fn optional_equalities_propose_only_the_original_boolean_models() -> Result<(), Error> {
    for guard in [
        "(or (= p 0) (= p 128))",
        "(or (= p 128) (= p 0))",
        "(ite a (= p 0) (= p 128))",
    ] {
        let out = run(&format!(
            "(set-logic QF_NRA)
            (declare-const x Real)(declare-const a Bool)
            (define-fun p () Real (- (* x x x) 2))
            (assert (< 1 x 2))(assert (= a (< x 3)))(assert {guard})
            (check-sat)(get-value (a (= p 0)))
            (push 1)(assert (not a))(check-sat)(pop 1)
            (check-sat)(get-value ((= p 0)))"
        ))?;
        assert_eq!(
            out, "sat\n((a true) ((= p 0) true))\nunsat\nsat\n(((= p 0) true))\n",
            "{guard}"
        );
    }
    Ok(())
}

#[test]
fn inactive_or_perturbed_factors_do_not_prove_a_model() -> Result<(), Error> {
    for guard in [
        "(= (+ (* p p) 1) 0)",
        "(ite a (= p 128) (= p 0))",
        "(and (or (= p 0) (= p 128)) (distinct p 0))",
    ] {
        let out = run(&format!(
            "(set-logic QF_NRA)
            (declare-const x Real)(declare-const a Bool)
            (define-fun p () Real (- (* x x x) 2))
            (assert (< 1 x 2))(assert (= a (< x 3)))(assert {guard})
            (check-sat)"
        ))?;
        assert!(
            matches!(out.as_str(), "unknown\n" | "unsat\n"),
            "{guard} {out}"
        );
    }
    Ok(())
}

#[test]
fn two_independent_cube_roots_share_order_and_division() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (assert (= (* x x x) 2))(assert (= (* y y y) 3))
        (check-sat)(get-value (x y (* x y)))
        (get-value ((= (* @bw_real_1_0 @bw_real_1_1) @bw_real_1_2)
                    (< 1 x y (* x y) 2)
                    (= (/ 1 (+ x y)) (/ (+ (* x x) (- (* x y)) (* y y)) 5))
                    (= (* @bw_real_1_2 @bw_real_1_2 @bw_real_1_2) 6)
                    (= (/ @bw_real_1_2 y) x)))
        (push 1)(assert (= x y))(check-sat)(pop 1)
        (check-sat)(get-value (@bw_real_1_0))(get-value ((< x y)))")?;
    let lines: Vec<_> = out.lines().collect();
    assert_eq!(lines.len(), 7, "{out}");
    assert_eq!(lines[0], "sat");
    assert_eq!(lines[1].matches("(as @bw_real_1_").count(), 3, "{out}");
    assert_eq!(lines[2].matches(" true)").count(), 5, "{out}");
    assert!(matches!(lines[3], "unsat" | "unknown"), "{out}");
    assert_eq!(lines[4], "sat");
    assert!(lines[5].starts_with("(error "), "{out}");
    assert_eq!(lines[6], "(((< x y) true))");
    Ok(())
}

#[test]
fn signed_dependent_repeated_and_zero_cubes_are_normalized() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const a Real)(declare-const b Real)(declare-const c Real)
        (declare-const d Real)(declare-const e Real)(declare-const f Real)
        (assert (= (* a a a) 2))(assert (= (* b b b) (- 16)))
        (assert (= (* c c c) 4))(assert (= (* d d d) 0))
        (assert (= (* e e e) 2))(assert (= (* f f f) (/ (- 1) 2)))
        (check-sat)
        (get-value ((= b (* (- 2) a)) (= c (* a a)) (= d 0)
                    (= e a) (= f (/ (- 1) a)) (= b (* 2 c f))
                    (= (/ c d) 0) (< b f d a c)))")?;
    assert_eq!(out.lines().next(), Some("sat"), "{out}");
    assert_eq!(out.matches(" true)").count(), 8, "{out}");
    Ok(())
}

#[test]
fn parameterized_cubes_replay_the_same_boolean_branch() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const t Real)(declare-const x Real)(declare-const y Real)
        (declare-const z Real)(declare-const b Bool)
        (assert (= (* x x x) (- t 1)))(assert (= (* y y y) t))
        (assert (= (* z z z) (+ t 1)))(assert (< 2 t 4))
        (assert (= b (< x y z)))(assert (or b (> y z)))
        (check-sat)
        (get-value (b (= (* x x x) (- t 1))
                    (= (* y y y) t) (= (* z z z) (+ 1 t))
                    (< 1 x y z 2)))")?;
    assert_eq!(out.lines().next(), Some("sat"), "{out}");
    assert_eq!(out.matches(" true)").count(), 5, "{out}");
    Ok(())
}

#[test]
fn the_joint_cube_search_rejects_an_incompatible_guard() -> Result<(), Error> {
    for bound in ["(> x y)", "(= (* x y) 0)", "(or (< x 0) (> x 2))"] {
        let out = run(&format!(
            "(set-logic QF_NRA)
            (declare-const x Real)(declare-const y Real)
            (assert (= (* x x x) 2))(assert (= (* y y y) 3))
            (assert {bound})(check-sat)"
        ))?;
        assert!(
            matches!(out.as_str(), "unsat\n" | "unknown\n"),
            "{bound} {out}"
        );
    }
    Ok(())
}

#[test]
fn the_generator_cap_does_not_depend_on_the_assertion_order() -> Result<(), Error> {
    for (first, last) in [
        ("(assert (= (* z z z) (- 288)))", ""),
        ("", "(assert (= (* z z z) (- 288)))"),
    ] {
        let out = run(&format!(
            "(set-logic QF_NRA)
           (declare-const x Real)(declare-const y Real)(declare-const z Real)
           {first}(assert (= (* x x x) 2))(assert (= (* y y y) 3)){last}
           (check-sat)(get-value ((= z (* (- 2) x x y y))))"
        ))?;
        assert_eq!(out, "sat\n(((= z (* (- 2) x x y y)) true))\n");
    }
    Ok(())
}

#[test]
fn independent_square_and_cube_roots_keep_distinct_model_values() -> Result<(), Error> {
    let out = run(&format!(
        "{CUBE}
        (declare-const y Real)(assert (= (* y y) 2))
        (push 1)(assert (> y x))
        (check-sat)(get-value (x y (* x y)))
        (get-value ((= (* @bw_real_1_0 @bw_real_1_1) @bw_real_1_2)
                    (< 1 x y (* x y) 2)
                    (= (/ 1 (* x y)) (/ (* x x y) 4))
                    (= (* y y) (* x x x))
                    (= (- (* (+ x y) (- x y)) (* x x)) (- 2))))
        (pop 1)(assert (< y 0))(check-sat)
        (get-value (@bw_real_1_1))(get-value ((< y 0 x) (< (* x y) y)))"
    ))?;
    let lines: Vec<_> = out.lines().collect();
    assert_eq!(lines.len(), 6, "{out}");
    assert_eq!(lines[0], "sat");
    assert_eq!(lines[1].matches("(as @bw_real_1_").count(), 3, "{out}");
    assert_eq!(lines[2].matches(" true)").count(), 5, "{out}");
    assert_eq!(lines[3], "sat");
    assert!(lines[4].starts_with("(error "), "{out}");
    assert_eq!(lines[5].matches(" true)").count(), 2, "{out}");
    Ok(())
}

#[test]
fn shifted_quadratic_pairs_with_each_real_root_of_a_cubic() -> Result<(), Error> {
    for (l, r) in [("(- 2)", "(- 1)"), ("0", "1"), ("1", "2")] {
        for direction in ["<", ">"] {
            let out = run(&format!(
                "(set-logic QF_NRA)
                (declare-const a Real)(declare-const b Real)
                (assert (= (+ (* b b b) 1) (* 3 b)))
                (assert (< {l} b {r}))
                (assert (= (+ (* 2 a a) 2) (+ (* 4 a) 5)))
                (assert ({direction} a 1))
                (check-sat)
                (get-value ((= (* (- a 1) (- a 1)) (/ 5 2))
                            ({direction} a 1) (< {l} b {r})
                            (= (/ 1 b) (- 3 (* b b)))
                            (= (* (/ a b) b) a)))"
            ))?;
            assert!(out.starts_with("sat\n"), "{out}");
            assert_eq!(out.matches(" true)").count(), 5, "{out}");
        }
    }
    Ok(())
}

#[test]
fn fifth_degree_and_square_root_queries_use_the_tenth_degree_basis() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const u Real)(declare-const v Real)
        (assert (= (* u u u u u) 2))(assert (= (* v v) 3))(assert (> v 0))
        (define-const z Real (* u v))
        (check-sat)
        (get-value ((= (* z z z z z z z z z z) 972)
                    (= (* (/ 1 z) z) 1) (< 1 u v z 2)
                    (= (/ (* z z z z z) 18) v)
                    (= (/ (* z z z z z z) 54) u)))")?;
    assert!(out.starts_with("sat\n"), "{out}");
    assert_eq!(out.matches(" true)").count(), 5, "{out}");
    Ok(())
}

#[test]
fn rational_companion_and_contradiction_do_not_require_a_new_field() -> Result<(), Error> {
    let out = run(&format!(
        "{CUBE}
        (declare-const y Real)
        (assert (= (* 9 y y) 4))(assert (< y 0))
        (check-sat)(get-value ((= (* 3 y) (- 2)) (= (/ x y) (* (/ (- 3) 2) x))))"
    ))?;
    assert!(out.starts_with("sat\n"), "{out}");
    assert_eq!(out.matches(" true)").count(), 2, "{out}");
    for extra in [
        "(< (* y y) 0)",
        "(= (+ (* x x) (* y y)) 2)",
        "(= (* x y) 0)",
    ] {
        let out = run(&format!(
            "{CUBE}
            (declare-const y Real)(assert (= (* y y) 2))
            (assert {extra})(check-sat)"
        ))?;
        assert!(matches!(out.as_str(), "unsat\n" | "unknown\n"), "{out}");
    }
    Ok(())
}

#[test]
fn scaled_square_and_high_degree_factors_keep_their_coordinates() -> Result<(), Error> {
    for eq in [
        "(= (* x x x x x) 2)",
        "(= (* (- (* x x x) 2) (- (* x x x) 2)) 0)",
        "(= (* (+ x 1) (- (* x x x) 2)) 0)",
    ] {
        for d in ["(/ 1 2199023255552)", "2199023255552", "3"] {
            let out = run(&format!(
                "(set-logic QF_NRA)
                (declare-const x Real)(declare-const y Real)
                (assert {eq})(assert (= (* y y) {d}))(assert (< y 0 1 x))
                (check-sat)
                (get-value ({eq} (= (* y y) {d}) (< y 0 1 x)
                    (= (* (/ x y) y) x) (= (* (/ 1 x) x) 1)))"
            ))?;
            assert!(out.starts_with("sat\n"), "{eq} {d} {out}");
            assert_eq!(out.matches(" true)").count(), 5, "{eq} {d} {out}");
        }
    }
    Ok(())
}

#[test]
fn repeated_quadratic_contributes_a_checked_square_proposal() -> Result<(), Error> {
    for bound in ["(< y 0)", "(> y 0)"] {
        let out = run(&format!(
            "{CUBE}
            (declare-const y Real)
            (assert (= (* (- (* y y) 3) (- (* y y) 3)) 0))
            (assert {bound})(check-sat)
            (get-value ((= (* y y) 3) (= (* x x x) 2)
                        {bound} (= (* (/ y x) x) y)))"
        ))?;
        assert!(out.starts_with("sat\n"), "{out}");
        assert_eq!(out.matches(" true)").count(), 4, "{out}");
    }
    Ok(())
}

#[test]
fn removable_factors_allow_a_quadratic_companion() -> Result<(), Error> {
    for factor in ["(+ y 1)", "(* (+ y 1) (+ y 2))"] {
        let out = run(&format!(
            "{CUBE}
            (declare-const y Real)
            (assert (= (* (- (* y y) 3) {factor}) 0))
            (assert (> y 0))(check-sat)
            (get-value ((= (* y y) 3) (= (* x x x) 2) (< 1 x y 2)))"
        ))?;
        assert!(out.starts_with("sat\n"), "{out}");
        assert_eq!(out.matches(" true)").count(), 3, "{out}");
    }
    Ok(())
}

#[test]
fn paired_proposals_are_replayed_against_their_boolean_branch() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const g Bool)
        (define-const a Real (* x x x))
        (define-const b Real (* y y))
        (assert (or (and g (= a 2) (= b 3)) (and (not g) (= a 5) (= b 7))))
        (assert (> y 0))
        (check-sat-assuming (g))
        (get-value ((= a 2) (= b 3) g))
        (check-sat-assuming ((not g)))
        (get-value ((= a 5) (= b 7) (not g)))")?;
    assert_eq!(out.lines().filter(|s| *s == "sat").count(), 2, "{out}");
    assert_eq!(out.matches(" true)").count(), 6, "{out}");
    Ok(())
}

#[test]
fn opposite_scales_preserve_a_small_product_generator() -> Result<(), Error> {
    for (p, q) in [
        ("562949953421312", "(/ 1 8589934592)"),
        ("(/ 1 562949953421312)", "8589934592"),
    ] {
        let out = run(&format!(
            "(set-logic QF_NRA)
            (declare-const x Real)(declare-const y Real)
            (assert (= (* x x x) {p}))(assert (= (* y y) {q}))
            (assert (> x 0))(assert (> y 0))(check-sat)
            (get-value ((= (* x x x) {p}) (= (* y y) {q}) (> x 0) (> y 0)))"
        ))?;
        assert!(out.starts_with("sat\n"), "{out}");
        assert_eq!(out.matches(" true)").count(), 4, "{out}");
    }
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (assert (= (* x x x x x) (/ 1 562949953421312)))
        (assert (= (* y y) 524288))(assert (> x 0))(assert (> y 0))
        (define-const z Real (* x y))
        (check-sat)
        (get-value ((= (* z z z z z z z z z z) (/ 1 8))))")?;
    assert!(out.starts_with("sat\n") && out.contains(" true)"), "{out}");
    Ok(())
}

#[test]
fn guarded_products_skip_incompatible_embeddings_before_replay() -> Result<(), Error> {
    for (choices, x, y, product) in [
        ("8 32 128 512", 2, 128, 8_388_608),
        ("23 29 31 37", 5, 29, 609_725),
    ] {
        let options = choices
            .split_whitespace()
            .map(|n| format!("(= b {n})"))
            .collect::<Vec<_>>()
            .join(" ");
        let out = run(&format!(
            "(set-logic QF_NRA)
            (declare-const x Real)(declare-const y Real)
            (define-const a Real (* x x x))(define-const b Real (* y y))
            (define-const p Real (* x y))
            (assert (> x 0))(assert (> p 0))
            (assert (or {options}))
            (assert (or (= a 2) (= a 3) (= a 5) (= a 7)))
            (assert (= (* p p p p p p) {product}))
            (check-sat)(get-value ((= a {x}) (= b {y}) (< 0 x y)))"
        ))?;
        assert!(out.starts_with("sat\n"), "{out}");
        assert_eq!(out.matches(" true)").count(), 3, "{out}");
    }
    Ok(())
}

#[test]
fn guarded_companions_after_direct_attempts_are_visible() -> Result<(), Error> {
    for skip in ["", "(push 1)(assert (= x 13))(assert (= y 17))(pop 1)"] {
        let out = run(&format!(
            "(set-logic QF_NRA)
            (declare-const x Real)(declare-const y Real)
            {skip}
            (define-const a Real (* x x x))
            (define-const b Real (* y y))
            (assert (> x 0))(assert (> y 0))
            (assert (or (= b 23) (= b 29) (= b 31) (= b 37)))
            (assert (or (= a 2) (= a 3) (= a 5) (= a 7) (= a 11) (= a 13) (= a 17) (= a 19)))
            (assert (= (* a b) 74))
            (check-sat)(get-value ((= a 2) (= b 37) (< 0 x y)))"
        ))?;
        assert!(out.starts_with("sat\n"), "{out}");
        assert_eq!(out.matches(" true)").count(), 3, "{out}");
    }
    Ok(())
}

#[test]
fn powered_product_filters_paired_guards() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (define-const a Real (* x x x x x))
        (define-const b Real (* y y))
        (define-const p Real (* x y))
        (assert (> x 0))(assert (> y 0))
        (assert (or (= b 2) (= b 8) (= b 32) (= b 128) (= b 512) (= b 2048) (= b 8192) (= b 32768)))
        (assert (or (= a 2) (= a 3) (= a 5) (= a 7) (= a 11) (= a 13) (= a 17) (= a 19)))
        (assert (= (* p p p p p p p p p p) 128))
        (check-sat)(get-value ((= a 2) (= b 2) (= (* p p p p p p p p p p) 128)))")?;
    assert!(out.starts_with("sat\n"), "{out}");
    assert_eq!(out.matches(" true)").count(), 3, "{out}");
    Ok(())
}
