//! Complete real-root case splits and the limits of their certificates.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn run(s: &str, cfg: &Config) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, cfg, &mut out)?;
    Ok(out)
}

const ROOT: &str = "(set-logic QF_NRA)
    (declare-const x Real) (declare-const y Real)
    (assert (= (* x x) 2))";

#[test]
fn both_conjugates_and_both_later_roots_must_be_excluded() -> Result<(), Error> {
    let out = run(
        &format!(
            "{ROOT}
        (assert (= (* y y) (+ 3 (* 2 x))))
        (check-sat-assuming ((distinct y (+ x 1)) (distinct y (- (+ x 1)))))
        (check-sat-assuming ((distinct y (+ x 1))))
        (get-value ((= y (- (+ x 1)))))
        (check-sat-assuming ((distinct y (- (+ x 1))) (< x 0)))
        (get-value ((= y (+ x 1)) (< y 0)))"
        ),
        &Config::default(),
    )?;
    assert_eq!(
        out,
        "unsat\nsat\n(((= y (- (+ x 1))) true))\n\
        sat\n(((= y (+ x 1)) true) ((< y 0) true))\n"
    );
    Ok(())
}

#[test]
fn translated_polynomials_and_colliding_roots() -> Result<(), Error> {
    let out = run(
        "(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (assert (= (+ (* x x) (* (- 2) x)) 1))
        (assert (= (+ (* y y) (* (- 2) x y) (* x x)) 8))
        (check-sat-assuming ((distinct (- y x) (* 2 (- x 1)))
                             (distinct (- y x) (* (- 2) (- x 1)))))
        (check-sat-assuming ((distinct (- y x) (* 2 (- x 1)))))
        (get-value ((= (- y x) (* (- 2) (- x 1)))))
        (reset-assertions)
        (assert (= (* x x) 2))
        (assert (= (* y y) (- (* x x) 2)))
        (check-sat-assuming ((distinct y 0)))
        (check-sat)
        (get-value (y))",
        &Config::default(),
    )?;
    assert_eq!(
        out,
        "unsat\nsat\n(((= (- y x) (* (- 2) (- x 1))) true))\n\
        unsat\nsat\n((y 0.0))\n"
    );
    Ok(())
}

#[test]
fn boolean_cases_are_replayed_and_do_not_leak_between_checks() -> Result<(), Error> {
    let out = run(
        &format!(
            "{ROOT}
        (declare-const b Bool)
        (assert (= b (< x 0)))
        (check-sat-assuming ((ite b (> x (- 1.414)) (< x 1.414))))
        (get-unsat-assumptions)
        (check-sat-assuming ((not (ite b (> x (- 1.414)) (< x 1.414)))))
        (get-value ((= b (< x 0))))
        (push)
        (assert (or b (= x 0)))
        (check-sat)
        (get-value (b (< x 0)))
        (pop)
        (check-sat-assuming ((not b)))"
        ),
        &Config::default(),
    )?;
    assert_eq!(
        out,
        "unsat\n((ite b (> x (- 1.414)) (< x 1.414)))\n\
        sat\n(((= b (< x 0)) true))\nsat\n((b true) ((< x 0) true))\nsat\n"
    );
    Ok(())
}

#[test]
fn exact_strict_endpoints_and_late_positive_branch() -> Result<(), Error> {
    let out=run(&format!("{ROOT}
        (check-sat-assuming ((> x 0)
          (not (< 1.414213562373095048801688724209698078 x 1.414213562373095048801688724209698079))))
        (check-sat-assuming ((< x 0)
          (not (< 1.414213562373095048801688724209698078 x 1.414213562373095048801688724209698079))))
        (get-value ((< x 0)))"),&Config::default())?;
    assert_eq!(out, "unsat\nsat\n(((< x 0) true))\n");
    Ok(())
}

#[test]
fn a_second_root_is_replayed_in_both_branch_orders() -> Result<(), Error> {
    // The witness needs a second generator. In the first four cases
    // the opposite sign of x would make the inner square negative.
    for rhs in ["x", "(- x)", "(+ x 1)", "(- 1 x)", "3"] {
        let out = run(
            &format!(
                "{ROOT}
            (assert (= (* y y) {rhs}))
            (check-sat)
            (get-value ((= (* x x) 2) (= (* y y) {rhs})))"
            ),
            &Config::default(),
        )?;
        assert_eq!(
            out,
            format!("sat\n(((= (* x x) 2) true) ((= (* y y) {rhs}) true))\n"),
            "{rhs}"
        );
    }
    Ok(())
}

#[test]
fn cubic_witnesses_survive_a_cancelling_factor() -> Result<(), Error> {
    for extra in ["", "(assert (= (* (- (* x x) 2) y) 0))"] {
        let out = run(
            &format!(
                "{ROOT} {extra}
                (assert (= (* y y y) 3))
                (check-sat)
                (get-value ((= (* x x) 2) (= (* y y y) 3)
                            (= (* (- (* x x) 2) y) 0) (> y 1) (< y 2)))"
            ),
            &Config::default(),
        )?;
        assert_eq!(
            out,
            "sat\n(((= (* x x) 2) true) ((= (* y y y) 3) true) \
             ((= (* (- (* x x) 2) y) 0) true) ((> y 1) true) ((< y 2) true))\n"
        );
    }
    Ok(())
}

#[test]
fn sampling_cancellation_and_arithmetic_overflow_are_not_proofs() -> Result<(), Error> {
    // All of these have real solutions. The seventh root is outside
    // the supported cubic and quintic pairings with a square root.
    for body in [
        "(assert (= (* y y y y y y y) 3))",
        "(assert (= (* (- (* x x) 2) y) 0)) (assert (= (* y y y y y y y) 3))",
        "(assert (= y 100000000000000000000)) (assert (> (* y y) 0))",
        "(assert (= (* y y) (+ (* y 100000000000000000000) 1)))",
        "(declare-const b1 Bool)(declare-const b2 Bool)
         (declare-const b3 Bool)(declare-const b4 Bool)(assert (or b1 b2 b3 b4))",
    ] {
        let out = run(&format!("{ROOT} {body} (check-sat)"), &Config::default())?;
        assert_eq!(out, "unknown\n", "{body}");
    }
    Ok(())
}

#[test]
fn no_refutation_after_budgeted_root_prefixes() -> Result<(), Error> {
    // Only the very last sign vector satisfies the strict bound.
    let mut input = String::from("(set-logic QF_NRA)");
    for x in ["a", "b", "c", "d", "e", "f"] {
        input.push_str(&format!(
            "(declare-const {x} Real)(assert (= (* {x} {x}) 2))"
        ));
    }
    input.push_str("(assert (< (+ a b c d e f) (- 8))) (check-sat)");
    for probes in [0, 1] {
        let mut cfg = Config::default();
        cfg.probes = probes;
        assert_eq!(run(&input, &cfg)?, "unknown\n");
    }
    assert_eq!(run(&input, &Config::default())?, "sat\n");
    Ok(())
}

#[test]
fn discarded_applications_are_not_admitted_as_proof_premises() -> Result<(), Error> {
    // The failed assumption may leave a division application in the
    // context. The positive square root is strictly inside the interval,
    // while the negative one lies outside it. Check both signs before
    // reading the unconstrained value from the final model.
    let out = run(
        &format!(
            "{ROOT}
        (check-sat-assuming ((= (/ x 0) 7)))
        (check-sat)
        (check-sat-assuming ((> x 0) (not (< 1.414 x 1.415))))
        (check-sat-assuming ((> x 0) (< 1.414 x 1.415)))
        (check-sat-assuming ((< x 0) (not (< 1.414 x 1.415))))
        (check-sat)
        (get-value ((= (* x x) 2) (/ x 0)))"
        ),
        &Config::default(),
    )?;
    assert_eq!(
        out,
        "unknown\nsat\nunsat\nsat\nsat\nsat\n(((= (* x x) 2) true) ((/ x 0) 0.0))\n"
    );
    Ok(())
}

#[test]
fn the_second_root_is_available_under_later_assumptions() -> Result<(), Error> {
    // The initial search succeeds with one generator. The next
    // assumption requires the alternative with two generators.
    for sign in ["z", "(- z)"] {
        let out = run(
            &format!(
                "{ROOT}
            (declare-const z Real)
            (assert (= (* z z) 1))
            (assert (= (* y y) (/ (+ 5 {sign}) 2)))
            (check-sat)
            (get-value ((= (* y y) 2)))
            (check-sat-assuming ((distinct (* y y) 2)))
            (get-value ((= (* y y) 3)))
            (check-sat-assuming ((= (* y y) 2)))"
            ),
            &Config::default(),
        )?;
        assert_eq!(
            out, "sat\n(((= (* y y) 2) true))\nsat\n(((= (* y y) 3) true))\nsat\n",
            "{sign}"
        );
    }
    Ok(())
}

#[test]
fn exact_sign_of_a_discriminant_near_zero() -> Result<(), Error> {
    // The thresholds differ by 10^-36. The smaller one admits a real
    // fourth-degree root. Its conjugate square is negative.
    let out = run(
        &format!(
            "{ROOT}
        (check-sat-assuming ((= (* y y) (- x 1.414213562373095048801688724209698079))))
        (check-sat-assuming ((= (* y y) (- x 1.414213562373095048801688724209698078))))
        (get-value ((= (* y y) (- x 1.414213562373095048801688724209698078))))"
        ),
        &Config::default(),
    )?;
    assert_eq!(
        out,
        "unsat\nsat\n(((= (* y y) (- x 1.414213562373095048801688724209698078)) true))\n"
    );
    Ok(())
}

#[test]
fn separate_rational_branches_can_introduce_different_fields() -> Result<(), Error> {
    let out = run(
        "(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (assert (= (* x x) 1))
        (assert (= (* y y) (+ 4 x)))
        (assert (< y 0))
        (check-sat-assuming ((not (ite (> x 0)
          (< 2.2360 (- y) 2.2361) (< 1.7320 (- y) 1.7321)))))
        (check-sat-assuming ((not (ite (> x 0)
          (< 2.2360 (- y) 2.2361) (< 1.7321 (- y) 1.7322)))))
        (get-value (x (* y y)))",
        &Config::default(),
    )?;
    assert_eq!(out, "unsat\nsat\n((x (- 1.0)) ((* y y) 3.0))\n");
    Ok(())
}

#[test]
fn forced_refutations_retain_the_original_core_and_hide_the_model() -> Result<(), Error> {
    let out = run(
        "(set-logic QF_NRA)
        (declare-const x Real)
        (assert (! (= (* x x) 2) :named sq))
        (assert (! (> x 0) :named pos))
        (check-sat)
        (push)
        (assert (! (not (< 1.414 x 1.415)) :named outside))
        (check-sat)
        (get-unsat-core)
        (get-model)
        (pop)
        (check-sat)
        (get-value ((* x x)))",
        &Config::default(),
    )?;
    let lines: Vec<_> = out.lines().collect();
    assert_eq!(&lines[..3], ["sat", "unsat", "(sq pos outside)"]);
    assert!(lines[3].starts_with("(error "), "{out}");
    assert_eq!(&lines[4..], ["sat", "(((* x x) 2.0))"]);
    Ok(())
}

#[test]
fn search_size_limits_do_not_exclude_a_real_solution() -> Result<(), Error> {
    let names: Vec<_> = (0..16).map(|i| format!("a{i}")).collect();
    let mut axes = names
        .iter()
        .map(|x| format!("(declare-const {x} Real)"))
        .collect::<String>();
    axes.push_str(&format!("(assert (= (+ {}) 0))", names.join(" ")));
    let variables = (0..256)
        .map(|i| format!("(declare-const a{i} Real)"))
        .collect::<String>();
    let roots = "(assert (> x 0))".repeat(256);
    let atoms = (0..129)
        .map(|i| format!("(assert (> x (- {i})))"))
        .collect::<String>();
    for extra in [axes, variables, roots, atoms] {
        let out = run(&format!("{ROOT} {extra} (check-sat)"), &Config::default())?;
        assert_eq!(out, "unknown\n");
    }
    Ok(())
}

#[test]
fn one_failed_evaluation_or_zero_coefficient_does_not_close_the_other_sign() -> Result<(), Error> {
    for op in ["+", "-"] {
        let out = run(
            &format!(
                "(set-logic QF_NRA)
            (declare-const x Real)(declare-const y Real)(declare-const z Real)
            (assert (= (* x x) 1))(assert (= (* z z) 2))
            (push)
            (assert (= y (* 100000000000000000000 ({op} x 1))))
            (check-sat-assuming ((> (* y y) 0)))
            (check-sat-assuming ((= (* y y) 0)))
            (pop)
            (assert (= (* ({op} x 1) y) 0))
            (check-sat-assuming ((= (* y y y y y y y) 3)))
            (check-sat-assuming ((= (* y y y) 3)))
            (get-value ((= ({op} x 1) 0) (= (* z z) 2) (= (* y y y) 3)))
            (check-sat-assuming ((= (* y y) 2)))"
            ),
            &Config::default(),
        )?;
        assert_eq!(
            out,
            format!(
                "unknown\nsat\nunknown\nsat\n\
                 (((= ({op} x 1) 0) true) ((= (* z z) 2) true) ((= (* y y y) 3) true))\nsat\n"
            ),
            "{op}"
        );
    }
    Ok(())
}

#[test]
fn guarded_nonsquares_preserve_the_rational_choice() -> Result<(), Error> {
    // At x = 1, y is irrational. A guarded square bound alone does
    // not make that branch mandatory, so keep the rational model.
    let out = run(
        "(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (assert (= (* x x) 1))
        (assert (= (* y y) (/ (+ 3 x) 2)))
        (assert (or (= (* y y) 2) (< x 0)))
        (assert (> y 0))
        (check-sat)
        (get-value (x y))
        (check-sat-assuming ((> x 0)))
        (get-value (x (* y y)))",
        &Config::default(),
    )?;
    assert_eq!(
        out,
        "sat\n((x (- 1.0)) (y 1.0))\nsat\n((x 1.0) ((* y y) 2.0))\n"
    );
    Ok(())
}

#[test]
fn shared_square_vertices_support_both_signs_and_translations() -> Result<(), Error> {
    let output = run(
        "(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (declare-const r Real)
        (define-fun u () Real (- 7 x))
        (assert (= (* r r) 2))(assert (> r 0))
        (assert (= (* (- y 2) (- y 2)) (* 9 (+ 1 u))))
        (assert (= (* (- z 3) (- z 3)) (* 25 (- 1 u))))
        (assert (> y 2))(assert (> z 3))
        (check-sat-assuming ((< 0.279 u) (< u 0.2802)))
        (get-value ((< 0.279 u) (< u 0.2802) (= (* (- y 2) (- y 2)) (* 9 (+ 1 u)))))
        (check-sat-assuming ((< 0.958 u) (< u 0.961)))
        (get-value ((< 0.958 u) (< u 0.961) (= (* (- z 3) (- z 3)) (* 25 (- 1 u)))))
        (check-sat-assuming ((< 0.01 u) (< u 0.02)))",
        &Config::default(),
    )?;
    let mut lines = output.lines();
    for _ in 0..2 {
        assert_eq!(lines.next(), Some("sat"));
        assert_eq!(lines.next().unwrap().matches(" true)").count(), 3);
    }
    // The final open interval contains real solutions even if all the
    // samples failed or no one-field model could be found.
    assert!(matches!(lines.next(), Some("unknown" | "sat")));
    assert_eq!(lines.next(), None);
    Ok(())
}

#[test]
fn three_squares_in_arithmetic_progression() -> Result<(), Error> {
    let output = run(
        "(set-logic QF_NRA)
        (declare-const x Real)(declare-const a Real)
        (declare-const b Real)(declare-const c Real)
        (assert (= (* a a) (+ x 1)))(assert (> a 0))
        (assert (= (* b b) (- x 1)))(assert (> b 0))
        (assert (= (* c c) x))(assert (> c 0))
        (assert (< 1.04 x))(assert (< x 1.05))
        (check-sat)
        (get-value ((< 1.04 x) (< x 1.05) (= (+ (* a a) (* b b)) (* 2 c c))))",
        &Config::default(),
    )?;
    assert!(output.starts_with("sat\n"));
    assert_eq!(output.matches(" true)").count(), 3);
    Ok(())
}

#[test]
fn narrow_square_ranges_propose_exact_rational_points() -> Result<(), Error> {
    let output = run(
        "(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const r Real)
        (assert (= (* r r) 3))
        (assert (= (* (- y 7) (- y 7)) (* 9 (+ 1 x))))
        (assert (> y 7))
        (assert (> x 0.531))(assert (< x 0.5311))
        (check-sat)
        (get-value ((> x 0.531) (< x 0.5311) (> y 7) (= (* (- y 7) (- y 7)) (* 9 (+ 1 x)))))",
        &Config::default(),
    )?;
    assert!(output.starts_with("sat\n"));
    assert_eq!(output.matches(" true)").count(), 4);
    Ok(())
}

#[test]
fn shared_square_search_switches_between_rational_and_irrational_models() -> Result<(), Error> {
    let output = run(
        "(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (assert (= (* y y) (+ 1 x)))(assert (= (* z z) (- 1 x)))
        (assert (> y 0))(assert (> z 0))
        (check-sat-assuming ((< 0.958 x) (< x 0.961)))
        (get-value (x y z (= (* y y) (+ 1 x)) (= (* z z) (- 1 x)) (= (* (/ y z) z) y)))
        (check-sat-assuming ((< 0.279 x) (< x 0.2802)))
        (get-value (x y z (= (* y y) (+ 1 x)) (= (* z z) (- 1 x)) (= (* (/ y z) z) y)))
        (check-sat-assuming ((< 0.958 x) (< x 0.961)))
        (get-value (x y z (= (* y y) (+ 1 x)) (= (* z z) (- 1 x)) (= (* (/ y z) z) y)))
        (get-model)",
        &Config::default(),
    )?;
    let mut lines = output.lines();
    for irrational in [false, true, false] {
        assert_eq!(lines.next(), Some("sat"));
        let answer = lines.next().unwrap();
        assert_eq!(answer.contains("(as @"), irrational);
        assert_eq!(answer.matches(" true)").count(), 3);
    }
    let final_model = lines.collect::<String>();
    assert_eq!(final_model.matches("define-fun").count(), 3);
    assert!(!final_model.contains("(as @"));
    Ok(())
}

#[test]
fn shared_coordinates_reduce_to_one_exact_quadratic() -> Result<(), Error> {
    let output = run(
        "(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (assert (= (+ (* x x) (* y y)) 1))
        (assert (= x y))
        (check-sat-assuming ((> x 0)))
        (get-value ((= x y) (* x y) (> y 0)))
        (check-sat-assuming ((< x 0)))
        (get-value ((< y 0)))
        (check-sat-assuming ((distinct (* 2 x y) 1)))
        (check-sat-assuming ((> y 1)))",
        &Config::default(),
    )?;
    assert_eq!(
        output,
        "sat\n(((= x y) true) ((* x y) (/ 1.0 2.0)) ((> y 0) true))\nsat\n(((< y 0) true))\nunsat\nunsat\n"
    );
    Ok(())
}

#[test]
fn affine_links_preserve_shifts_cycles_and_branch_conditions() -> Result<(), Error> {
    // y = 2*x + 1 and z = 2 - x, so the first equation forces x² = 2.
    let output = run(
        "(set-logic QF_NRA)
        (declare-const z Real)(declare-const y Real)(declare-const x Real)
        (assert (= (+ (* x x) (* (- y 1) (- y 1)) (* (- z 2) (- z 2))) 12))
        (assert (= (+ y (* 2 z)) 5))
        (assert (= (- y (* 2 x)) 1))
        (push 1)
        (assert (= (+ z x) 2))
        (check-sat-assuming ((< z 2)))
        (get-value ((> y 1) (* x x)))
        (check-sat-assuming ((> z 2) (> y 1)))
        (pop 1)
        (check-sat-assuming ((= (+ z x) 3)))
        (check-sat-assuming ((> z 2)))
        (get-value ((< x 0) (< y 1)))",
        &Config::default(),
    )?;
    assert_eq!(
        output,
        "sat\n(((> y 1) true) ((* x x) 2.0))\nunsat\nunsat\nsat\n(((< x 0) true) ((< y 1) true))\n"
    );
    Ok(())
}

#[test]
fn an_optional_coordinate_equality_cannot_remove_the_other_branch() -> Result<(), Error> {
    let output = run(
        "(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (assert (= (+ (* x x) (* y y)) 1))
        (assert (or (= x y) (= y 0)))
        (check-sat-assuming ((= x 1)))
        (get-value (y))
        (check-sat-assuming ((= x y) (< x 0)))
        (get-value ((< y 0)))
        (check-sat-assuming ((= x 1) (= x y)))
        (check-sat-assuming ((= x (- 1))))",
        &Config::default(),
    )?;
    assert_eq!(
        output,
        "sat\n((y 0.0))\nsat\n(((< y 0) true))\nunsat\nsat\n"
    );
    Ok(())
}
