//! Exact models with two successive positive square roots.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn run(s: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    Ok(out)
}

const ROOTS: &str = "(set-logic QF_NRA)
(declare-const x Real)(declare-const y Real)
(assert (= (* x x) 2))(assert (= (* y y) 3))
(assert (> x 0))(assert (> y 0))";

#[test]
fn nary_model_queries_use_exact_coordinates_and_validate_the_tail() -> Result<(), Error> {
    let terms = (0..256)
        .map(|i| format!("(+ x (* {i} y))"))
        .collect::<Vec<_>>()
        .join(" ");
    let out = run(&format!(
        "{ROOTS}
        (check-sat)
        (get-value ((distinct {terms})))
        (get-value ((distinct {terms} (+ x (/ (* 8 y) 4)))))
        (get-value ((= x (- (+ x y) y) (/ (* x y) y))
                    (distinct x (- (+ x y) y))
                    (< 0 x y) (<= 0 x x y) (> y x 0) (>= y x x 0)))
        (get-value ((distinct x x true)))
        (get-value ((= x y false)))
        (get-value ((distinct x y)))"
    ))?;
    let lines: Vec<_> = out.lines().collect();
    assert_eq!(lines.len(), 7, "{out}");
    assert_eq!(lines[0], "sat");
    assert!(lines[1].ends_with(" true))"));
    assert!(lines[2].ends_with(" false))"));
    assert_eq!(
        lines[3],
        "(((= x (- (+ x y) y) (/ (* x y) y)) true) ((distinct x (- (+ x y) y)) false) ((< 0 x y) true) ((<= 0 x x y) true) ((> y x 0) true) ((>= y x x 0) true))"
    );
    assert!(lines[4].starts_with("(error "));
    assert!(lines[5].starts_with("(error "));
    assert_eq!(lines[6], "(((distinct x y) true))");
    Ok(())
}

#[test]
fn shared_coefficients_and_nonzero_divisors() -> Result<(), Error> {
    let out = run(&format!(
        "{ROOTS}
        (check-sat)
        (get-value (x y (* x y) (+ x y)))
        (get-value ((= (/ 1 (+ x y)) (- y x))
                    (= (/ 1 (- x y)) (- (+ x y)))
                    (> (+ x y) (* x y))
                    (/ (* x y) 0)))
        (get-value ((= @bw_real_1_0 x)
                    (= @bw_real_1_1 y)
                    (= @bw_real_1_2 (* y x))
                    (= @bw_real_1_3 (+ x y))
                    (= (/ @bw_real_1_2 @bw_real_1_1) x)))"
    ))?;
    assert_eq!(
        out,
        "sat\n\
        ((x (as @bw_real_1_0 Real)) (y (as @bw_real_1_1 Real)) ((* x y) (as @bw_real_1_2 Real)) ((+ x y) (as @bw_real_1_3 Real)))\n\
        (((= (/ 1 (+ x y)) (- y x)) true) ((= (/ 1 (- x y)) (- (+ x y))) true) ((> (+ x y) (* x y)) true) ((/ (* x y) 0) 0.0))\n\
        (((= @bw_real_1_0 x) true) ((= @bw_real_1_1 y) true) ((= @bw_real_1_2 (* y x)) true) ((= @bw_real_1_3 (+ x y)) true) ((= (/ @bw_real_1_2 @bw_real_1_1) x) true))\n"
    );
    Ok(())
}

#[test]
fn nested_squares_and_products_use_the_same_two_generators() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real) (declare-const y Real)
        (declare-const z Real) (declare-const w Real)
        (assert (= (* x x) 2)) (assert (> x 0))
        (assert (= (* y y) (+ 2 x))) (assert (> y 0))
        (assert (= (* z z) (- 2 x))) (assert (> z 0))
        (assert (= (* w w) 0))
        (check-sat)
        (get-value ((= (* y z) x) (= (/ x y) z) (< z 1 x y 2) w))
        (get-value ((= (/ 1 (- y x)) (/ (+ y x) x)) (= (/ 1 (- x y)) (/ (- (+ y x)) x))))")?;
    assert_eq!(
        out,
        "sat\n\
        (((= (* y z) x) true) ((= (/ x y) z) true) ((< z 1 x y 2) true) (w 0.0))\n\
        (((= (/ 1 (- y x)) (/ (+ y x) x)) true) ((= (/ 1 (- x y)) (/ (- (+ y x)) x)) true))\n"
    );
    Ok(())
}

#[test]
fn dependent_and_zero_radicands_preserve_room_for_a_new_generator() -> Result<(), Error> {
    let out = run(&format!(
        "{ROOTS}
        (declare-const z Real) (declare-const a Real)
        (declare-const b Real) (declare-const c Real)
        (assert (= (* z z) 8)) (assert (< z 0))
        (assert (= (* a a) (+ 3 (* 2 x)))) (assert (> a 0))
        (assert (= (* b b) (+ 5 (* 2 x y)))) (assert (> b 0))
        (assert (= (* c c) (- (* x x) 2)))
        (check-sat)
        (get-value ((= z (* (- 2) x)) (= a (+ 1 x)) (= b (+ x y)) c))"
    ))?;
    assert_eq!(
        out,
        "sat\n(((= z (* (- 2) x)) true) ((= a (+ 1 x)) true) ((= b (+ x y)) true) (c 0.0))\n"
    );
    Ok(())
}

#[test]
fn failure_and_scope_changes_preserve_issued_name_semantics() -> Result<(), Error> {
    let out = run(&format!(
        "{ROOTS}
        (check-sat)
        (get-value (x y))
        (get-value ((+ x (* x y)) undeclared))
        (get-value (@bw_real_1_2))
        (get-value ((+ x (* x y)) @bw_real_1_1))
        (get-value ((= @bw_real_1_2 (+ x (* x y)))))
        (push)
        (assert (< y 0))
        (check-sat)
        (pop)
        (check-sat)
        (get-value (@bw_real_1_0))
        (get-value ((= (* x x) 2) (= (* y y) 3)))"
    ))?;
    let lines: Vec<_> = out.lines().collect();
    assert_eq!(lines.len(), 10, "{out}");
    assert_eq!(lines[0], "sat");
    assert_eq!(
        lines[1],
        "((x (as @bw_real_1_0 Real)) (y (as @bw_real_1_1 Real)))"
    );
    for i in [2, 3, 8] {
        assert!(lines[i].starts_with("(error "), "{out}");
    }
    assert_eq!(
        lines[4],
        "(((+ x (* x y)) (as @bw_real_1_2 Real)) (@bw_real_1_1 (as @bw_real_1_1 Real)))"
    );
    assert_eq!(lines[5], "(((= @bw_real_1_2 (+ x (* x y))) true))");
    assert_eq!(&lines[6..8], ["unsat", "sat"]);
    assert_eq!(lines[9], "(((= (* x x) 2) true) ((= (* y y) 3) true))");
    Ok(())
}

#[test]
fn a_third_root_can_rest_on_the_others() -> Result<(), Error> {
    for (rhs, low) in [("5", "2.236"), ("y", "1.316"), ("(+ x y)", "1.773")] {
        let out = run(&format!(
            "{ROOTS}
            (declare-const z Real) (assert (> z 0))
            (check-sat-assuming ((= (* z z) {rhs})))
            (get-value ((= (* z z) {rhs}) (< {low} z (+ {low} 0.001))))
            (check-sat)
            (get-value ((* x x) (* y y)))"
        ))?;
        assert_eq!(
            out,
            format!(
                "sat\n(((= (* z z) {rhs}) true) ((< {low} z (+ {low} 0.001)) true))\n\
                 sat\n(((* x x) 2.0) ((* y y) 3.0))\n"
            )
        );
    }
    Ok(())
}

#[test]
fn positive_square_norm_need_not_mean_a_dependent_generator() -> Result<(), Error> {
    // 3+√5 has norm 4. Neither (3+2)/2 nor (3-2)/2 is a rational
    // square. Its root needs a new generator, but 2/y is already there.
    let out = run("(set-logic QF_NRA)
        (declare-const x Real) (declare-const y Real) (declare-const z Real)
        (assert (= (* x x) 5)) (assert (= (* y y) (+ 3 x)))
        (assert (= (* z z) (- 3 x)))
        (assert (> x 0)) (assert (> y 0)) (assert (> z 0))
        (check-sat)
        (get-value ((= (* y z) 2) (= z (/ 2 y)) (< z 1 x y)))")?;
    assert_eq!(
        out,
        "sat\n(((= (* y z) 2) true) ((= z (/ 2 y)) true) ((< z 1 x y) true))\n"
    );
    Ok(())
}

#[test]
fn exact_order_when_both_nested_differences_nearly_cancel() -> Result<(), Error> {
    // Both factors a-b*√d have a²-d*b²=1. Their tiny positive product
    // has four large coefficients, so squaring in i128 would overflow.
    let out = run(&format!(
        "{ROOTS}
        (define-fun tiny () Real
          (* (- 1023286908188737 (* 723573111879672 x))
             (- 37746084314912758705537 (* 21792711940069192045616 y))))
        (check-sat)
        (get-value ((> tiny 0) (< tiny 0.00000000000000000000000000000000000001)
                    (< (- tiny) 0) (= tiny 0)))"
    ))?;
    assert_eq!(
        out,
        "sat\n(((> tiny 0) true) ((< tiny 0.00000000000000000000000000000000000001) true) ((< (- tiny) 0) true) ((= tiny 0) false))\n"
    );
    Ok(())
}

#[test]
fn many_roots_of_two_numbers_are_found() -> Result<(), Error> {
    let mut input = String::from("(set-logic QF_NRA)");
    for i in 0..32 {
        input.push_str(&format!(
            "(declare-const x{i} Real)
            (assert (= (* x{i} x{i}) {})) (assert (> x{i} 0))",
            2 + i % 2
        ));
    }
    input.push_str(
        "(check-sat)
        (get-value ((= x0 x30) (= x1 x31) (< x0 x31) (= (* x0 x1) (* x30 x31))))
        (declare-const more Real) (assert (= (* more more) 2)) (check-sat)",
    );
    assert_eq!(
        run(&input)?,
        "sat\n(((= x0 x30) true) ((= x1 x31) true) ((< x0 x31) true) ((= (* x0 x1) (* x30 x31)) true))\nsat\n"
    );

    let mut cfg = Config::default();
    cfg.probes = 0;
    let mut out = String::new();
    smtlib::run(
        &mut Context::new(),
        &format!("{ROOTS} (check-sat)"),
        &cfg,
        &mut out,
    )?;
    assert_eq!(out, "sat\n");
    Ok(())
}
