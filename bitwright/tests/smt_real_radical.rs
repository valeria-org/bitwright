//! Mixed real models whose product basis exceeds the checked rational range.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn run(s: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn every_cubic_embedding_and_radical_sign_replays() -> Result<(), Error> {
    for (lo, hi) in [(-2, -1), (-1, 0), (1, 2)] {
        for cmp in ["<", ">"] {
            let endpoint = |k: i32| {
                if k < 0 {
                    format!("(- {})", -k)
                } else {
                    k.to_string()
                }
            };
            let lo = endpoint(lo);
            let hi = endpoint(hi);
            let out = run(&format!(
                "(set-logic QF_NRA)
                (declare-const x Real)(declare-const y Real)
                (assert (= (* x x x) (+ (* 3 x) 1)))
                (assert (< {lo} x {hi}))(assert ({cmp} y 0))
                (assert (= (* y y) 140737488355351))
                (check-sat)(get-value (x y (+ x y) (* x y)))
                (get-model)
                (get-value ((= (* @bw_real_1_2 (- x y)) (- (* x x) 140737488355351))
                    (= (/ @bw_real_1_3 y) x) (= (/ @bw_real_1_3 x) y)
                    (< {lo} @bw_real_1_0 {hi}) ({cmp} @bw_real_1_1 0)
                    (distinct x y (+ x y) (* x y))))"
            ))?;
            assert!(out.starts_with("sat\n"), "{out}");
            assert_eq!(out.matches("define-fun").count(), 2, "{out}");
            assert_eq!(out.matches(" true)").count(), 6, "{out}");
        }
    }
    Ok(())
}

#[test]
fn overflowing_replay_retries_with_separate_coordinates() -> Result<(), Error> {
    for d in ["1049088", "(/ 1 1049088)"] {
        let out = run(&format!(
            "(set-logic QF_NRA)
            (declare-const x Real)(declare-const y Real)
            (assert (= (* x x x x x) 2))(assert (= (* y y) {d}))
            (assert (> x 0))(assert (> y 0))
            (check-sat)
            (get-value ((= (* y y) {d}) (= (* x x x x x) 2)
                (= (/ x x) 1) (= (/ y y) 1) (> x 0) (> y 0)))"
        ))?;
        assert!(out.starts_with("sat\n"), "{out}");
        assert_eq!(out.matches(" true)").count(), 6, "{out}");
    }
    Ok(())
}

#[test]
fn rescaled_quintic_and_mixed_denominator() -> Result<(), Error> {
    let target = 1_i128 << 121;
    let out = run(&format!(
        "(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (assert (= (* x x x x x) {target}))
        (assert (= (* y y) (/ 3 2)))(assert (> y 0))
        (define-fun t () Real (/ x 16777216))
        (check-sat)(get-value (t y (/ 1 (+ t y))))
        (get-value ((= (* @bw_real_1_2 (+ t y)) 1)
            (= (* t t t t t) 2) (< 1 t y 2)
            (= (* (/ (- t y) (+ t y)) (+ t y)) (- t y))
            (= (* x x x x x) {target}) (= (/ x (- y y)) 0)))"
    ))?;
    assert!(out.starts_with("sat\n"), "{out}");
    assert_eq!(out.matches(" true)").count(), 6, "{out}");
    Ok(())
}

#[test]
fn failed_query_and_replaced_model_leave_no_stale_names() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (assert (= (* x x x) 2))(assert (= (* y y) 1237940039285380274899124227))
        (assert (> y 0))(check-sat)(get-value (x y))
        (get-value ((+ x y) (* y y y y)))
        (get-value (@bw_real_1_2))
        (get-value ((+ x y)))
        (get-value ((= @bw_real_1_2 (+ x y))))
        (push 1)(assert false)(check-sat)(pop 1)(check-sat)
        (get-value (@bw_real_1_0))(get-value (y x))
        (get-value ((= @bw_real_2_0 y) (= @bw_real_2_1 x)))")?;
    let lines: Vec<_> = out.lines().collect();
    assert_eq!(lines.len(), 11, "{out}");
    assert_eq!(lines[0], "sat");
    for i in [2, 3, 8] {
        assert!(lines[i].starts_with("(error "), "{out}");
    }
    assert!(lines[4].contains("(as @bw_real_1_2 Real)"));
    assert!(lines[5].ends_with(" true))"));
    assert_eq!(&lines[6..8], &["unsat", "sat"]);
    assert_eq!(lines[10].matches(" true)").count(), 2, "{out}");
    Ok(())
}

#[test]
fn shared_odd_factor_cancels_before_squaring() -> Result<(), Error> {
    let a = 1_i128 << 121;
    let d = (1_i128 << 90) + 3;
    let out = run(&format!(
        "(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (assert (= (* x x x x x) {a}))(assert (= (* y y) {d}))(assert (> y 0))
        (check-sat)
        (get-value ((= (/ x (* x y)) (/ 1 y))
            (= (/ (+ x (* x y)) (* x y)) (+ 1 (/ 1 y)))
            (= (* y (/ x (* x y))) 1) (< x (* x y))))"
    ))?;
    assert!(out.starts_with("sat\n"), "{out}");
    assert_eq!(out.matches(" true)").count(), 4, "{out}");
    Ok(())
}

#[test]
fn shifted_companions_of_one_radical_share_their_values() -> Result<(), Error> {
    let d = 140737488355351_i128;
    let out = run(&format!(
        "(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (define-fun a () Real (- y (/ 1 3)))
        (define-fun b () Real (+ z (/ 1 3)))
        (assert (= (* x x x x x) 2))
        (assert (= (* a a) (/ 1 {d})))(assert (= (* b b) (/ 9 {})))
        (assert (< a 0))(assert (> b 0))
        (check-sat)(get-value (x a b))
        (get-value ((= (/ b a) (- (/ 3 2))) (= (/ (* x b) (* x a)) (- (/ 3 2)))
            (= (* (- (/ 2 3)) @bw_real_1_2) @bw_real_1_1)
            (= (* @bw_real_1_0 @bw_real_1_1) (* x a))))",
        4 * d
    ))?;
    assert!(out.starts_with("sat\n"), "{out}");
    assert_eq!(out.matches(" true)").count(), 4, "{out}");
    Ok(())
}

#[test]
fn recover_a_dependent_coordinate_before_boolean_replay() -> Result<(), Error> {
    for (d, rhs, identity) in [
        ("1049088", "1", "(= z (/ 1 (- x y)))"),
        (
            "140737488355351",
            "(- (* x x) 140737488355351)",
            "(= z (+ x y))",
        ),
    ] {
        let out = run(&format!(
            "(set-logic QF_NRA)
            (declare-const x Real)(declare-const y Real)(declare-const z Real)
            (assert (= (* x x x x x) 2))(assert (= (* y y) {d}))(assert (> y 0))
            (assert (= (* (- x y) z) {rhs}))
            (check-sat)(get-value (x y z))
            (get-value ({identity} (= (* (- @bw_real_1_0 @bw_real_1_1) @bw_real_1_2) {rhs})))"
        ))?;
        assert!(out.starts_with("sat\n"), "{out}");
        assert_eq!(out.matches(" true)").count(), 2, "{out}");
    }
    Ok(())
}

#[test]
fn proportional_norm_quotients_and_perturbations() -> Result<(), Error> {
    for d in [1049088_i128, 140737488355351] {
        let out = run(&format!(
            "(set-logic QF_NRA)
            (declare-const x Real)(declare-const y Real)
            (assert (= (* x x x x x) 2))(assert (= (* y y) {d}))(assert (> y 0))
            (define-fun den () Real (- x y))
            (define-fun n () Real (- (* x x) {d}))
            (check-sat)
            (get-value ((= (/ (- n) (- den)) (+ x y))
                (= (/ (* (- 3) n) den) (* (- 3) (+ x y)))
                (= (/ n (* 2 den)) (/ (+ x y) 2))))
            (get-value ((= (/ (+ 1 n) den) (+ x y))))"
        ))?;
        let rows: Vec<_> = out.lines().collect();
        assert_eq!(rows.len(), 3, "{out}");
        assert_eq!(rows[0], "sat");
        assert_eq!(rows[1].matches(" true)").count(), 3, "{out}");
        // The extra unit rules out proportionality. Its exact quotient
        // may exceed the coefficient bound for the larger radicand.
        assert!(
            rows[2].ends_with(" false))") || (d > 1049088 && rows[2].starts_with("(error ")),
            "{out}"
        );
    }
    Ok(())
}

#[test]
fn shared_square_from_a_reducible_source_is_only_a_proposal() -> Result<(), Error> {
    // All three polynomials lose their other roots after the strict bounds:
    // (x-3)(x²-2), (x-3)(x²-2)² and (x³-3)(x²-2).
    for polynomial in [
        "(+ 6 (* (- 2) x) (* (- 3) x x) (* x x x))",
        "(+ (- 12) (* 4 x) (* 12 x x) (* (- 4) x x x) (* (- 3) x x x x) (* x x x x x))",
        "(+ 6 (* (- 3) x x) (* (- 2) x x x) (* x x x x x))",
    ] {
        let out = run(&format!(
            "(set-logic QF_NRA)
            (declare-const x Real)(declare-const y Real)(declare-const g Bool)
            (assert (= {polynomial} 0))(assert (< x 0))
            (assert (= (* y y) 8))(assert (> y 0))
            (assert (= g (= y (* (- 2) x))))
            (check-sat-assuming (g))
            (get-value (x y g))
            (get-value ((= (* @bw_real_1_0 @bw_real_1_0) 2)
                (= (/ @bw_real_1_1 @bw_real_1_0) (- 2))
                (= (* y y) 8)))
            (check-sat-assuming ((not g)))"
        ))?;
        let lines: Vec<_> = out.lines().collect();
        assert_eq!(lines.len(), 4, "{out}");
        assert_eq!(lines[0], "sat");
        assert_eq!(lines[2].matches(" true)").count(), 3, "{out}");
        assert!(matches!(lines[3], "unsat" | "unknown"), "{out}");
    }
    Ok(())
}

#[test]
fn positive_roots_of_both_halves_and_all_signs_are_considered() -> Result<(), Error> {
    // (x-4)(x²-2)(x²-3). Only the negative square root of three
    // satisfies the interval. The companion is shifted and positive.
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (define-fun t () Real (- y 1))
        (assert (= (+ (- 24) (* 6 x) (* 20 x x) (* (- 5) x x x)
            (* (- 4) x x x x) (* x x x x x)) 0))
        (assert (< (- 2) x (- (/ 3 2))))
        (assert (= (* t t) (/ 27 4)))(assert (> t 0))
        (check-sat)(get-value (x y))
        (get-value ((= (* x x) 3) (= (/ (- @bw_real_1_1 1) @bw_real_1_0) (- (/ 3 2)))))")?;
    assert!(out.starts_with("sat\n"), "{out}");
    assert_eq!(out.matches(" true)").count(), 2, "{out}");
    Ok(())
}

#[test]
fn perturbed_odd_part_cannot_validate_the_even_root_alone() -> Result<(), Error> {
    // At x²=2 the cubic equals x/1024, which cannot vanish.
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const a Bool)
        (assert (=> a (= (+ 6 (* (- (/ 2047 1024)) x) (* (- 3) x x) (* x x x)) 0)))
        (assert (=> a (= (* y y) 8)))
        (assert (=> a (= y (* (- 2) x))))
        (check-sat-assuming (a))
        (assert (= x 1))(assert (= y 0))
        (check-sat-assuming ((not a)))
        (get-value ((= x 1) (= y 0) (not a)))")?;
    let lines: Vec<_> = out.lines().collect();
    assert_eq!(lines.len(), 3, "{out}");
    assert!(matches!(lines[0], "unsat" | "unknown"), "{out}");
    assert_eq!(lines[1], "sat");
    assert_eq!(lines[2].matches(" true)").count(), 3, "{out}");
    Ok(())
}

#[test]
fn scaled_square_and_nonproportional_perturbation() -> Result<(), Error> {
    for power in ["(* x x x)", "(* x x x x x)"] {
        let out = run(&format!(
            "(set-logic QF_NRA)
            (declare-const x Real)(declare-const y Real)
            (define-fun t () Real (- y (/ 1 3)))
            (assert (= {power} (- 2)))(assert (> t 0))
            (push 1)
            (assert (= (* t t) (* (/ 9 4) x x)))
            (check-sat)(get-value (x y))
            (get-value ((= (/ t x) (- (/ 3 2)))
                (= (- @bw_real_1_1 (/ 1 3)) (* (- (/ 3 2)) @bw_real_1_0))))
            (pop 1)
            (assert (= (* t t) (+ (* (/ 9 4) x x) 1)))
            (check-sat-assuming ((= (/ t x) (- (/ 3 2)))))"
        ))?;
        let lines: Vec<_> = out.lines().collect();
        assert_eq!(lines.len(), 4, "{out}");
        assert_eq!(lines[0], "sat");
        assert_eq!(lines[2].matches(" true)").count(), 2, "{out}");
        assert!(matches!(lines[3], "unsat" | "unknown"), "{out}");
    }
    Ok(())
}

#[test]
fn shared_radicals_also_work_in_a_product_basis() -> Result<(), Error> {
    for (d, e) in [("2", "18"), ("(/ 1 1049088)", "(/ 9 1049088)")] {
        let out = run(&format!(
            "(set-logic QF_NRA)
            (declare-const x Real)(declare-const a Real)(declare-const b Real)
            (assert (= (* x x x x x) 2))
            (assert (= (* a a) {d}))(assert (= (* b b) {e}))
            (assert (< a 0))(assert (> b 0))
            (check-sat)(get-value (x a b))
            (get-value ((= (/ (* x b) (* x a)) (- 3))
                (= (* (- 3) @bw_real_1_1) @bw_real_1_2)
                (= (/ @bw_real_1_2 @bw_real_1_1) (- 3))))"
        ))?;
        assert!(out.starts_with("sat\n"), "{out}");
        assert_eq!(out.matches(" true)").count(), 3, "{out}");
    }
    Ok(())
}

#[test]
fn product_basis_proposes_centered_coordinates_and_checks_the_sign() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (define-fun a () Real (- y (/ 1 3)))
        (define-fun b () Real (+ z (/ 1 3)))
        (assert (= (* x x x) 2))
        (assert (= (* a a) 2))(assert (= (* b b) (/ 49 8)))
        (assert (> a 0))(assert (< b 0))
        (check-sat)(get-value (x y z a b))
        (get-value ((= (/ @bw_real_1_4 @bw_real_1_3) (- (/ 7 4)))
            (= (/ (* x b) (* x a)) (- (/ 7 4)))))")?;
    assert!(out.starts_with("sat\n"), "{out}");
    assert_eq!(out.matches(" true)").count(), 2, "{out}");
    Ok(())
}
