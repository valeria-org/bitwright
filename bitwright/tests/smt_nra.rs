//! Exact rational witnesses and sound relaxations of real products.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn run(s: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn fractional_products_are_unrounded_in_models_and_fresh_reads() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (define-fun p () Real (* x y))
        (assert (= x 0.5))(assert (= y (- (/ 3 5))))
        (assert (< (* x x) x))
        (assert (= (* p p) 0.09))
        (check-sat)
        (get-value (x y p (* p x) (* 2 p x y) (< (* x x) x)))
        (check-sat-assuming ((distinct (* y x) (- 0.3))))
        (check-sat)
        (get-value ((* p p)))")?;
    assert_eq!(
        out,
        "sat\n((x (/ 1.0 2.0)) (y (- (/ 3.0 5.0))) (p (- (/ 3.0 10.0))) ((* p x) (- (/ 3.0 20.0))) ((* 2 p x y) (/ 9.0 50.0)) ((< (* x x) x) true))\nunsat\nsat\n(((* p p) (/ 9.0 100.0)))\n"
    );
    Ok(())
}

#[test]
fn signs_and_zero_divisors_hold_over_the_entire_real_line() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (check-sat-assuming ((= (* x y) 0) (distinct x 0) (distinct y 0)))
        (check-sat-assuming ((> x 0) (< y 0) (>= (* x y) 0)))
        (check-sat-assuming ((< x 0) (< y 0) (<= (* x y) 0)))
        (check-sat-assuming ((= x 0) (= y (- 1.25)) (= (* x y) 0)))
        (check-sat-assuming ((> x 0) (< y 1) (> y 0) (< (* x y) x)))")?;
    assert_eq!(out, "unsat\nunsat\nunsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn endpoint_planes_follow_assertions_assumptions_and_pop() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (assert (! (and (>= x (- 0.5)) (<= x 1.5)) :named interval))
        (assert (! (and (>= y (- 1.25)) (<= y 0.25)) :named range))
        (assert (! (>= (* x y) (/ 5 8)) :named area))
        (check-sat-assuming ((> (* x y) (/ 5 8))))
        (get-unsat-core)
        (get-unsat-assumptions)
        (push 1) (assert (= x (- 0.5))) (check-sat)
        (get-value (y (* x y))) (pop 1)
        (check-sat-assuming ((< y 0) (>= x 0)))
        (check-sat)")?;
    assert_eq!(
        out,
        "unsat\n(interval range area)\n((> (* x y) (/ 5 8)))\nsat\n((y (- (/ 5.0 4.0))) ((* x y) (/ 5.0 8.0)))\nunsat\nsat\n"
    );
    Ok(())
}

#[test]
fn quadratic_intervals_keep_both_endpoints_and_polarities() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const b Bool)
        (define-fun q () Real (* (- (* 3 x) 4) (- (* 3 x) 4)))
        (assert (= b (< q 9)))
        (check-sat-assuming ((= x (/ 1 3)) b))
        (check-sat-assuming ((= x (/ 7 3)) (not b)))
        (check-sat-assuming ((not b) (> x (/ 1 3)) (< x (/ 7 3))))
        (check-sat-assuming ((= q 9) (> x 2)))
        (get-value (x q b))
        (check-sat-assuming ((> (- 9 q) 0) (not b)))
        (check-sat-assuming ((>= (- 9 q) 0) (not b)))")?;
    assert_eq!(
        out,
        "unsat\nsat\nunsat\nsat\n((x (/ 7.0 3.0)) (q 9.0) (b false))\nunsat\nsat\n"
    );
    Ok(())
}

#[test]
fn expansion_preserves_cancellation_cross_terms_and_constant_offsets() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (define-fun q () Real (+ (* 2 x x) (* 4 x y) (* 3 y y) (- (* 4 x)) (- (* 4 y)) 2))
        (check-sat-assuming ((distinct (* (+ x y) (- x y)) (- (* x x) (* y y)))))
        (check-sat-assuming ((< q 0)))
        (check-sat-assuming ((<= q 0) (distinct x 1)))
        (check-sat-assuming ((= q 0)))
        (get-value (x y q))
        (check-sat-assuming ((> (- q) 0)))
        (check-sat-assuming ((< (- (* x x) (* y y)) 0) (= x 1) (= y 2)))")?;
    assert_eq!(
        out,
        "unsat\nunsat\nunsat\nsat\n((x 1.0) (y 0.0) (q 0.0))\nunsat\nsat\n"
    );
    Ok(())
}

#[test]
fn irrational_and_rational_witnesses_are_separate_models() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)
        (assert (> x 0))
        (check-sat-assuming ((= (* x x) 2)))
        (get-model)
        (check-sat-assuming ((= (* x x) 2) (< x (/ 7 5))))
        (check-sat-assuming ((= (* x x) (/ 4 9))))
        (get-value (x))")?;
    assert_eq!(
        out,
        "sat\n(\n  (define-fun x () Real (as @bw_real_1_0 Real))\n)\nunsat\nsat\n((x (/ 2.0 3.0)))\n"
    );
    Ok(())
}

#[test]
fn products_rollback_with_declarations_and_rejected_commands() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)
        (assert (= x 0.5))
        (push 1) (declare-const y Real) (assert (= (* x y) 3)) (check-sat)
        (get-value (y)) (pop 1)
        (declare-const y Real) (assert (= (* x y) 4))
        (check-sat)
        (assert (= (* y y) false))
        (get-value (x y (* y y)))
        (check-sat-assuming ((distinct (* y y) 64)))")?;
    let lines = out.lines().collect::<Vec<_>>();
    assert_eq!(&lines[..3], ["sat", "((y 6.0))", "sat"]);
    assert!(lines[3].starts_with("(error "), "{out}");
    assert_eq!(
        &lines[4..],
        ["((x (/ 1.0 2.0)) (y 8.0) ((* y y) 64.0))", "unsat"]
    );
    Ok(())
}

#[test]
fn propagation_limit_stops_real_refinement() -> Result<(), Error> {
    let mut cfg = Config::default();
    cfg.prove.max_propagations = 1;
    let mut out = String::new();
    smtlib::run(
        &mut Context::new(),
        "(set-logic QF_NRA) (declare-const x Real)
         (assert (= (* x x) 25)) (check-sat)",
        &cfg,
        &mut out,
    )?;
    assert_eq!(out, "unknown\n");
    Ok(())
}

#[test]
fn arithmetic_logics_keep_their_own_sorts_and_product_rules() -> Result<(), Error> {
    for s in [
        "(set-logic QF_LRA) (declare-const x Real) (assert (= (* x x) 4))",
        "(set-logic QF_LIRA) (declare-const x Real) (assert (> (* x x) 0))",
        "(set-logic QF_NRA) (declare-const x Int)",
        "(set-logic QF_NRA) (declare-const x Real) (assert (= (mod x 3) 2))",
    ] {
        assert!(run(s)?.starts_with("(error "), "{s}");
    }
    Ok(())
}

#[test]
fn an_overflow_is_decided_and_leaves_the_next_query_usable() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (define-fun large () Real (* x x))
        (define-fun small () Real (* y y))
        (assert (= x 100000000000000000000))
        (assert (= y 0.125))
        (check-sat)
        (get-value (small))
        (check-sat-assuming ((> large 0)))
        (check-sat-assuming ((= small (/ 1 64))))
        (get-value (small))")?;
    assert_eq!(
        out,
        "sat\n((small (/ 1.0 64.0)))\nsat\nsat\n((small (/ 1.0 64.0)))\n"
    );
    Ok(())
}

#[test]
fn a_deadline_during_refinement_hides_the_linear_candidate() -> Result<(), Error> {
    use std::cell::Cell;
    struct Timer(Cell<u64>);
    impl bitwright::engine::Clock for Timer {
        fn now_ticks(&self) -> u64 {
            let value = self.0.get();
            self.0.set(value + 1);
            value
        }
    }
    let mut out = String::new();
    smtlib::run_within(
        &mut Context::new(),
        "(set-logic QF_NRA) (declare-const x Real)
         (assert (= (* x x) 81)) (check-sat) (get-model)",
        &Config::default(),
        &Timer(Cell::new(0)),
        4,
        &mut out,
    )?;
    assert!(out.starts_with("unknown\n(error "), "{out}");
    Ok(())
}

#[test]
fn shared_factors_keep_zero_and_negative_cases() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (check-sat-assuming ((> x 0) (< y 2) (>= (* x y) (* 2 x))))
        (check-sat-assuming ((> x 0) (< y z) (>= (* x y) (* x z))))
        (check-sat-assuming ((< x 0) (< y z) (<= (* x y) (* x z))))
        (check-sat-assuming ((= x 0) (< y z) (= (* x y) (* x z))))
        (check-sat-assuming ((= (* x x) (* y y)) (distinct x y) (distinct x (- y))))
        (check-sat-assuming ((= (* x x) (* y y)) (= x (- 3)) (= y 3)))")?;
    assert_eq!(out, "unsat\nunsat\nunsat\nsat\nunsat\nsat\n");
    Ok(())
}

#[test]
fn only_asserted_affine_aliases_can_reduce_products() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (assert (= (* x y) 6))
        (push 1) (assert (= (+ x y) 5))
        (check-sat-assuming ((< x y))) (get-value (x y))
        (check-sat-assuming ((= x y))) (pop 1)
        (check-sat-assuming ((= (+ x y) 4)))
        (check-sat-assuming ((or (= (+ x y) 4) (= x 3)) (= y 2)))
        (check-sat-assuming ((= x 1)))")?;
    assert_eq!(out, "sat\n((x 2.0) (y 3.0))\nunsat\nunsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn rational_power_endpoints_require_exact_roots() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)
        (check-sat-assuming ((= (* x x x) (- (/ 8 27)))))
        (get-value (x))
        (check-sat-assuming ((> (* x x x) (- (/ 8 27))) (<= x (- (/ 2 3)))))
        (check-sat-assuming ((= (* x x x x) 16) (< x 0)))
        (get-value (x))
        (check-sat-assuming ((< (* x x x x) 0)))
        (check-sat-assuming ((= (* x x x) 2)))
        (get-value ((= (* x x x) 2) (> x 1) (< x 2) (< (* x x) 2)))
        (check-sat-assuming ((= (* x x x) 2) (<= x 1)))
        (check-sat-assuming ((= (* x x x) 2) (>= x 2)))")?;
    assert_eq!(
        out,
        "sat\n((x (- (/ 2.0 3.0))))\nunsat\nsat\n((x (- 2.0)))\nunsat\nsat\n\
         (((= (* x x x) 2) true) ((> x 1) true) ((< x 2) true) ((< (* x x) 2) true))\n\
         unsat\nunsat\n"
    );
    Ok(())
}

#[test]
fn relaxed_products_are_only_proposals_for_witnesses() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (check-sat-assuming ((= (* x y) (/ 41 13))))
        (get-value ((= (* x y) (/ 41 13))))
        (check-sat-assuming ((= (* x y) (- (/ 7 11)))))
        (get-value ((= (* x y) (- (/ 7 11)))))")?;
    assert_eq!(
        out,
        "sat\n(((= (* x y) (/ 41 13)) true))\nsat\n(((= (* x y) (- (/ 7 11))) true))\n"
    );
    Ok(())
}

#[test]
fn weighted_square_bounds_apply_only_at_their_asserted_scope() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)(declare-const b Bool)
        (define-fun radius () Real (+ (* 4 x x) (* 9 y y) (* 16 z z)))
        (define-fun volume () Real (* x y z))
        (push 1) (assert (< radius 36))
        (check-sat-assuming ((>= volume 9)))
        (check-sat-assuming ((<= volume (- 9))))
        (pop 1)
        (assert (or b (< radius 36)))
        (check-sat-assuming ((= x 2) (= y 2) (= z 3) b))
        (check-sat-assuming ((= x 2) (= y 2) (= z 3) (not b)))
        (check-sat-assuming ((< (- (* x x) (* y y)) 1) (= x 5) (= y 5) b))
        (check-sat-assuming ((<= (* x x) 0) (< (* y y) 1) (= (* x y) 0)))")?;
    assert_eq!(out, "unsat\nunsat\nsat\nunsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn affine_magnitude_bounds_handle_shifts_and_closed_endpoints() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (define-fun v () Real (- (* 2 x) 1))
        (assert (<= (+ (* v v) (* y y)) 9))
        (check-sat-assuming ((> x 2)))
        (check-sat-assuming ((= x 2) (= y 0)))
        (check-sat-assuming ((> (* x y) 6)))
        (check-sat-assuming ((= x (- 1)) (= y 0)))")?;
    assert_eq!(out, "unsat\nsat\nunsat\nsat\n");
    Ok(())
}

#[test]
fn monotone_powers_can_compare_a_rational_endpoint_without_extracting_a_root() -> Result<(), Error>
{
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)
        (define-fun s () Real (+ (/ x 5) 1))
        (check-sat-assuming ((>= s (- 0.8)) (< (* s s s s s) (- 0.8))))
        (check-sat-assuming ((<= s (- 0.8)) (< (* s s s s s s) 0.1)))
        (check-sat-assuming ((> s (- 1)) (< s 1) (> (* s s s s) 3)))
        (check-sat-assuming ((= s (- 2)) (> (* s s s s) 3)))")?;
    assert_eq!(out, "unsat\nunsat\nunsat\nsat\n");
    Ok(())
}

#[test]
fn bounded_products_can_need_an_interior_value_for_both_factors() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (assert (and (> x 1) (< x 2) (> y 0) (< y 1)))
        (assert (= (* x y) 1))
        (check-sat) (get-value ((= (* x y) 1) (> x 1) (< y 1)))")?;
    assert_eq!(
        out,
        "sat\n(((= (* x y) 1) true) ((> x 1) true) ((< y 1) true))\n"
    );
    Ok(())
}

#[test]
fn explicit_finite_scalars_distribute_over_shared_affine_terms() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const u Real) (declare-const v Real)
        (declare-const x Real) (declare-const y Real)
        (assert (or (= u 0) (= u 1)))
        (assert (or (= v 1) (= v 0)))
        (assert (= (+ u v) 1))
        (define-fun cost () Real (+ (* 2 x) (* 3 y) 5))
        (define-fun total () Real (+ (* u cost) (* cost v)))
        (check-sat-assuming ((distinct total cost)))
        (check-sat-assuming ((> total 0) (< cost 0)))
        (check-sat-assuming ((< total 0)))
        (get-value ((= total cost) (< cost 0)))")?;
    assert_eq!(
        out,
        "unsat\nunsat\nsat\n(((= total cost) true) ((< cost 0) true))\n"
    );
    Ok(())
}

#[test]
fn rational_finite_affine_scalars_preserve_zero_and_scope() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real) (declare-const y Real) (declare-const z Real)
        (declare-const b Bool)
        (define-fun listed () Bool (or (= x (- 0.5)) (= x (/ 1 3)) (= x 2)))
        (define-fun cost () Real (+ y z))
        (define-fun total () Real (* (+ (* 3 x) 1) cost))
        (push 1) (assert listed) (assert (= total (* 2 cost)))
        (check-sat-assuming ((> cost 0) (distinct x (/ 1 3))))
        (check-sat-assuming ((= cost 0) (= x 2)))
        (pop 1)
        (assert (or b listed))
        (check-sat-assuming (b (= x 1) (= cost 2) (= total 8)))
        (check-sat-assuming ((not b) (= x 1)))
        (check-sat-assuming ((or (= x 0) (= y 1)) b (= x 1) (= y 1) (= z 1) (= total 8)))")?;
    assert_eq!(out, "unsat\nsat\nsat\nunsat\nsat\n");
    Ok(())
}

#[test]
fn shifted_diagonal_forms_with_pairwise_separation_have_rational_models() -> Result<(), Error> {
    let mut input = "(set-logic QF_NRA)(declare-const b Bool)(assert (not b))".to_string();
    for i in 0..5 {
        input.push_str(&format!(
            "(declare-const x{i} Real)(declare-const y{i} Real)
             (define-fun u{i} () Real (- (* 2 x{i}) 7))
             (define-fun v{i} () Real (+ (* 3 y{i}) 1))
             (assert (= (+ (* u{i} u{i}) (* v{i} v{i})) 4))"
        ));
        for j in 0..i {
            input.push_str(&format!("(assert (<= (+ (* u{i} u{j}) (* v{i} v{j})) 2))"));
        }
    }
    input.push_str(
        "(check-sat)(get-value (b (= (+ (* u4 u4) (* v4 v4)) 4)))
         (check-sat-assuming (b))",
    );
    let out = run(&input)?;
    assert_eq!(
        out,
        "sat\n((b false) ((= (+ (* u4 u4) (* v4 v4)) 4) true))\nunsat\n"
    );
    Ok(())
}

#[test]
fn overlapping_squared_terms_and_other_assertions_must_all_be_replayed() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (assert (= (+ (* x x) (* (+ x 1) (+ x 1))) 5))
        (assert (= (+ (* x x) (* y y)) 1))
        (check-sat-assuming ((= x 1) (= y 0)))
        (check-sat-assuming ((= x 2)))
        (check-sat-assuming ((= x 1) (= y 1)))")?;
    assert_eq!(out, "sat\nunsat\nunsat\n");
    Ok(())
}

#[test]
fn binary_domains_preserve_affine_factors_and_guarded_exceptions() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const b Bool)
        (define-fun cost () Real (- y 1))
        (define-fun p () Real (* (+ (* 3 x) 1) cost))
        (define-fun listed () Bool (or (= x 2) (= x (- 1))))
        (assert (>= y 1))
        (push 1) (assert listed)
        (check-sat-assuming ((> p (* 7 cost))))
        (check-sat-assuming ((< p (* (- 2) cost))))
        (check-sat-assuming ((= x 2) (= p (* (- 2) cost))))
        (get-value ((= cost 0) (= p 0)))
        (pop 1)
        (assert (or b listed))
        (check-sat-assuming (b (= x 3) (= y 2) (= p 10)))
        (check-sat-assuming ((not b) (= x 3)))")?;
    assert_eq!(
        out,
        "unsat\nunsat\nsat\n(((= cost 0) true) ((= p 0) true))\nsat\nunsat\n"
    );
    Ok(())
}

#[test]
fn large_finite_domains_still_supply_product_bounds() -> Result<(), Error> {
    let choices = (3..=19)
        .map(|k| format!("(= x {k})"))
        .collect::<Vec<_>>()
        .join(" ");
    let out = run(&format!(
        "(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const b Bool)
        (define-fun listed () Bool (or {choices}))
        (define-fun p () Real (* x y))
        (assert (>= y 0))
        (push 1) (assert listed)
        (check-sat-assuming ((> p (* 19 y))))
        (check-sat-assuming ((< p (* 3 y))))
        (check-sat-assuming ((= x 12) (= y 2) (= p 24)))
        (pop 1)
        (assert (or b listed))
        (check-sat-assuming (b (= x 23) (= y 1) (= p 23)))"
    ))?;
    assert_eq!(out, "unsat\nunsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn propagate_rational_roots_through_equations_and_recheck_signs() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (declare-const t Real)(declare-const z Real)
        (assert (and (> x 0) (> y 0) (> t 0) (< z 0)))
        (define-fun lengths () Bool (= (+ (* x x) 1) (* y y)))
        (define-fun scaled () Bool (= (* z z) (* 4 y y)))
        (define-fun weight () Bool (= (* t (+ x y)) 1))
        (assert (and lengths scaled weight))
        (check-sat)
        (get-value (lengths scaled weight (< z 0)))
        (check-sat-assuming ((= x 1)))
        (get-value ((= (* y y) 2) (= z (* (- 2) y)) (= t (- y 1))))
        (check-sat-assuming ((= x 0)))
        (check-sat)
        (get-value ((= (* t (+ x y)) 1)))")?;
    assert_eq!(
        out,
        "sat\n((lengths true) (scaled true) (weight true) ((< z 0) true))\nsat\n(((= (* y y) 2) true) ((= z (* (- 2) y)) true) ((= t (- y 1)) true))\nunsat\nsat\n(((= (* t (+ x y)) 1) true))\n"
    );
    Ok(())
}

#[test]
fn rational_samples_respect_open_intervals_and_boolean_assumptions() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const t Real)
        (declare-const b Bool)
        (define-fun between () Bool (and (> t 3.1415926) (< t 3.1415927)))
        (define-fun outside () Bool (> (+ (* x x) (* y y)) t))
        (assert (and between (< x 3) (< y 2) (> x 1) (> y 0)))
        (assert (= b outside))
        (check-sat-assuming (b))
        (get-value (b outside between))
        (check-sat-assuming (b (= t 3.1415927)))
        (check-sat-assuming ((not b)))
        (get-value (b outside between))")?;
    assert_eq!(
        out,
        "sat\n((b true) (outside true) (between true))\nunsat\nsat\n((b false) (outside false) (between true))\n"
    );
    Ok(())
}

#[test]
fn negative_coordinate_proposals_cannot_bypass_an_extra_equation() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const t Real)
        (assert (and (< x 0) (> y 0) (< t 0)))
        (assert (= (+ (* x x) 1) (* y y)))
        (assert (= (* t (- y x)) (- 1)))
        (check-sat)
        (get-value ((< x 0) (> y 0) (< t 0) (= (* t (- y x)) (- 1))))
        (check-sat-assuming ((= x (- 0.75)) (= y 2)))
        (check-sat-assuming ((= x (- 0.75)) (= y 1.25) (= t (- 0.5))))")?;
    assert_eq!(
        out,
        "sat\n(((< x 0) true) ((> y 0) true) ((< t 0) true) ((= (* t (- y x)) (- 1)) true))\nunsat\nsat\n"
    );
    Ok(())
}

#[test]
fn a_common_weighted_norm_bounds_both_signs_of_shifted_products() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (define-fun f () Real (- (* 2 x) 1))
        (define-fun g () Real (+ (* 3 y) 2))
        (define-fun p () Real (* f g))
        (push 1) (assert (<= (+ (* 4 x x) (* 9 y y)) 36))
        (check-sat-assuming ((> (* x y) 3)))
        (check-sat-assuming ((< (* x y) (- 3))))
        (check-sat-assuming ((= x 1.8) (= y 1.6) (= (* x y) 2.88)))
        (pop 1)
        (assert (< (+ (* f f) (* g g)) 25))
        (check-sat-assuming ((>= p 12.5)))
        (check-sat-assuming ((<= p (- 12.5))))
        (check-sat-assuming ((= f 3) (= g 3) (= p 9)))")?;
    assert_eq!(out, "unsat\nunsat\nsat\nunsat\nunsat\nsat\n");
    Ok(())
}

#[test]
fn independent_norms_and_repeated_coordinates_keep_their_full_magnitude() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (declare-const z Real)(declare-const w Real)
        (assert (<= (+ (* x x) (* z z)) 1))
        (assert (<= (+ (* y y) (* w w)) 1))
        (assert (= x 1)) (assert (= y 1))
        (check-sat-assuming ((= (* x y) 1)))
        (check-sat-assuming ((= (* x x) 1)))
        (check-sat-assuming ((= (* (- x) y) (- 1))))")?;
    assert_eq!(out, "sat\nsat\nsat\n");
    Ok(())
}

#[test]
fn proportional_products_share_an_exact_residual_across_assertions() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (declare-const z Real)(declare-const t Real)
        (declare-const p Real)(declare-const q Real)
        (define-fun a () Real (+ (* 2 x) (* 3 y)))
        (define-fun b () Real (- z t))
        (assert (= p (* (+ a 1) (- b 2))))
        (assert (= q (* (+ 1 (* 3 b)) (- 3 (* 2 a)))))
        (define-fun s () Real (+ (* 6 p) q))
        (define-fun u () Real (- (* 15 b) (* 14 a) 9))
        (check-sat-assuming ((distinct s u)))
        (check-sat-assuming ((= x 0) (= y 0) (= z 1) (= t 0)))
        (get-value ((= s u)))")?;
    assert_eq!(out, "unsat\nsat\n(((= s u) true))\n");
    Ok(())
}

#[test]
fn unrelated_linear_directions_keep_distinct_products() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (assert (= x 1))(assert (= y 2))(assert (= z 3))
        (assert (= (* (+ x y) z) 9))
        (assert (= (* (- x y) z) (- 3)))
        (check-sat)")?;
    assert_eq!(out, "sat\n");
    Ok(())
}

#[test]
fn dense_squares_keep_all_endpoint_planes() -> Result<(), Error> {
    let mut script = String::from("(set-logic QF_NRA)");
    let mut sum = String::from("(+");
    let mut squares = String::from("(+");
    for i in 0..80 {
        script.push_str(&format!(
            "(declare-const x{i} Real)(assert (and (>= x{i} 0) (<= x{i} 1)))"
        ));
        sum.push_str(&format!(" x{i}"));
        squares.push_str(&format!(" (* x{i} x{i})"));
    }
    script.push_str(&format!(
        "(assert (= {squares}) 80))
        (check-sat-assuming ((<= {sum}) 79)))
        (check-sat)
        (get-value (x0 x79))"
    ));
    assert_eq!(run(&script)?, "unsat\nsat\n((x0 1.0) (x79 1.0))\n");
    Ok(())
}

#[test]
fn shifted_squares_project_both_endpoints_without_leaking_them() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (assert (<= (+ (* (- 9 (* 3 x)) (- 9 (* 3 x))) (* 4 y y)) 9))
        (check-sat-assuming ((< x 2)))
        (check-sat-assuming ((> x 4)))
        (push 1)
        (assert (<= (+ (* (- 3 x) (- 3 x)) (* (- y 3) (- y 3))) 1))
        (check-sat)
        (pop 1)
        (check-sat-assuming ((= x 2) (= y 0)))
        (check-sat-assuming ((= x 4) (= y 0)))")?;
    assert_eq!(out, "unsat\nunsat\nunsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn separate_opposite_inequalities_give_an_affine_substitution() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const z Real)(declare-const y Real)(declare-const x Real)
        (declare-const b Bool)
        (define-fun p () Real (+ (* x x) (* y y) (* z z) z (* (- 3) x) (* (- 3) y) (- 2)))
        (assert (<= z (+ x y 1)))
        (assert (<= p 0))
        (check-sat-assuming ((<= (+ x y 1) z) (distinct x 0)))
        (push 1)
        (assert (>= z (+ x y 1)))
        (check-sat-assuming ((or (distinct z 1) (distinct y 0))))
        (check-sat-assuming ((< p 0)))
        (pop 1)
        (assert (or b (>= z (+ x y 1))))
        (assert (>= z (- (+ x y 1) 1)))
        (check-sat-assuming (b (= z 0) (= x 0) (= y 0)))")?;
    assert_eq!(out, "unsat\nunsat\nunsat\nsat\n");
    Ok(())
}

#[test]
fn bounded_coordinate_survives_completing_mixed_squares() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const z Real)(declare-const y Real)(declare-const x Real)
        (declare-const b Bool)
        (define-fun p () Real (+ (* x x) (* 2 x z) (* y y) (* 4 y z) (* 6 z z)))
        (assert (= b (< p 4)))
        (check-sat-assuming ((>= z 2) b))
        (check-sat-assuming ((<= z (- 2)) b))
        (check-sat-assuming ((>= z 2) (<= p 3)))
        (check-sat-assuming ((= z 2) (= x (- 2)) (= y (- 4)) (= p 4)))
        (check-sat-assuming ((= z 0) b))")?;
    assert_eq!(out, "unsat\nunsat\nunsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn implied_conjuncts_require_their_boolean_units() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const z Real)(declare-const y Real)(declare-const x Real)
        (declare-const b Bool)(declare-const c Bool)
        (define-fun p () Real (+ (* x x) (* y y) (* z z) z (* (- 3) x) (* (- 3) y) (- 2)))
        (assert (or b c))
        (assert (=> c (<= z (+ x y 1))))
        (assert (not (and c (< z (+ x y 1)))))
        (assert (<= p 0))
        (check-sat-assuming ((not b) (distinct x 0)))
        (check-sat-assuming (b (not c) (= z 0) (= x 0) (= y 0)))
        (push 1)
        (assert (not b))
        (check-sat-assuming ((< p 0)))
        (pop 1)
        (check-sat-assuming ((< p 0) (= z 0) (= x 0) (= y 0)))")?;
    assert_eq!(out, "unsat\nsat\nunsat\nsat\n");
    Ok(())
}

#[test]
fn scaled_real_witness_preserves_scoped_boolean_choices_and_exact_values() -> Result<(), Error> {
    let output = run("(set-logic QF_NRA)
        (declare-const a Real)
        (declare-const b Real)
        (declare-const c Real)
        (declare-const d Real)
        (declare-const e Real)
        (declare-const f Real)
        (declare-const p Bool)
        (define-fun u () Real (+ (* d (+ e 1)) f))
        (define-fun v () Real (- (* e (- f 1)) a))
        (define-fun bounds () Bool
          (and (< (- 1.125) (+ (* a (- b 1)) (* 0.5 c)))
               (< (- (* b (+ c 1)) d) (- 1.125))
               (< (+ (* c (+ d 1)) e) (- 1.625))
               (< 0.125 u) (< (- 0.375) v)
               (< (- 1.875) (- (* f (+ a 1)) b))))
        (assert bounds)
        (assert (or p (= u 0.25)))
        (assert (or p (= v (- 0.25))))
        (check-sat-assuming ((not p)))
        (get-value (bounds p u v (* u v)))
        (check-sat-assuming ((not p) (= u 0)))
        (check-sat-assuming ((not p)))")?;
    assert_eq!(
        output,
        "sat\n((bounds true) (p false) (u (/ 1.0 4.0)) (v (- (/ 1.0 4.0))) ((* u v) (- (/ 1.0 16.0))))\nunsat\nsat\n"
    );
    Ok(())
}

#[test]
fn product_of_irrational_axis_lengths_can_bound_a_real_product_exactly() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (assert (<= (+ (* x x) (* y y)) 2))
        (check-sat-assuming ((> (* x y) 1)))
        (check-sat-assuming ((< (* x y) (- 1))))
        (check-sat-assuming ((= x 1) (= y 1) (= (* x y) 1)))
        (check-sat-assuming ((< (+ (* x x) (* y y)) 2) (>= (* x y) 1)))
        (reset)
        (set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (define-fun f () Real (- 1 (* 2 x)))
        (define-fun g () Real (+ 2 (* 3 y)))
        (assert (<= (+ (* f f) (* 4 g g)) 8))
        (check-sat-assuming ((> (* f g) 2)))
        (check-sat-assuming ((= f 2) (= g 1) (= (* f g) 2)))")?;
    assert_eq!(out, "unsat\nunsat\nsat\nunsat\nunsat\nsat\n");
    Ok(())
}

#[test]
fn rational_samples_reach_open_corners_and_thin_affine_bands() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (push 1)
        (assert (< (- 1.5) x 1.5))(assert (< (- 1.5) y 1.5))(assert (< (- 1.5) z 1.5))
        (assert (> (* x x) 1.5))(assert (> (* y y) 1.5))(assert (> (* z z) 1.5))
        (assert (< (* x y) 0))(assert (> (* y z) 0))
        (check-sat)
        (pop 1)
        (assert (> x 0))(assert (> y x))(assert (< y 2))
        (assert (> z 0.1))(assert (< z 0.2))
        (assert (> (* x x) 1.5))(assert (< (* y (- y x)) z))
        (check-sat)
        (get-value ((> y x) (< (* y (- y x)) z)))
        (check-sat-assuming ((<= y x)))")?;
    assert_eq!(
        out,
        "sat\nsat\n(((> y x) true) ((< (* y (- y x)) z) true))\nunsat\n"
    );
    Ok(())
}

#[test]
fn an_affine_slice_can_depend_on_other_product_columns() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (assert (< 1 x 2))(assert (< 2 y 3))
        (assert (> (* x y) 3))
        (define-fun f () Real (+ (* x x) (* y z)))
        (assert (< 0 f (/ 1 1000000)))
        (check-sat)
        (get-value ((< 0 f) (< f (/ 1 1000000))))
        (push 1)
        (assert (= (* y y) 6.25))(assert (= (* x x) 2.25))
        (check-sat)
        (check-sat-assuming ((<= f 0)))")?;
    assert_eq!(
        out,
        "sat\n(((< 0 f) true) ((< f (/ 1 1000000)) true))\nsat\nunsat\n"
    );
    Ok(())
}

#[test]
fn quadratic_relations_reduce_higher_powers_without_choosing_a_root() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const t Real)(declare-const x Real)(declare-const b Bool)
        (define-fun p () Real (* x x (+ (* t (* t (/ 1 3))) (- 1) (* x x x x))))
        (check-sat-assuming ((= (* t t) 3) (> x 0) (<= p 0)))
        (check-sat-assuming ((= (* t t) 3) (< x 0) (<= p 0)))
        (check-sat-assuming ((= t 2) (= x 0) (<= p 0)))
        (push 1)
        (assert (or b (= (* t t) 3)))
        (check-sat-assuming (b (= t 0) (= x 0.5) (< p 0)))
        (pop 1)
        (assert (= (* (+ t 1) (- t 2)) 4))
        (check-sat-assuming ((> (* t t t) (+ (* 7 t) 6))))
        (check-sat-assuming ((< (* t t t) (+ (* 7 t) 6))))
        (check-sat-assuming ((= t 3)))
        (check-sat-assuming ((= t (- 2))))")?;
    assert_eq!(out, "unsat\nunsat\nsat\nsat\nunsat\nunsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn an_expanded_perfect_square_has_a_non_strict_sign() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)
        (define-fun p () Real (+ (* x x x x) (* (- 6) x x x) (* 13 x x) (* (- 12) x) 4))
        (check-sat-assuming ((< p 0)))
        (check-sat-assuming ((> (* (- 3) p) 0)))
        (check-sat-assuming ((= x 1) (<= p 0)))
        (check-sat-assuming ((= x 2) (< (- p 1) 0)))
        (check-sat-assuming ((= x 3) (> p 0)))")?;
    assert_eq!(out, "unsat\nunsat\nsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn narrow_witnesses_near_an_open_endpoint_or_quadratic_vertex() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (define-fun shifted () Real (+ (* (/ 3 4) x) (- (/ 2 3))))
        (define-fun p () Bool (<= (+ (* (/ 4 9) shifted shifted) (* x x)) (/ 4 25)))
        (check-sat-assuming (p))
        (get-value (p))
        (define-fun q () Bool (and (< x (- 2))
          (< (+ (* (+ x 1) (+ x 1)) (/ (* (+ x 1) y) 64)) 1) (> (* x y) (- 1))))
        (check-sat-assuming (q))
        (get-value (q))")?;
    assert_eq!(out, "sat\n((p true))\nsat\n((q true))\n");
    Ok(())
}

#[test]
fn signed_coefficients_need_their_premise_and_open_endpoint() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)(declare-const b Bool)
        (define-fun v () Real (+ 1 (* y (+ 1 z)) (* (- 3) z)))
        (define-fun a () Real (+ 1 y z))
        (define-fun f () Real (- (* x (+ a (* x v))) v))
        (define-fun g () Real (+ (* x (+ (* (- 2) a) (* x (+ (* (- 2) v) (* x a))))) (* 2 v)))
        (assert (and (>= x 0) (<= x 1) (> y 0) (> z 0)))
        (assert (or b (>= (+ (* (- 3) y (+ 1 z)) (* 9 z)) 3)))
        (check-sat-assuming ((not b) (> x 0) (<= f 0)))
        (check-sat-assuming ((not b) (> g 0)))
        (check-sat-assuming ((not b) (<= f 0) (= x 0) (= y 1) (= z 1)))
        (check-sat-assuming (b (= x 0) (= y 2) (= z 1) (< f 0)))")?;
    assert_eq!(out, "unsat\nunsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn shifted_polynomial_coefficients_respect_the_closed_endpoint() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (define-fun t () Real (/ (+ x 2) 3))
        (define-fun v () Real (+ 1 (* y (+ 1 z)) (* (- 3) z)))
        (assert (and (>= x (- 2)) (<= x 1) (> y 0) (> z 0) (<= v 0)))
        (assert (<= (* t (+ 1 y z (* t v))) v))
        (check-sat-assuming ((> x (- 2))))
        (check-sat-assuming ((= x (- 2)) (= y 1) (= z 1)))")?;
    assert_eq!(out, "unsat\nsat\n");
    Ok(())
}

#[test]
fn odd_factors_need_a_known_sign_before_square_reduction() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)(declare-const x Real)
        (define-fun p () Real (* x (+ (* x x x x) (* (- 6) x x x) (* 13 x x) (* (- 12) x) 4)))
        (check-sat-assuming ((>= x 0) (< p 0)))
        (check-sat-assuming ((<= x 0) (> p 0)))
        (check-sat-assuming ((= x (- 1)) (< p 0)))
        (check-sat-assuming ((= x 0) (<= p 0)))
        (check-sat-assuming ((= x 3) (> p 0)))")?;
    assert_eq!(out, "unsat\nunsat\nsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn square_offsets_prove_strict_signs_only_away_from_zero_factors() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)(declare-const x Real)
        (define-fun p () Real (+ (* x x x x) (* (- 6) x x x) (* 13 x x) (* (- 12) x) 4))
        (define-fun f () Real (+ p (/ 1 100000)))
        (check-sat-assuming ((<= f 0)))
        (check-sat-assuming ((>= (* (- 3) f) 0)))
        (check-sat-assuming ((>= x 0) (< (* x f) 0)))
        (check-sat-assuming ((> x 0) (<= (* x f) 0)))
        (check-sat-assuming ((< x 0) (>= (* x f) 0)))
        (check-sat-assuming ((= x 0) (<= (* x f) 0)))
        (check-sat-assuming ((= x 1) (< (- p (/ 1 100000)) 0)))
        (check-sat-assuming ((= x 2) (<= p 0)))")?;
    assert_eq!(out, "unsat\nunsat\nunsat\nunsat\nunsat\nsat\nsat\nsat\n");
    Ok(())
}

#[test]
fn a_real_product_is_accepted_in_nonlinear_logic() -> Result<(), Error> {
    let out = run(
        "(set-logic QF_NRA)(declare-const x Real)(assert (< (* x x) 9.0))
        (check-sat)(check-sat-assuming ((= x (- 3))))(check-sat-assuming ((= x 3)))",
    )?;
    assert_eq!(out, "sat\nunsat\nunsat\n");
    Ok(())
}

#[test]
fn crossings_probe_guarded_open_intervals() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (assert (>= x 0))(assert (>= y 1))(assert (>= z 1))
        (define-fun guard () Bool (< (+ y z) 0))
        (define-fun p () Real (* x (+ 2 y z (* y z) (* y y) (* z z))))
        (define-fun q () Real (* 7 x (+ 5 y (* 3 y z) (* z z z))))
        (define-fun r () Real (* 7 x (+ (* y y y) (* y z) (* z z z z))))
        (define-fun inside () Bool (and (< 18.999 p 19.001) (< 189.999 q 190.001) (< 56.999 r 57.001)))
        (assert (or guard inside))
        (check-sat)
        (get-value (guard inside))
        (check-sat-assuming ((not inside)))")?;
    assert_eq!(out, "sat\n((guard false) (inside true))\nunsat\n");
    Ok(())
}

#[test]
fn coupled_products_admit_exact_rational_completion() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (declare-const p Real)(declare-const q Real)
        (assert (> q p 0))
        (define-fun a () Real (+ (* p x) (* q y)))
        (define-fun b () Real (+ (* q x) (* p y)))
        (define-fun c () Real (+ (* p z) (* q y)))
        (assert (= a (/ 11 7)))(assert (= b (- (/ 2 11))))(assert (= c (/ 5 13)))
        (check-sat)
        (get-value (a b c))
        (check-sat-assuming ((< a 1)))")?;
    assert_eq!(
        out,
        "sat\n((a (/ 11.0 7.0)) (b (- (/ 2.0 11.0))) (c (/ 5.0 13.0)))\nunsat\n"
    );
    Ok(())
}

#[test]
fn nonnegative_grids_find_coupled_real_products() -> Result<(), Error> {
    use std::fmt::Write as _;
    let mut query = String::from("(set-logic QF_NRA)");
    let value = |i| 1 + (2 * i) % 7;
    for i in 0..12 {
        write!(query, "(declare-const u{i} Real)(assert (>= u{i} 0))").unwrap();
    }
    for i in 0..12 {
        let j = (i + 1) % 12;
        let k = (i + 3) % 12;
        let c = 32 * (value(i) + value(j)) * value(k);
        write!(
            query,
            "(assert (< {} (* 32 (+ u{i} u{j}) u{k}) {}))",
            c - 1,
            c + 1
        )
        .unwrap();
    }
    query.push_str("(check-sat)(get-value ((> u0 0) (> u11 0)))(check-sat-assuming ((< u0 0)))");
    assert_eq!(
        run(&query)?,
        "sat\n(((> u0 0) true) ((> u11 0) true))\nunsat\n"
    );
    Ok(())
}

#[test]
fn a_turn_with_a_limit_goes_through_the_same_stages_as_a_check_without_one() -> Result<(), Error> {
    // The first engine finds these at once. If a stage took the limit of its turn for one of the
    // check, the other engine would have to find them.
    for body in [
        "(assert (>= (+ d a) (+ b b c))) (assert (> d a))
         (assert (= (+ b (* b b)) (+ (* d c c) (* c a) (* a b a) 1)))",
        "(assert (> (+ (* a d) a a 1) a)) (assert (>= b (+ (* d d) d (* d c) 1)))
         (assert (= (+ (* a c) (* a b) a 3) (+ (* d d c) (* a a c) b 4)))",
        "(assert (= (+ b (* c d) 3) (* a d))) (assert (> (+ b (* a c) 2) (+ (* b c) d)))
         (assert (>= d (+ (* c a c) 2)))
         (assert (>= (+ (* a a c) (* d a a) a 4) (+ c (* a b a))))",
    ] {
        let out = run(&format!(
            "(set-logic QF_NRA) (declare-const a Real) (declare-const b Real)
             (declare-const c Real) (declare-const d Real)
             (assert (and (>= a 0) (>= b 0) (>= c 0) (>= d 0))) {body}
             (check-sat) (get-info :decided-by)"
        ))?;
        assert_eq!(out, "sat\n(:decided-by \"RealProducts\")\n", "{body}");
    }
    Ok(())
}
