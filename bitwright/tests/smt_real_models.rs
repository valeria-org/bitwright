//! Exact SAT witnesses and model-scoped abstract values for QF_NRA.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn run(s: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    Ok(out)
}

const ROOT: &str = "(set-logic QF_NRA)
    (declare-const x Real)
    (assert (= (* x x) 2))
    (assert (> x 0))
    (check-sat)";

#[test]
fn exact_model_values_and_fresh_reads() -> Result<(), Error> {
    let out = run(&format!(
        "{ROOT}
        (get-model)
        (get-value (x (* x x) (+ x x) (- x) (/ 1 x) (/ x x) (/ x 0)))
        (get-value ((= (* x x) 2) (< 1.414 x 1.415) (> x 1.415) (= x (/ 2 x))
                    (distinct x (- x) 0) (distinct x 1 x) (ite (> x 1) x 0)))
        (get-value (@bw_real_1_0 (as @bw_real_1_1 Real) (* x @bw_real_1_3)
                    (= @bw_real_1_1 (* x 2)) (= @bw_real_1_3 (* 0.5 x))))
        (get-model)"
    ))?;
    let model = "(\n  (define-fun x () Real (as @bw_real_1_0 Real))\n)";
    assert_eq!(
        out,
        format!(
            "sat\n{model}\n\
         ((x (as @bw_real_1_0 Real)) ((* x x) 2.0) ((+ x x) (as @bw_real_1_1 Real)) ((- x) (as @bw_real_1_2 Real)) ((/ 1 x) (as @bw_real_1_3 Real)) ((/ x x) 1.0) ((/ x 0) 0.0))\n\
         (((= (* x x) 2) true) ((< 1.414 x 1.415) true) ((> x 1.415) false) ((= x (/ 2 x)) true) ((distinct x (- x) 0) true) ((distinct x 1 x) false) ((ite (> x 1) x 0) (as @bw_real_1_0 Real)))\n\
         ((@bw_real_1_0 (as @bw_real_1_0 Real)) ((as @bw_real_1_1 Real) (as @bw_real_1_1 Real)) ((* x @bw_real_1_3) 1.0) ((= @bw_real_1_1 (* x 2)) true) ((= @bw_real_1_3 (* 0.5 x)) true))\n\
         {model}\n"
        )
    );
    Ok(())
}

#[test]
fn abstract_values_are_issued_only_by_successful_reads() -> Result<(), Error> {
    let out = run(&format!(
        "{ROOT}
        (get-value (@bw_real_1_0))
        (get-value (x))
        (get-value ((as @bw_real_1_0 Int)))
        (get-value (@bw_real_1_00))
        (get-value (@bw_real_1_+0))
        (assert (= (as @bw_real_1_0 Real) x))
        (check-sat-assuming ((= @bw_real_1_0 x)))
        (get-value ((= @bw_real_1_0 x)))
        (check-sat)
        (get-value (@bw_real_1_0))
        (get-value (x))
        (get-value (@bw_real_1_0))
        (get-value ((as @bw_real_2_0 Real)))"
    ))?;
    let lines: Vec<_> = out.lines().collect();
    assert_eq!(lines.len(), 14, "{out}");
    for i in [1, 3, 4, 5, 6, 7, 10, 12] {
        assert!(lines[i].starts_with("(error "), "{out}");
    }
    assert_eq!(lines[2], "((x (as @bw_real_1_0 Real)))");
    assert_eq!(lines[8], "(((= @bw_real_1_0 x) true))");
    assert_eq!(lines[9], "sat");
    assert_eq!(lines[11], "((x (as @bw_real_2_0 Real)))");
    assert_eq!(
        lines[13],
        "(((as @bw_real_2_0 Real) (as @bw_real_2_0 Real)))"
    );
    Ok(())
}

#[test]
fn one_field_supports_related_roots_and_exact_conjugates() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real) (declare-const y Real) (declare-const z Real)
        (assert (= (* x x) 2)) (assert (> x 0))
        (assert (= (* y y) 8)) (assert (< y 0))
        (assert (= (* z z) (+ 3 (* 2 x)))) (assert (> z 0))
        (check-sat)
        (get-value ((= y (* (- 2) x)) (= z (+ x 1)) (= (/ 1 z) (- x 1))
                    (* (+ x 1) (- x 1)) (/ z z) (/ z (- z z)) (> x (/ 7 5))))
        (check-sat-assuming ((< x (/ 7 5))))
        (check-sat-assuming ((= y (* (- 2) x))))
        (get-value ((* x y)))")?;
    assert_eq!(
        out,
        "sat\n\
        (((= y (* (- 2) x)) true) ((= z (+ x 1)) true) ((= (/ 1 z) (- x 1)) true) ((* (+ x 1) (- x 1)) 1.0) ((/ z z) 1.0) ((/ z (- z z)) 0.0) ((> x (/ 7 5)) true))\n\
        unsat\nsat\n(((* x y) (- 4.0)))\n"
    );
    Ok(())
}

#[test]
fn unsupported_combinations_do_not_return_a_rational_projection() -> Result<(), Error> {
    for s in [
        "(set-logic QF_NRA) (declare-const x Real) (declare-const y Real)
         (declare-const z Real) (assert (= (* x x) 2))
         (assert (= (* y y) 3)) (assert (= (* z z) 5))",
        "(set-logic QF_UFNRA) (declare-const x Real)
         (declare-fun f (Real) Real) (assert (= (f x) 1)) (assert (= (* x x) 2))",
        "(set-logic QF_NRA) (declare-const x Real)
         (assert (= (* x x) 2)) (assert (= (/ x 0) 1))",
    ] {
        let out = run(&format!("{s} (check-sat) (get-model) (get-value (x))"))?;
        let lines: Vec<_> = out.lines().collect();
        assert_eq!(lines.len(), 3, "{out}");
        assert_eq!(lines[0], "unknown", "{out}");
        assert!(lines[1..].iter().all(|l| l.starts_with("(error ")), "{out}");
    }
    Ok(())
}

#[test]
fn failed_reads_and_unused_products_leave_the_model_intact() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (define-fun bad () Real (* y y))
        (define-fun good () Real (* (+ x 1) (- x 1)))
        (define-fun test () Bool (= (* good x x) 2))
        (define-fun squared ((a Real)) Real (* a a))
        (assert (= y 100000000000000000000))
        (assert (= (* x x) 2))
        (assert (> x 0))
        (check-sat)
        (get-value ((+ x 1) bad))
        (get-value (@bw_real_1_0))
        (get-value (x y good test (squared x)))
        (get-value (@bw_real_1_1))
        (get-value ((squared @bw_real_1_0) (/ (- x x) 0)))
        (get-value ((* y y)))
        (get-value ((= x @bw_real_1_0)))")?;
    let lines: Vec<_> = out.lines().collect();
    assert_eq!(lines.len(), 8, "{out}");
    for i in [1, 2, 4, 6] {
        assert!(lines[i].starts_with("(error "), "{out}");
    }
    assert_eq!(lines[0], "sat");
    assert_eq!(
        lines[3],
        "((x (as @bw_real_1_0 Real)) (y 100000000000000000000.0) (good 1.0) (test true) ((squared x) 2.0))"
    );
    assert_eq!(
        lines[5],
        "(((squared @bw_real_1_0) 2.0) ((/ (- x x) 0) 0.0))"
    );
    assert_eq!(lines[7], "(((= x @bw_real_1_0) true))");
    Ok(())
}

#[test]
fn division_tables_and_abstract_names_follow_their_scopes() -> Result<(), Error> {
    let out = run(&format!(
        "{ROOT}
        (get-value (x))
        (push)
        (assert (= (/ x 0) 3))
        (check-sat)
        (pop)
        (check-sat)
        (get-value (x))
        (reset-assertions)
        (assert (= (* x x) 2)) (assert (< x 0))
        (check-sat)
        (get-value (x (< x 0)))
        (reset)
        {ROOT}
        (get-value (x))
        (get-value (@bw_real_1_0))"
    ))?;
    let (body, last) = out.rsplit_once("(error ").expect("stale reference");
    assert!(last.contains("undeclared symbol"), "{out}");
    assert_eq!(
        body,
        "sat\n((x (as @bw_real_1_0 Real)))\nunknown\n\
        sat\n((x (as @bw_real_2_0 Real)))\n\
        sat\n((x (as @bw_real_3_0 Real)) ((< x 0) true))\n\
        sat\n((x (as @bw_real_4_0 Real)))\n"
    );
    Ok(())
}

#[test]
fn model_names_do_not_capture_declared_symbols_or_stored_function_bodies() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real) (declare-const @bw_real_1_0 Real)
        (define-fun f ((u Real)) Real (+ u @bw_real_1__0))
        (define-fun g ((u Real)) Real (+ u x))
        (assert (= (* x x) 2)) (assert (> x 0))
        (check-sat)
        (get-value (x @bw_real_1_0))
        (get-value ((f 0)))
        (get-value ((g @bw_real_1__0)))
        (declare-const @bw_real_1__1 Real)
        (get-value ((= @bw_real_1__1 (* 2 x))))")?;
    let lines: Vec<_> = out.lines().collect();
    assert_eq!(lines.len(), 6, "{out}");
    assert_eq!(lines[1], "((x (as @bw_real_1__0 Real)) (@bw_real_1_0 0.0))");
    assert!(lines[2].starts_with("(error "), "{out}");
    assert_eq!(lines[3], "(((g @bw_real_1__0) (as @bw_real_1__1 Real)))");
    assert!(lines[4].starts_with("(error "), "{out}");
    assert_eq!(lines[5], "(((= @bw_real_1__1 (* 2 x)) true))");
    Ok(())
}

#[test]
fn wide_comparisons_and_boolean_assumptions_use_the_same_real_model() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real) (declare-const b Bool)
        (assert (= (* x x) 2)) (assert (= b (> x 0)))
        (check-sat-assuming (b))
        (get-value (x b
               (< 1.414213562373095048801688724209698078 x 1.414213562373095048801688724209698079)
               (> (- x) (- 1.414213562373095048801688724209698079))))
        (check-sat-assuming ((not b)))
        (get-value (x b (< x 0) (ite b x (- x))))
        (check-sat-assuming ((= x 0)))")?;
    assert_eq!(
        out,
        "sat\n\
        ((x (as @bw_real_1_0 Real)) (b true) ((< 1.414213562373095048801688724209698078 x 1.414213562373095048801688724209698079) true) ((> (- x) (- 1.414213562373095048801688724209698079)) true))\n\
        sat\n((x (as @bw_real_2_0 Real)) (b false) ((< x 0) true) ((ite b x (- x)) (as @bw_real_2_1 Real)))\nunsat\n"
    );
    Ok(())
}

#[test]
fn historical_zero_divisors_do_not_block_later_models() -> Result<(), Error> {
    let out = run(&format!(
        "{ROOT}
        (check-sat-assuming ((= (/ x 0) 3)))
        (check-sat)
        (get-value (x (/ x 0)))
        (define-fun y () Real (/ (+ x 1) 0))
        (assert (= y 4))
        (check-sat)
        (reset-assertions)
        (assert (= (* x x) 3))
        (check-sat)
        (get-value (x y (/ (+ x 1) 0) (/ x 0) (* x x)))
        (check-sat-assuming ((= y 4)))
        (check-sat)"
    ))?;
    assert_eq!(
        out,
        "sat\nunknown\nsat\n\
        ((x (as @bw_real_2_0 Real)) ((/ x 0) 0.0))\n\
        unknown\nsat\n\
        ((x (as @bw_real_3_0 Real)) (y 0.0) ((/ (+ x 1) 0) 0.0) ((/ x 0) 0.0) ((* x x) 3.0))\n\
        unknown\nsat\n"
    );
    Ok(())
}

#[test]
fn an_abstract_value_can_be_qualified_by_a_real_sort_alias() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (define-sort R () Real)
        (declare-const x R)
        (assert (= (* x x) 2))
        (check-sat)
        (get-value (x))
        (get-value ((as @bw_real_1_0 R) (= (as @bw_real_1_0 R) x)))")?;
    assert_eq!(
        out,
        "sat\n((x (as @bw_real_1_0 Real)))\n\
         (((as @bw_real_1_0 R) (as @bw_real_1_0 Real)) ((= (as @bw_real_1_0 R) x) true))\n"
    );
    Ok(())
}
