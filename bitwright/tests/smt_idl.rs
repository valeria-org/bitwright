//! End-to-end tests for integer difference logic and its session boundary.
#![cfg(all(feature = "smtlib", feature = "prove"))]

use bitwright::{
    Context, Error,
    engine::Clock,
    smtlib::{self, Session},
    solve::Config,
};

fn run(s: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn integer_models_have_no_word_wrap_and_new_queries_use_the_same_assignment() -> Result<(), Error> {
    let out = run("(set-logic QF_IDL)
        (declare-const x Int)
        (declare-fun y () Int)
        (declare-const p Bool)
        (define-fun near ((a Int) (b Int)) Bool (<= (- a b) 4))
        (assert (and (= y 9223372036854775808) (= (- x y) 4)))
        (assert (= p (near x y)))
        (check-sat)
        (get-model)
        (get-value (x y (- y x) (near x y) (<= x 0) (and p (> x y))))
        (get-value ((let ((d (- y x))) (= d (- 4))) (distinct x y)))")?;
    assert!(
        out.contains("(define-fun x () Int 9223372036854775812)"),
        "{out}"
    );
    assert!(out.contains("(define-fun p () Bool true)"));
    assert!(out.contains("((x 9223372036854775812) (y 9223372036854775808) ((- y x) (- 4)) ((near x y) true) ((<= x 0) false) ((and p (> x y)) true))"));
    assert!(out.ends_with("(((let ((d (- y x))) (= d (- 4))) true) ((distinct x y) true))\n"));
    Ok(())
}

#[test]
fn theory_conflicts_do_not_leak_into_later_checks() -> Result<(), Error> {
    let src = "(set-logic QF_IDL)
        (declare-const a Int) (declare-const b Int) (declare-const c Int)
        (declare-const p Bool)
        (assert (! (< a b) :named ab)) (assert (! (< b c) :named bc))
        (assert (! (or p (< c a)) :named either))
        (check-sat-assuming ((not p))) (get-unsat-core) (get-unsat-assumptions)
        (check-sat) (get-value (p (< a c)))
        (push)
        (assert (not p)) (check-sat)
        (pop)
        (check-sat)
        (reset-assertions)
        (assert (= c 19))
        (push)
        (declare-const temp Int)
        (assert (and (= temp 12) (= c temp))) (check-sat)
        (pop)
        (declare-const temp Int)
        (assert (= temp 12)) (check-sat) (get-value (temp c))
        (reset)
        (set-logic QF_BV)
        (declare-const c (_ BitVec 2)) (assert (= c #b11)) (check-sat) (get-value (c))";
    let mut cx = Context::new();
    let mut session = Session::new(&mut cx, &Config::default());
    let mut out = String::new();
    for piece in src.as_bytes().chunks(17) {
        session.feed(core::str::from_utf8(piece).unwrap(), &mut out)?;
    }
    assert_eq!(
        out,
        "unsat\n(ab bc either)\n((not p))\nsat\n((p true) ((< a c) true))\nunsat\nsat\nunsat\nsat\n((temp 12) (c 19))\nsat\n((c #b11))\n"
    );
    Ok(())
}

#[test]
fn unit_cycles_name_only_the_relevant_roots_and_assumptions() -> Result<(), Error> {
    let out = run("(set-logic QF_IDL)
        (declare-const a Int) (declare-const b Int) (declare-const c Int)
        (assert (! (<= (- a b) (- 4)) :named ab))
        (assert (! (<= (- b c) (- 1)) :named bc))
        (assert (! (< a 99) :named extra))
        (check-sat-assuming ((<= (- c a) 4)))
        (get-unsat-core) (get-unsat-assumptions)
        (check-sat-assuming ((= (- c a) 5)))
        (get-value ((- c a)))")?;
    assert_eq!(
        out,
        "unsat\n(ab bc)\n((<= (- c a) 4))\nsat\n(((- c a) 5))\n"
    );
    Ok(())
}

#[test]
fn difference_logic_limits_do_not_publish_a_boolean_candidate() -> Result<(), Error> {
    let mut cfg = Config::default();
    cfg.prove.max_propagations = 2;
    for s in ["(assert (< a b))", "(assert (or p (< a b)))"] {
        let mut cx = Context::new();
        let mut out = String::new();
        let mut session = Session::new(&mut cx, &cfg);
        session.feed(
            "(set-logic QF_IDL)(declare-const a Int)(declare-const b Int)(declare-const p Bool)",
            &mut out,
        )?;
        session.feed(s, &mut out)?;
        session.feed("(check-sat)", &mut out)?;
        assert_eq!(out, "unknown\n");
        session.feed("(get-model)", &mut out)?;
        assert!(out.starts_with("unknown\n(error "), "{out}");
    }
    struct Expired;
    impl Clock for Expired {
        fn now_ticks(&self) -> u64 {
            10
        }
    }
    let mut out = String::new();
    smtlib::run_within(
        &mut Context::new(),
        "(set-logic QF_IDL)(declare-const a Int)(assert (= a 0))(check-sat)",
        &Config::default(),
        &Expired,
        0,
        &mut out,
    )?;
    assert_eq!(out, "unknown\n");
    Ok(())
}

#[test]
fn reject_unsupported_integer_theories_and_proofs() {
    for s in [
        "(set-logic QF_LRA)(declare-const x Real)(assert (< (* x x) 9.0))",
        "(set-logic QF_IDL)(declare-const x Int)(assert (< (* x x) 9))",
        "(set-logic QF_IDL)(declare-const x Int)(declare-const y Int)(assert (<= (+ x y) 9))",
        "(set-logic QF_IDL)(declare-const x Int)(assert (= x true))",
        "(set-logic QF_IDL)(declare-const x Int)(assert (< x 0))(assert (> x 0))(check-sat)(get-proof)",
    ] {
        assert!(run(s).unwrap().contains("(error "), "{s}");
    }
}

#[test]
fn a_bound_of_any_size_is_read() -> Result<(), Error> {
    let out = run("(set-logic QF_IDL)(declare-const x Int)
        (assert (< x 10000000000000000000000000000000000))(check-sat)
        (assert (> x 9999999999999999999999999999999999))(check-sat)")?;
    assert_eq!(out, "sat\nunsat\n");
    Ok(())
}

#[test]
fn failed_commands_preserve_the_integer_model_and_bindings() -> Result<(), Error> {
    let output = run("(set-logic QF_IDL)
        (declare-const x Int)
        (assert (= x (- 13))) (check-sat)
        (get-value ((+ x 1) (* x x)))
        (declare-const x Int)
        (get-value (x (- x) (< x 0)))
        (get-option :produce-proofs)")?;
    assert_eq!(output.matches("(error ").count(), 2, "{output}");
    assert!(
        output.ends_with("((x (- 13)) ((- x) 13) ((< x 0) true))\nfalse\n"),
        "{output}"
    );
    Ok(())
}

#[test]
fn real_open_intervals_are_dense_and_scoped() -> Result<(), Error> {
    let output = run("(set-logic QF_RDL)
        (declare-const x Real) (declare-const y Real)
        (declare-const p Bool)
        (assert (and (< 0.1 x) (< x y) (< y 0.1001)))
        (assert (= p (<= x 0.1)))
        (check-sat)
        (get-value (p (< 0.1 x) (< x y) (< y 0.1001)))
        (push 1)
        (assert (not (< (- y x) (/ 1 10000))))
        (check-sat)
        (pop 1)
        (check-sat-assuming (p))
        (check-sat)
        (reset)
        (set-logic QF_IDL)
        (declare-const x Int)
        (assert (and (< 0 x) (< x 1))) (check-sat)")?;
    assert_eq!(
        output,
        "sat\n((p false) ((< 0.1 x) true) ((< x y) true) ((< y 0.1001) true))\nunsat\nunsat\nsat\nunsat\n"
    );
    Ok(())
}

#[test]
fn real_models_and_later_denominators_are_exact() -> Result<(), Error> {
    let output = run("(set-logic QF_RDL)
        (declare-const x Real)
        (declare-const y Real)
        (define-fun shift ((s Real)) Real (+ s 0.1250))
        (assert (= x (- (/ 1.0 3.0))))
        (assert (= (shift y) x))
        (check-sat) (get-model)
        (get-value (x y (- x y) (+ x (/ 1 7)) (< x (- (/ 1 4))) (> x (- 0.34))))
        (get-value ((= (shift y) x) (distinct x y) (/ 1.5 0.75)))")?;
    assert!(
        output.contains("(define-fun x () Real (- (/ 1.0 3.0)))"),
        "{output}"
    );
    assert!(
        output.contains("(define-fun y () Real (- (/ 11.0 24.0)))"),
        "{output}"
    );
    assert!(
        output.contains("((- x y) (/ 1.0 8.0)) ((+ x (/ 1 7)) (- (/ 4.0 21.0)))"),
        "{output}"
    );
    assert!(
        output.ends_with("(((= (shift y) x) true) ((distinct x y) true) ((/ 1.5 0.75) 2.0))\n"),
        "{output}"
    );
    assert!(!output.contains("false"), "{output}");
    Ok(())
}

#[test]
fn real_and_integer_syntax_stay_separate() -> Result<(), Error> {
    for source in [
        "(set-logic QF_IDL)(declare-const x Real)",
        "(set-logic QF_IDL)(assert (= 1.2 1))",
        "(set-logic QF_RDL)(declare-const x Int)",
        "(set-logic QF_RDL)(declare-const x Real)(assert (< (/ x 2) 1))",
        "(set-logic QF_RDL)(assert (= (/ 1.0 0.0) 0.0))",
        "(set-logic QF_RDL)(assert (= 0.3.2 1))",
        "(set-logic QF_RDL)(declare-const x Real)(assert (< x 0.0))(get-proof)",
    ] {
        let response = run(source)?;
        assert!(response.starts_with("(error "), "{source} -> {response}");
    }
    Ok(())
}

#[test]
fn arithmetic_replay_checks_each_new_predicate_and_each_assumption() -> Result<(), Error> {
    for (logic, sort) in [
        ("QF_IDL", "Int"),
        ("QF_RDL", "Real"),
        ("QF_LIA", "Int"),
        ("QF_LRA", "Real"),
    ] {
        let out = run(&format!(
            "(set-logic {logic})
            (declare-const x {sort})(declare-const p Bool)
            (assert (! (= x 4) :named value))(assert p)
            (check-sat)(check-sat)(get-info :decided-by)
            (assert (or (< x 3) (and p (< x 5))))(check-sat)(get-info :decided-by)
            (push)(declare-const y {sort})
            (assert (= (- x y) 4))(check-sat)(get-info :decided-by)
            (get-value ((= y 0) p (< x 1)))
            (pop)(check-sat-assuming ((> x 3)))(get-info :decided-by)
            (check-sat-assuming ((> x 7)))(get-unsat-assumptions)
            (check-sat-assuming ((> x 7)))(get-unsat-assumptions)
            (check-sat-assuming ((> x 2)))(check-sat-assuming ((not p)))
            (check-sat)(reset-assertions)(assert (= x 9))(check-sat)
            (get-value ((= x 9)))"
        ))?;
        assert_eq!(
            out,
            concat!(
                "sat\nsat\n(:decided-by \"LastModel\")\nsat\n(:decided-by \"LastModel\")\n",
                "sat\n(:decided-by \"LastModel\")\n(((= y 0) true) (p true) ((< x 1) false))\n",
                "sat\n(:decided-by \"LastModel\")\nunsat\n((> x 7))\nunsat\n((> x 7))\n",
                "sat\nunsat\nsat\nsat\n(((= x 9) true))\n"
            ),
            "{logic}"
        );
    }
    Ok(())
}

#[test]
fn replay_discards_popped_bindings_and_recognizes_new_definitions() -> Result<(), Error> {
    let out = run("(set-logic QF_LIA)
        (declare-const x Int)
        (assert (= x 10))(check-sat)
        (push)(declare-const u Int)(assert (= u 33))(check-sat)
        (pop)(declare-const u Int)(assert (= u 0))(check-sat)
        (get-value (u x))
        (push)(assert (= (div x 3) 2))(check-sat)(check-sat)
        (pop)(assert (= (mod x 3) 1))(check-sat)
        (declare-const p Bool)(assert (= (ite p (* u 2) x) 0))(check-sat)
        (get-value (u p (div x 3)))
        (check-sat-assuming ((not p)))
        (check-sat-assuming (p))(get-value (p x))")?;
    assert_eq!(
        out,
        concat!(
            "sat\nsat\nsat\n((u 0) (x 10))\nunsat\nunsat\nsat\nsat\n",
            "((u 0) (p true) ((div x 3) 3))\nunsat\nsat\n((p true) (x 10))\n"
        )
    );
    Ok(())
}

#[test]
fn an_expired_check_hides_a_previously_satisfying_numeric_model() -> Result<(), Error> {
    struct ClockAtZero;
    impl Clock for ClockAtZero {
        fn now_ticks(&self) -> u64 {
            0
        }
    }
    let mut cx = Context::new();
    let mut out = String::new();
    let mut session = Session::new(&mut cx, &Config::default());
    session.feed(
        "(set-logic QF_IDL)(declare-const x Int)(assert (= x 2))(check-sat)",
        &mut out,
    )?;
    session
        .with_time_limit(&ClockAtZero, 0)
        .feed("(check-sat)(get-value (x))", &mut out)?;
    assert!(out.starts_with("sat\nunknown\n(error "), "{out}");
    Ok(())
}

#[test]
fn conflicting_assumptions_do_not_replace_the_last_arithmetic_witness() -> Result<(), Error> {
    for (logic, extra) in [("QF_IDL", ""), ("QF_LIA", "(assert (= (+ x y) 4))")] {
        let out = run(&format!(
            "(set-logic {logic})(declare-const x Int)(declare-const y Int)
            (assert (= x 3))(assert (= y 1)){extra}
            (check-sat)(check-sat-assuming ((> x 3)))(get-unsat-assumptions)
            (check-sat)(get-info :decided-by)
            (push)(assert (< y 1))(check-sat)(check-sat)
            (pop)(check-sat)(get-info :decided-by)(get-value (x y))"
        ))?;
        assert_eq!(
            out,
            concat!(
                "sat\nunsat\n((> x 3))\nsat\n(:decided-by \"LastModel\")\n",
                "unsat\nunsat\nsat\n(:decided-by \"LastModel\")\n((x 3) (y 1))\n"
            ),
            "{logic}"
        );
    }
    Ok(())
}

// Each task must choose a lane. A pair choosing the same lane must
// have disjoint intervals of length two, except as specified by last.
fn lanes(last: &str) -> String {
    format!(
        "(set-logic QF_IDL)
        (declare-const x Int) (declare-const y Int) (declare-const z Int)
        (declare-const a Bool) (declare-const b Bool) (declare-const c Bool)
        (declare-const d Bool) (declare-const e Bool) (declare-const f Bool)
        (declare-const p Bool)
        (assert (and (>= x 0) (>= y 0) (>= z 0) (<= x 4) (<= y 4) (<= z 4)))
        (assert (or a d)) (assert (or e b)) (assert (or c f))
        (assert (or (not a) (not b) (<= (+ x 2) y) (<= (+ y 2) x)))
        (assert (or (<= (+ x 2) y) (not e) (not d) (<= (+ y 2) x)))
        (assert (or (not a) (not c) (<= (+ x 2) z) (<= (+ z 2) x)))
        (assert (or (not d) (not f) (<= (+ x 2) z) (<= (+ z 2) x)))
        (assert (or (not b) (not c) (<= (+ y 2) z) (<= (+ z 2) y)))
        {last}"
    )
}

const LAST_PAIR: &str = "(assert (or (not e) (not f) (<= (+ y 2) z) (<= (+ z 2) y)))";
const TIGHT: &str = "(assert (and (< x 2) (< y 2) (< z 2)))";

#[test]
fn shared_lanes_respect_scopes_and_unrelated_conditions() -> Result<(), Error> {
    let source = format!(
        "{} (check-sat)
        (push) {TIGHT} (check-sat) (pop)
        (assert (and a b c)) (check-sat)
        (push) (assert (and (< x y) (< y z))) (check-sat)
        (get-value (x y z a b c))
        (pop) (check-sat-assuming ((not a))) (check-sat)",
        lanes(LAST_PAIR)
    );
    assert_eq!(
        run(&source)?,
        "sat\nunsat\nsat\nsat\n((x 0) (y 2) (z 4) (a true) (b true) (c true))\nunsat\nsat\n"
    );
    Ok(())
}

#[test]
fn every_lane_requires_the_exact_guarded_pair() -> Result<(), Error> {
    for clause in [
        "",
        "(assert (or (not e) (not f) (<= (+ y 2) z) (<= (+ z 2) y) p))",
        "(assert (or e (not f) (<= (+ y 2) z) (<= (+ z 2) y)))",
        "(assert (or (not e) (not c) (<= (+ y 2) z) (<= (+ z 2) y)))",
        "(assert (or (not e) (not f) (<= (+ y 1) z) (<= (+ z 2) y)))",
        "(assert (or (not e) (not f) (<= (+ y 2) z) (<= (+ z 2) y))) (reset-assertions)",
    ] {
        let source = format!(
            "{} {TIGHT} (assert (and p a e f)) (check-sat)",
            lanes(clause)
        );
        assert_eq!(run(&source)?, "sat\n", "{clause}");
    }
    Ok(())
}

#[test]
fn guarded_chain_keeps_the_weaker_bound_and_the_original_choices() -> Result<(), Error> {
    // A choice of the shorter edge uses all of the slack. Two are impossible.
    let mut s = String::from("(set-logic QF_IDL)(declare-const x0 Int)(assert (= x0 0))");
    for i in 0..96 {
        let j = i + 1;
        s += &format!(
            "(declare-const x{j} Int)(declare-const b{i} Bool)
            (assert (or b{i} (= (- x{j} x{i}) 1)))
            (assert (or (not b{i}) (= (- x{j} x{i}) 3)))"
        );
    }
    s += "(assert (>= x96 286))
        (check-sat-assuming ((not b1)))
        (get-value (x96 b1 b2))
        (push 1)(assert (not b2))
        (check-sat-assuming ((not b1)))
        (check-sat)
        (pop 1)
        (check-sat-assuming ((not b1)))
        (check-sat-assuming ((= x96 287)))";
    assert_eq!(
        run(&s)?,
        "sat\n((x96 286) (b1 false) (b2 true))\nunsat\nsat\nsat\nunsat\n"
    );
    Ok(())
}

#[test]
fn guards_on_strict_negative_real_bounds_are_local_to_the_query() -> Result<(), Error> {
    let mut s = String::from("(set-logic QF_RDL)(declare-const x0 Real)(assert (= x0 0.0))");
    for i in 0..24 {
        let j = i + 1;
        s += &format!(
            "(declare-const x{j} Real)(declare-const b{i} Bool)
            (assert (or b{i} (< (- x{j} x{i}) (- 0.5))))
            (assert (or (not b{i}) (not (> (- x{j} x{i}) (- 0.25)))))"
        );
    }
    s += "(push 1)(assert (>= x24 (- 6.0)))
        (check-sat)(get-value (b3))
        (check-sat-assuming ((not b3)))
        (pop 1)
        (check-sat-assuming ((not b3)))";
    assert_eq!(run(&s)?, "sat\n((b3 true))\nunsat\nsat\n");
    Ok(())
}
