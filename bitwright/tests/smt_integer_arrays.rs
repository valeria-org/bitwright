//! Integer arrays in solver sessions.
#![cfg(feature = "smtlib")]
use bitwright::{Context, Error, smtlib};

#[test]
fn integer_arrays_need_a_numeric_array_session() {
    for s in [
        "(declare-const a (Array Int Int))",
        "(define-sort A () (Array Int Int)) (declare-const a A)",
    ] {
        assert!(matches!(
            smtlib::import(&mut Context::new(), s),
            Err(Error::Unsupported(_))
        ));
    }
}

#[cfg(feature = "prove")]
mod sessions {
    use super::*;
    use bitwright::solve::Config;

    fn run(input: &str) -> Result<String, Error> {
        let mut output = String::new();
        smtlib::run(&mut Context::new(), input, &Config::default(), &mut output)?;
        Ok(output)
    }

    #[test]
    fn same_indices_require_equal_elements() -> Result<(), Error> {
        let out = run("(set-logic QF_ALIA)
        (declare-const a (Array Int Int)) (declare-const x Int) (declare-const y Int)
        (assert (! (= (select a x) 5) :named val))
        (assert (! (< (select a (+ y 1)) 3) :named less))
        (check-sat)
        (push 1) (assert (! (= x (+ y 1)) :named ix))
        (check-sat) (get-unsat-core)
        (pop 1) (check-sat-assuming ((= x (+ y 1)))) (get-unsat-assumptions)
        (check-sat)")?;
        assert_eq!(
            out,
            "sat\nunsat\n(val less ix)\nunsat\n((= x (+ y 1)))\nsat\n"
        );
        Ok(())
    }

    #[test]
    fn read_after_write_tracks_the_last_matching_store() -> Result<(), Error> {
        let out = run("(set-logic QF_ALIA)
        (declare-const a (Array Int Int)) (declare-const x Int)
        (declare-const y Int) (declare-const p Bool)
        (assert (= x (- 3))) (assert (= y 7)) (assert p)
        (assert (= (select a y) 4))
        (define-const b (Array Int Int) (store (store a x 8) x 9))
        (define-const c (Array Int Int) (ite p b a))
        (assert (= (select c y) 4))
        (check-sat)
        (get-value ((select c x) (select c y) (select (store c y 25) (+ x 10))))
        (check-sat-assuming ((distinct (select c x) 9))) (check-sat)")?;
        assert_eq!(
            out,
            "sat\n(((select c x) 9) ((select c y) 4) ((select (store c y 25) (+ x 10)) 25))\nunsat\nsat\n"
        );
        Ok(())
    }

    #[test]
    fn equality_constrains_default_and_all_observed_reads() -> Result<(), Error> {
        let out = run("(set-logic QF_ALIA)
        (declare-const a (Array Int Int))
        (declare-const b (Array Int Int))
        (declare-const i Int)
        (assert (= a (store b i 9)))
        (check-sat)
        (get-value ((select a i)))
        (push 1)
        (assert (distinct (select a (+ i 1)) (select b (+ i 1))))
        (check-sat) (pop 1)
        (assert (= b ((as const (Array Int Int)) 7))) (check-sat)
        (get-value ((select a (+ i 1)) (select a i)))
        (assert (= a ((as const (Array Int Int)) 9)))
        (check-sat)")?;
        assert_eq!(
            out,
            "sat\n(((select a i) 9))\nunsat\nsat\n(((select a (+ i 1)) 7) ((select a i) 9))\nunsat\n"
        );
        Ok(())
    }

    #[test]
    fn a_distinguishing_index_can_be_new_and_is_scoped() -> Result<(), Error> {
        let out = run("(set-logic QF_ALIA)
        (declare-const a (Array Int Int)) (declare-const b (Array Int Int))
        (assert (= (select a 0) (select b 0))) (assert (distinct a b))
        (check-sat) (get-value ((= a b)))
        (push 1) (assert (= a (store b 0 (select b 0)))) (check-sat)
        (pop 1) (check-sat) (reset-assertions)
        (assert (= a b)) (check-sat)")?;
        assert_eq!(out, "sat\n(((= a b) false))\nunsat\nsat\nsat\n");
        Ok(())
    }

    #[test]
    fn congruence_uses_array_contents_on_both_sides() -> Result<(), Error> {
        let out = run("(set-logic QF_AUFLIA)
        (declare-const a (Array Int Int))
        (declare-const b (Array Int Int))
        (declare-fun f ((Array Int Int)) Int)
        (declare-fun g (Int) (Array Int Int))
        (declare-const x Int) (declare-const y Int)
        (assert (= (f a) 1)) (assert (= (f b) 4))
        (check-sat)
        (get-value ((f (store b 0 (select b 0)))))
        (check-sat-assuming ((= a b)))
        (assert (= (g x) a)) (assert (= (g y) b))
        (check-sat) (assert (= x y)) (check-sat)")?;
        assert_eq!(
            out,
            "sat\n(((f (store b 0 (select b 0))) 4))\nunsat\nsat\nunsat\n"
        );
        Ok(())
    }

    #[test]
    fn stores_at_distinct_indices_commute() -> Result<(), Error> {
        let out = run("(set-logic QF_AUFLIA)
        (declare-const a (Array Int Int)) (declare-const x Int) (declare-const y Int)
        (assert (distinct (store (store a x 1) y 2) (store (store a y 2) x 1)))
        (check-sat) (check-sat-assuming ((distinct x y))) (check-sat)")?;
        assert_eq!(out, "sat\nunsat\nsat\n");
        Ok(())
    }

    #[test]
    fn reject_integer_arrays_in_other_sessions() {
        for logic in ["QF_LIA", "QF_BV", "QF_LRA", "QF_UFLIA", "QF_AX"] {
            let s = format!("(set-logic {logic})(declare-const a (Array Int Int)) (check-sat)");
            assert!(run(&s).unwrap().starts_with("(error "), "{logic}");
        }
    }

    #[test]
    fn path_reasons_keep_both_choice_and_index_guards() -> Result<(), Error> {
        let out = run("(set-logic QF_ALIA)
            (declare-const a (Array Int Int)) (declare-const b (Array Int Int))
            (declare-const c (Array Int Int)) (declare-const p Bool)
            (declare-const q Bool) (declare-const i Int) (declare-const j Int)
            (declare-const k Int) (assert (= (select a k) 1))
            (assert (= b (ite p (store a i 2) a)))
            (assert (=> q (= c (store b j 3))))
            (assert (= (select c k) 2))
            (check-sat-assuming (q (not p))) (check-sat-assuming (p q))
            (get-value ((= i k) (= j k) (select b k)))
            (check-sat-assuming (q (= i k) (= j k)))
            (check-sat-assuming (q (distinct i k)))
            (check-sat-assuming ((not q) (= j k) (not p)))
            (check-sat-assuming (p q (= i k) (distinct j k)))")?;
        assert_eq!(
            out,
            "unsat\nsat\n(((= i k) true) ((= j k) false) ((select b k) 2))\nunsat\nunsat\nsat\nsat\n"
        );
        Ok(())
    }

    #[test]
    fn inactive_equalities_must_respect_all_assertions_and_assumptions() -> Result<(), Error> {
        let out = run("(set-logic QF_AUFLIA)
            (declare-const a (Array Int Int)) (declare-const b (Array Int Int))
            (declare-const c (Array Int Int)) (declare-const p Bool)
            (declare-const i Int) (declare-fun f (Bool) Int)
            (assert (= a (store b i (select b i))))
            (assert (or (= a c) p)) (assert (or (= b c) (not p)))
            (assert (= (f true) 1)) (assert (= (f false) 0))
            (check-sat) (get-value ((= a b) (= a c) (f (= a c))))
            (check-sat-assuming ((distinct b c))) (check-sat-assuming ((not p)))
            (push 1) (assert (= (f (= a c)) 0)) (check-sat)
            (pop 1) (check-sat-assuming (p))")?;
        assert_eq!(
            out,
            "sat\n(((= a b) true) ((= a c) true) ((f (= a c)) 1))\nunsat\nsat\nunsat\nsat\n"
        );
        Ok(())
    }

    #[test]
    fn the_only_differing_index_cannot_be_used_when_excluded() -> Result<(), Error> {
        let out = run("(set-logic QF_AUFLIA)
            (declare-const a (Array Int Int)) (declare-const b (Array Int Int))
            (declare-const i Int) (declare-const j Int) (declare-const z Int)
            (declare-const w Int) (declare-const k Int)
            (assert (= b (store a i 4)))
            (assert (= i j))
            (assert (distinct (select a z) (select b z)))
            (assert (distinct (select a w) (select b w)))
            (check-sat) (get-value ((= z j) (= w z)))
            (check-sat-assuming ((distinct z w)))
            (check-sat-assuming ((distinct j z))) (check-sat)
            (assert (= k z)) (assert (distinct i k)) (check-sat)")?;
        assert_eq!(
            out,
            "sat\n(((= z j) true) ((= w z) true))\nunsat\nunsat\nsat\nunsat\n"
        );
        Ok(())
    }

    #[test]
    fn stores_and_equalities_can_link_the_index_to_a_cell_value() -> Result<(), Error> {
        let out = run("(set-logic QF_ALIA)
            (declare-const a (Array Int Int)) (declare-const b (Array Int Int))
            (declare-const i Int) (declare-const j Int) (declare-const s Int)
            (assert (= i (- 2))) (assert (= (select a i) j))
            (assert (= s (select a i))) (assert (= b (store a j i)))
            (check-sat) (get-value ((select b s)))
            (assert (distinct (select b s) i)) (check-sat)")?;
        assert_eq!(out, "sat\n(((select b s) (- 2)))\nunsat\n");
        Ok(())
    }

    #[test]
    fn exhausted_array_search_does_not_expose_a_partial_model() -> Result<(), Error> {
        let input = "(set-logic QF_ALIA)
            (declare-const a (Array Int Int)) (declare-const b (Array Int Int))
            (declare-const i Int) (declare-const j Int)
            (assert (= j (+ i 2))) (assert (= b (store a i 3)))
            (assert (distinct (select a j) (select b j))) (check-sat)";
        assert_eq!(run(input)?, "unsat\n");
        for (propagations, conflicts) in [(2, u64::MAX), (u64::MAX, 0)] {
            let mut cfg = Config::default();
            cfg.prove.max_propagations = propagations;
            cfg.prove.max_conflicts = conflicts;
            let mut cx = Context::new();
            let mut session = smtlib::Session::new(&mut cx, &cfg);
            let mut out = String::new();
            session.feed(input, &mut out)?;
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
            input,
            &Config::default(),
            &Expired,
            0,
            &mut out,
        )?;
        assert_eq!(out, "unknown\n");
        Ok(())
    }

    #[test]
    fn optional_writes_do_not_split_on_unrelated_cells() -> Result<(), Error> {
        use std::fmt::Write;
        let mut script = String::from(
            "(set-logic QF_ALIA)
            (declare-const x Int) (declare-const y Int)
            (declare-const a0 (Array Int Int)) (assert (= (select a0 x) 0))",
        );
        for i in 1..=128 {
            let prev = i - 1;
            let stored = format!("(store a{prev} y {i})");
            let old = format!("a{prev}");
            let (left, right) = if i % 2 == 0 {
                (stored, old)
            } else {
                (old, stored)
            };
            writeln!(
                script,
                "(declare-const p{i} Bool)
                (declare-const a{i} (Array Int Int))
                (assert (= a{i} (ite p{i} {left} {right})))"
            )
            .unwrap();
        }
        script.push_str(
            "(check-sat-assuming ((distinct x y) (distinct (select a128 x) 0)))
            (check-sat-assuming ((= x y) p128 (= (select a128 x) 128)))
            (check-sat-assuming ((= x y) p128 (= (select a128 x) 0)))",
        );
        let mut cfg = Config::default();
        cfg.prove.max_propagations = 1_000_000;
        let mut out = String::new();
        smtlib::run(&mut Context::new(), &script, &cfg, &mut out)?;
        assert_eq!(out, "unsat\nsat\nunsat\n");
        Ok(())
    }

    #[test]
    fn paired_reads_keep_alias_guards_through_store_and_pop() -> Result<(), Error> {
        let out = run("(set-logic QF_ALIA)
            (declare-const a (Array Int Int)) (declare-const b (Array Int Int))
            (declare-const i Int) (declare-const j Int) (declare-const k Int)
            (declare-const p Bool)
            (assert (or (and p (= b (store a k 7))) (and (not p) (= a b))))
            (assert (= (select a i) 4)) (assert (= (select b j) 7))
            (check-sat) (check-sat-assuming ((= i j) (not p)))
            (check-sat-assuming ((= i j) p))
            (push 1) (assert (distinct k j)) (check-sat-assuming ((= i j)))
            (check-sat-assuming ((distinct i j))) (pop 1)
            (check-sat-assuming ((= k j) p))")?;
        assert_eq!(out, "sat\nunsat\nsat\nunsat\nsat\nsat\n");
        Ok(())
    }

    /// With no array variable and no equation left there is still a read to interpret.
    #[test]
    fn reads_of_constant_and_stored_arrays_are_interpreted() -> Result<(), Error> {
        let out = run("(set-logic QF_ALIA)
            (declare-const z Int) (declare-const a Int) (declare-const p Bool)
            (define-fun f ((y Int)) (Array Int Int) (store ((as const (Array Int Int)) 0) y 2))
            (push 1) (assert (= a z))
            (assert (distinct (select (store ((as const (Array Int Int)) 0) z 2) a) 2))
            (check-sat) (pop 1)
            (push 1) (assert (= (f z) (f z))) (assert (= a z))
            (assert (distinct (select (f z) a) 2)) (check-sat) (pop 1)
            (push 1) (assert (= (select (f z) a) 1)) (check-sat) (pop 1)
            (push 1) (assert (distinct (select (f z) a) 0)) (assert (< a z)) (check-sat) (pop 1)
            (push 1)
            (assert (= (select (ite p (f z) (f (+ z 1))) a) 2)) (assert (not p)) (assert (= z 4))
            (check-sat) (get-value (a (select (f z) a) (f 5))) (pop 1)
            (check-sat-assuming ((= (select (f z) a) 2))) (get-value ((- a z)))
            (check-sat-assuming ((= (select (f z) a) 2) (distinct a z)))")?;
        assert_eq!(
            out,
            "unsat\nunsat\nunsat\nunsat\nsat\n\
             ((a 5) ((select (f z) a) 0) ((f 5) (store ((as const (Array Int Int)) 0) 5 2)))\n\
             sat\n(((- a z) 0))\nunsat\n"
        );
        Ok(())
    }
}
