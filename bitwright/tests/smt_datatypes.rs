//! Ground free datatypes in solver sessions.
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

const LIST: &str = "(set-logic QF_DT)
    (declare-datatype L ((nil) (cons (hd Bool) (tl L))))
    (declare-const x L)(declare-const y L)";

#[test]
fn enumeration_and_nested_finite_domains_use_true_cardinalities() -> Result<(), Error> {
    let out = run("(set-logic QF_DT)
        (declare-datatype Color ((red) (green) (blue)))
        (declare-datatypes ((Box 0) (Pair 0))
            (((box (unbox Pair))) ((pair (left Color) (right Bool)))))
        (declare-const p Box)(declare-const q Box)(declare-const r Box)
        (declare-const s Box)(declare-const u Box)(declare-const v Box)(declare-const w Box)
        (check-sat-assuming ((distinct p q r s u v w)))
        (assert (distinct p q r s u v))(check-sat)
        (get-value ((distinct p q r s u v)))
        (check-sat-assuming ((distinct (left (unbox p)) red green blue)))
        (check-sat-assuming ((= (left (unbox p)) (left (unbox q)))
          (= (right (unbox p)) (right (unbox q)))))")?;
    assert_eq!(
        out,
        "unsat\nsat\n(((distinct p q r s u v) true))\nunsat\nunsat\n"
    );
    Ok(())
}

#[test]
fn constructors_are_disjoint_injective_and_exhaustive() -> Result<(), Error> {
    let out = run(&format!(
        "{LIST}
        (check-sat-assuming ((= (cons true x) nil)))
        (check-sat-assuming ((= (cons true x) (cons false y))))
        (check-sat-assuming ((= (cons true x) (cons true y)) (distinct x y)))
        (check-sat-assuming ((not ((_ is nil) x)) (not ((_ is cons) x))))
        (check-sat-assuming (((_ is cons) x) (distinct x (cons (hd x) (tl x)))))
        (check-sat-assuming ((distinct x y nil (cons false nil))))
        (get-value ((distinct x y nil (cons false nil))))"
    ))?;
    assert_eq!(
        out,
        "unsat\nunsat\nunsat\nunsat\nunsat\nsat\n(((distinct x y nil (cons false nil)) true))\n"
    );
    Ok(())
}

#[test]
fn selectors_off_their_constructor_are_total_and_congruent() -> Result<(), Error> {
    let out = run(&format!(
        "{LIST}
        (assert (= x nil))(assert (= y (cons true x)))
        (assert (hd x))(assert (= (tl nil) y))
        (check-sat)(get-model)
        (get-value ((hd nil) (tl x) (tl (tl nil)) (hd (tl nil))))
        (get-model)
        (check-sat-assuming ((distinct (tl x) (tl nil))))
        (check-sat-assuming ((not (hd nil))))"
    ))?;
    let model = "(\n  (define-fun x () L nil)\n  (define-fun y () L (cons true nil))\n)\n";
    assert_eq!(
        out,
        format!(
            "sat\n{model}(((hd nil) true) ((tl x) (cons true nil)) ((tl (tl nil)) nil) ((hd (tl nil)) true))\n{model}unsat\nunsat\n"
        )
    );
    Ok(())
}

#[test]
fn active_children_are_well_founded_but_other_selectors_need_not_be() -> Result<(), Error> {
    let out = run(&format!(
        "{LIST}
        (check-sat-assuming ((= x (cons false x))))
        (check-sat-assuming ((= x (cons false (cons false x)))))
        (assert (= x (tl y)))(assert (= y (tl x)))
        (check-sat-assuming ((distinct x y) (distinct x nil) (distinct y nil)))
        (check-sat-assuming ((distinct x y)))
        (check-sat-assuming ((= x y) (distinct x nil)))
        (check-sat-assuming ((= x y)))(get-value (x y))"
    ))?;
    assert_eq!(
        out,
        "unsat\nunsat\nunsat\nsat\nunsat\nsat\n((x nil) (y nil))\n"
    );
    Ok(())
}

#[test]
fn recursive_sort_groups_use_a_common_decreasing_order() -> Result<(), Error> {
    let out = run("(set-logic QF_DT)
        (declare-datatypes ((Tree 0) (Forest 0))
            (((node (flag Bool) (kids Forest)))
             ((empty) (add (first Tree) (more Forest)))))
        (declare-const t Tree)(declare-fun f () Forest)
        (assert (= t (node true f)))
        (check-sat-assuming ((= f (add t empty))))
        (check-sat-assuming ((= (first f) t) ((_ is add) f)))
        (check-sat-assuming ((= (first f) t) ((_ is empty) f)))
        (get-value (t f (first empty)))")?;
    assert_eq!(
        out,
        "unsat\nunsat\nsat\n((t (node true empty)) (f empty) ((first empty) (node true empty)))\n"
    );
    Ok(())
}

#[test]
fn ordered_patterns_let_and_qualified_constructors() -> Result<(), Error> {
    let out = run(&format!(
        "{LIST}
        (define-sort Alias () L)
        (define-fun one () Alias ((as cons Alias) true (as nil L)))
        (assert (= x one))
        (assert (let ((x nil) (keep x)) (and (= x nil) (= keep one))))
        (check-sat)
        (get-value ((match x ((nil false) ((cons b t) b) (_ false)))
          (match x ((_ nil) ((cons b t) x))) (match x ((nil nil) (v v)))))
        (check-sat-assuming ((distinct (match y ((nil nil) ((cons b t) (cons b t)))) y)))"
    ))?;
    assert!(out.starts_with("sat\n"), "{out}");
    assert!(out.contains("(_ false))) true)"), "{out}");
    assert!(out.contains("((cons b t) x))) nil)"), "{out}");
    assert!(out.ends_with("(v v))) (cons true nil)))\nunsat\n"), "{out}");
    Ok(())
}

#[test]
fn scoped_declarations_cores_and_assumption_models() -> Result<(), Error> {
    let out = run(&format!(
        "{LIST}
        (assert (! (= x nil) :named base))(push 1)
        (declare-datatype Flag ((on) (off)))(declare-const z Flag)
        (assert (! ((_ is cons) x) :named other))(check-sat)(get-unsat-core)
        (pop 1)(check-sat-assuming ((hd nil)))(get-value ((hd x)))
        (check-sat-assuming ((distinct x nil)))(get-unsat-assumptions)
        (get-assertions)
        (push 1)(declare-datatype Flag ((on) (off)))(declare-const z Flag)
        (reset-assertions)
        (declare-datatype Flag ((on) (off)))(declare-const z Flag)
        (assert (= z on))(assert ((_ is cons) x))(check-sat)(get-value (z))"
    ))?;
    assert_eq!(
        out,
        "unsat\n(base other)\nsat\n(((hd x) true))\nunsat\n((distinct x nil))\n((! (= x nil) :named base))\nsat\n((z on))\n"
    );
    Ok(())
}

#[test]
fn invalid_declarations_and_expressions_roll_back_atomically() -> Result<(), Error> {
    let out = run(&format!(
        "{LIST}
        (declare-datatypes ((A 0) (B 0)) (((a (ab B))) ((b (ba A)))))
        (declare-datatype A ((a (ab Bool) (ab L))))
        (declare-datatype A ((a (ab Missing))))
        (declare-datatypes ((A 1)) (((a))))
        (declare-datatype A ((a (ab Bool))))
        (declare-datatype B ((b (ba A))))
        (declare-fun v (Bool) B)
        (declare-const v B)
        (assert ((_ is a) v))
        (assert (= (cons true x) (ba v)))
        (assert (match x ((nil true))))
        (assert (match x ((nil true) ((cons k k) false))))
        (assert (cons true x))
        (assert (let ((n x) (n nil)) true))
        (assert (= x nil))(check-sat)
        (get-value ((tl nil) missing))(get-value (x))"
    ))?;
    assert_eq!(out.matches("(error ").count(), 12, "{out}");
    assert!(out.ends_with("((x nil))\n"), "{out}");
    Ok(())
}

#[test]
fn mode_changes_need_clean_scopes_and_explicit_reset() -> Result<(), Error> {
    for prefix in [
        "(declare-const p Bool)",
        "(push 1)",
        "(assert true)",
        "(define-fun f ((b Bool)) Bool b)",
        "(define-sort Flag () Bool)",
    ] {
        let out = run(&format!("{prefix}(set-logic QF_DT)"))?;
        assert!(out.contains("select QF_DT before"), "{prefix} {out}");
    }
    let out = run(&format!(
        "{LIST}
        (set-logic QF_LIA)(assert (= x nil))(check-sat)
        (reset)(set-logic QF_LIA)(declare-const x Int)
        (assert (= x 5))(check-sat)(get-value (x))"
    ))?;
    assert!(out.starts_with("(error "), "{out}");
    assert!(out.ends_with("sat\nsat\n((x 5))\n"), "{out}");
    Ok(())
}

#[test]
fn expiration_hides_the_last_checked_model() -> Result<(), Error> {
    struct Zero;
    impl Clock for Zero {
        fn now_ticks(&self) -> u64 {
            0
        }
    }
    let mut cx = Context::new();
    let mut session = Session::new(&mut cx, &Config::default());
    let mut out = String::new();
    session.feed(&format!("{LIST}(check-sat)"), &mut out)?;
    session
        .with_time_limit(&Zero, 0)
        .feed("(check-sat)(get-value (x))", &mut out)?;
    assert!(out.starts_with("sat\nunknown\n(error "), "{out}");
    Ok(())
}

#[test]
fn defined_functions_keep_their_lexical_scope_and_share_terms() -> Result<(), Error> {
    let out = run(&format!(
        "{LIST}
        (define-fun prepend ((flag Bool) (tail L)) L (cons flag tail))
        (define-fun twice ((x L)) L (prepend false (prepend true x)))
        (define-fun outer ((tail L)) L (ite (hd x) (twice tail) nil))
        (assert (! (= x (cons true nil)) :named fixed))
        (assert (= y (let ((x nil)) (outer x))))
        (check-sat)(get-value (fixed x y (tl (twice x))))
        (check-sat-assuming ((not fixed)))
        (check-sat-assuming ((distinct y (twice nil))))"
    ))?;
    assert_eq!(
        out,
        "sat\n((fixed true) (x (cons true nil)) (y (cons false (cons true nil))) ((tl (twice x)) (cons true (cons true nil))))\nunsat\nunsat\n"
    );
    Ok(())
}

#[test]
fn recursive_tags_keep_non_power_of_two_and_nullary_constructors_distinct() -> Result<(), Error> {
    let out = run("(set-logic QF_DT)
        (declare-datatype Tree ((a) (b) (join (first Tree) (second Tree))))
        (declare-const x Tree)(declare-const y Tree)
        (check-sat-assuming (((_ is a) x) ((_ is a) y) (distinct x y)))
        (check-sat-assuming ((not ((_ is a) x)) (not ((_ is b) x)) (not ((_ is join) x))))
        (check-sat-assuming ((= x a) (= y b) (= (first x) y) (= (first y) x)))
        (get-value (x y (first x) (first y)))
        (check-sat-assuming ((= x (join a b)) (= y (join b a)) (distinct x y)))")?;
    assert_eq!(
        out,
        "unsat\nunsat\nsat\n((x a) (y b) ((first x) b) ((first y) a))\nsat\n"
    );
    Ok(())
}

#[test]
fn repeated_queries_reuse_private_words_without_keeping_assumptions() -> Result<(), Error> {
    fn run_checks(rounds: usize) -> Result<usize, Error> {
        let mut cx = Context::new();
        let mut session = Session::new(&mut cx, &Config::default());
        let mut out = String::new();
        session.feed(LIST, &mut out)?;
        for _ in 0..rounds {
            session.feed(
                "(check-sat-assuming ((hd nil) (= x (cons true nil))))(get-value ((hd nil) x))
                (check-sat-assuming ((not (hd nil)) (= x nil)))(get-value ((hd x) x))
                (check-sat-assuming ((= x (cons false x))))",
                &mut out,
            )?;
        }
        let one =
            "sat\n(((hd nil) true) (x (cons true nil)))\nsat\n(((hd x) false) (x nil))\nunsat\n";
        assert_eq!(out, one.repeat(rounds));
        Ok(cx.symbol_count())
    }
    assert_eq!(run_checks(1)?, run_checks(16)?);
    Ok(())
}

#[test]
fn pattern_variables_shadow_declarations_but_never_core_symbols() -> Result<(), Error> {
    let out = run(&format!(
        "{LIST}
        (assert (let ((true false)) true))
        (assert (let ((cons nil)) (= (cons true nil) nil)))
        (assert (= x (cons true (cons false nil))))
        (check-sat)
        (get-value ((match x (((cons _ nil) nil) (_ x)))
           (match x (((cons _ _) true) (_ false)))))"
    ))?;
    assert_eq!(out.matches("(error ").count(), 2, "{out}");
    assert!(out.contains("sat\n"), "{out}");
    assert!(out.contains("(_ x))) (cons false nil)"), "{out}");
    assert!(out.ends_with("(_ false))) true))\n"), "{out}");
    Ok(())
}

#[test]
fn distinct_terms_share_heights_and_cycles_cannot_wrap() -> Result<(), Error> {
    let out = run(&format!(
        "{LIST}
        (declare-const z L)
        (check-sat-assuming ((= x (cons true z)) (= y (cons false z)) (distinct x y)))
        (check-sat-assuming ((= x (cons true y)) (= y (cons true z)) (= z (cons true x))))
        (check-sat-assuming ((= (tl nil) (cons true (cons false nil)))))
        (get-value ((tl nil)))"
    ))?;
    assert_eq!(
        out,
        "sat\nunsat\nsat\n(((tl nil) (cons true (cons false nil))))\n"
    );
    Ok(())
}

#[test]
fn guarded_subterm_distances_cross_equal_projections() -> Result<(), Error> {
    let out = run(&format!(
        "{LIST}
        (declare-datatype Wrapped ((wrap (item L))))
        (declare-const u Wrapped)(declare-const v Wrapped)
        (declare-const b Bool)
        (assert (= u v))(assert (= (item u) (cons true nil)))
        (assert (= x (cons false nil)))
        (push 1)
        (assert (! (ite b (= x (item v)) (= x (cons false (item v)))) :named path))
        (check-sat)(get-info :decided-by)(get-unsat-core)
        (pop 1)(check-sat)"
    ))?;
    assert_eq!(out, "unsat\n(:decided-by \"Congruence\")\n(path)\nsat\n");
    Ok(())
}

#[test]
fn every_branch_must_ensure_the_selected_field_is_an_actual_child() -> Result<(), Error> {
    let out = run(&format!(
        "{LIST}
        (declare-const b Bool)(assert (= x nil))
        (assert (= y (cons true (cons false nil))))
        (check-sat-assuming ((ite b (= y x) (= y (tl x)))))
        (get-value ((tl nil)))
        (check-sat-assuming ((ite b (= y x) (or (= y (cons true x)) (= y (tl x))))))
        (check-sat-assuming ((ite (and b ((_ is cons) x)) (= y (tl x)) (= y x))))
        (get-info :decided-by)
        (check-sat-assuming ((ite (not ((_ is cons) x)) (= y x) (= y (tl x)))))
        (get-info :decided-by)
        (check-sat-assuming ((ite (or b ((_ is cons) x)) (= y (tl x)) (= y x))))"
    ))?;
    assert_eq!(
        out,
        "sat\n(((tl nil) (cons true (cons false nil))))\nsat\nunsat\n(:decided-by \"Congruence\")\nunsat\n(:decided-by \"Congruence\")\nsat\n"
    );
    Ok(())
}

#[test]
fn a_different_recursive_field_is_outside_the_chosen_path() -> Result<(), Error> {
    let out = run("(set-logic QF_DT)
        (declare-datatype T ((leaf (bit Bool)) (pair (left T) (right T))))
        (declare-const x T)(declare-const y T)
        (assert (= x (pair (leaf false) (leaf true))))
        (assert (= y (leaf true)))
        (check-sat-assuming ((or (= x y) (and ((_ is pair) x) (= y (right x))))))
        (check-sat-assuming ((or (= x y) (and ((_ is pair) x) (= y (left x))))))
        (get-info :decided-by)")?;
    assert_eq!(out, "sat\nunsat\n(:decided-by \"Congruence\")\n");
    Ok(())
}

#[test]
fn tight_paths_determine_internal_values_only_in_the_current_scope() -> Result<(), Error> {
    let out = run(&format!(
        "{LIST}
        (declare-const z L)(declare-const extra L)
        (define-fun step ((a L) (b L)) Bool
          (or (= a b)
              (and ((_ is cons) a) (= b (tl a)))
              (and ((_ is cons) b) (= a (tl b)))))
        (assert (= x (cons true (cons false nil))))
        (assert (= y (cons false (cons false nil))))
        (assert (step x z))
        (check-sat-assuming ((step z y)))
        (get-value (z))
        (check-sat-assuming ((step z y) (distinct z (cons false nil))))
        (check-sat-assuming ((step z extra) (step extra y) (= z x)))
        (get-value (z extra))
        (check-sat-assuming ((step z extra) (step extra y) (= extra y)))
        (get-value (z extra))"
    ))?;
    assert_eq!(
        out,
        "sat\n((z (cons false nil)))\nunsat\nsat\n((z (cons true (cons false nil))) (extra (cons false nil)))\nsat\n((z (cons false nil)) (extra (cons false (cons false nil))))\n"
    );
    Ok(())
}

const RECORD: &str = "(set-logic QF_DT)
    (declare-datatype L ((nil) (add (hd Bool) (tl L))))
    (declare-datatype State ((make (left L) (right L))))
    (declare-datatype Choice ((first) (second) (third)))
    (declare-const x State)(declare-const y State)(declare-const c Choice)
    (assert (= (left x) nil))(assert (= (right x) nil))
    (assert (= (left y) (add true nil)))(assert (= (right y) nil))
    (assert (ite (= c first) (= (right y) (left x)) (= (right y) (right x))))";

#[test]
fn guarded_fields_share_a_finite_choice_and_verify_all_constraints() -> Result<(), Error> {
    let out = run(&format!(
        "{RECORD}
        (check-sat-assuming ((ite (= c first) (= (left y) (left x)) (= (left y) (add false nil)))))
        (get-info :decided-by)
        (assert (ite (not (= c third)) (= (left y) (left x)) (= (left y) (add true nil))))
        (check-sat)(get-info :decided-by)
        (get-value (c (left y)))
        (check-sat-assuming ((not (= c third))))
        (check-sat)"
    ))?;
    assert_eq!(
        out,
        "unsat\n(:decided-by \"Congruence\")\nsat\n(:decided-by \"Congruence\")\n((c third) ((left y) (add true nil)))\nunsat\nsat\n"
    );
    Ok(())
}

#[test]
fn field_images_preserve_partial_and_off_constructor_alternatives() -> Result<(), Error> {
    let out=run(&format!(
        "{RECORD}
        (check-sat-assuming ((ite (= c first) (= (left y) (left x)) (= (left y) (tl (left x))))))
        (get-value ((tl nil)))
        (check-sat-assuming ((ite (= c first) (= (left y) (left x)) (= (right y) (right x)))))
        (check-sat-assuming ((ite (= c first) (= (left y) (left x)) true)))
        (check-sat-assuming ((ite (= c first) (= (left y) (left x)) (= (left y) (tl (left x)))) (= (tl nil) nil)))"
    ))?;
    assert_eq!(out, "sat\n(((tl nil) (add true nil)))\nsat\nsat\nunsat\n");
    Ok(())
}

#[test]
fn guarded_chains_replay_shared_choices_and_partial_aliases() -> Result<(), Error> {
    let out = run("(set-logic QF_DT)
        (declare-datatype L ((nil) (add (hd Bool) (tl L))))
        (declare-datatype State ((make (left L) (right L))))
        (declare-datatype Choice ((first) (second) (third)))
        (declare-const x State)(declare-const y State)(declare-const z State)
        (declare-const partial State)(declare-const c Choice)(declare-const d Choice)
        (assert (= (left partial) (add true nil)))
        (assert (= (left x) (left partial)))(assert (= (right x) nil))
        (assert (= (left z) nil))(assert (= (right z) nil))
        (assert (ite (= c first) (= (left y) (tl (left x))) (= (left y) (left x))))
        (assert (ite (= c first) (= (right y) (right x)) (= (right y) nil)))
        (assert (ite (= d first) (= (left z) (add false (left y))) (= (left z) (left y))))
        (assert (ite (= d first) (= (right z) (right y)) (= (right z) nil)))
        (check-sat)(get-info :decided-by)
        (get-value ((left partial) (= c first) (= d first)))
        (check-sat-assuming ((= c d)))
        (check-sat-assuming ((distinct c d)))
        (get-value ((left partial) (left y)))")?;
    assert_eq!(
        out,
        "sat\n(:decided-by \"Congruence\")\n(((left partial) (add true nil)) ((= c first) true) ((= d first) false))\nunsat\nsat\n(((left partial) (add true nil)) ((left y) nil))\n"
    );
    Ok(())
}

#[test]
fn deadlines_interrupt_the_expansion_of_one_large_relation() -> Result<(), Error> {
    struct Steps(std::cell::Cell<u64>);
    impl Clock for Steps {
        fn now_ticks(&self) -> u64 {
            let n = self.0.get();
            self.0.set(n + 1);
            n
        }
    }
    let members = (0..400).map(|k| format!("(e{k})")).collect::<String>();
    let names = (0..400).map(|k| format!("x{k}")).collect::<Vec<_>>();
    let declarations = names
        .iter()
        .map(|n| format!("(declare-const {n} E)"))
        .collect::<String>();
    let text = format!(
        "(set-logic QF_DT)(declare-datatype E ({members})){declarations}
        (assert (or false (distinct {})))(check-sat)(get-info :reason-unknown)(get-model)",
        names.join(" ")
    );
    let mut cx = Context::new();
    let mut out = String::new();
    let clock = Steps(std::cell::Cell::new(0));
    Session::new(&mut cx, &Config::default())
        .with_time_limit(&clock, 30)
        .feed(&text, &mut out)?;
    assert!(
        out.starts_with("unknown\n(:reason-unknown") && out.contains("(error "),
        "{out}"
    );
    // Most of the 79,800 comparisons should never be allocated.
    assert!(cx.len() < 20_000, "{}", cx.len());
    Ok(())
}

#[test]
fn resetting_assertions_also_forgets_the_datatype_decision() -> Result<(), Error> {
    let out = run(&format!(
        "{LIST}(assert (= x nil))(check-sat)
         (reset-assertions)(get-info :decided-by)(get-info :tier)
         (assert (distinct x nil))(check-sat)(get-value (((_ is cons) x)))
         (reset)(set-logic QF_LIA)(declare-const x Int)
         (assert (= x 5))(check-sat)(set-logic QF_DT)(get-value (x))"
    ))?;
    assert!(
        out.starts_with(
            "sat\n(:decided-by \"\")\n(:tier \"\")\nsat\n((((_ is cons) x) true))\nsat\n(error "
        ),
        "{out}"
    );
    assert!(out.ends_with("((x 5))\n"), "{out}");
    Ok(())
}

#[test]
fn large_all_different_sets_and_aliases_need_no_quadratic_expansion() -> Result<(), Error> {
    let members = (0..1024).map(|k| format!("(e{k})")).collect::<String>();
    let names = (0..1024).map(|k| format!("x{k}")).collect::<Vec<_>>();
    let declarations = names
        .iter()
        .map(|n| format!("(declare-const {n} E)"))
        .collect::<String>();
    let text = format!(
        "(set-logic QF_DT)(declare-datatype E ({members})){declarations}
        (assert (distinct {}))(check-sat)(get-info :decided-by)
        (get-value ((= x0 x1) (= x0 x1023)))
        (check-sat-assuming ((= x0 x1023)))(get-info :decided-by)
        (check-sat)",
        names.join(" ")
    );
    let mut cx = Context::new();
    let mut out = String::new();
    Session::new(&mut cx, &Config::default()).feed(&text, &mut out)?;
    assert_eq!(
        out,
        "sat\n(:decided-by \"Congruence\")\n(((= x0 x1) false) ((= x0 x1023) false))\nunsat\n(:decided-by \"Congruence\")\nsat\n"
    );
    assert!(cx.len() < 100);
    Ok(())
}

#[test]
fn finite_products_and_recursive_values_respect_pinned_constructors() -> Result<(), Error> {
    let out = run("(set-logic QF_DT)
        (declare-datatype Label ((red) (green) (blue)))
        (declare-datatype D ((dark) (light) (mix (color Label) (value Bool))))
        (declare-const a D)(declare-const b D)(declare-const c D)
        (declare-const d D)(declare-const e D)(declare-const f D)
        (declare-datatype L ((nil) (add (hd D) (tl L))))
        (declare-const p L)(declare-const q L)(declare-const r L)
        (declare-const s L)(declare-const t L)(declare-const u L)
        (assert (and (= a (mix red false)) (= b dark)
            (distinct a b c d e f light (mix blue true))
            (distinct p q r s t u nil (add light nil))))
        (check-sat)(get-info :decided-by)
        (get-value (a b (distinct p nil) (distinct q r)))
        (check-sat-assuming ((= a (mix blue true))))
        (check-sat-assuming ((= r nil)))
        (check-sat-assuming ((= p q)))")?;
    assert_eq!(
        out,
        "sat\n(:decided-by \"Congruence\")\n((a (mix red false)) (b dark) ((distinct p nil) true) ((distinct q r) true))\nunsat\nunsat\nunsat\n"
    );
    Ok(())
}

#[test]
fn distinct_intersections_and_guarded_choices_are_replayed_before_deciding() -> Result<(), Error> {
    let out = run("(set-logic QF_DT)
        (declare-datatype E ((e0) (e1) (e2) (e3) (e4) (e5) (e6) (e7)))
        (declare-const a E)(declare-const b E)(declare-const c E)(declare-const d E)
        (declare-const e E)(declare-const f E)(declare-const g E)(declare-const h E)
        (assert (distinct a b c d e f g e0))
        (assert (distinct a b c d e f h e1))
        (assert (or (= a b) true))
        (assert (or (distinct a a b c d e f g) true))
        (check-sat)(get-value ((= g e1) (= h e0)))
        (check-sat-assuming ((or (= a e0) (= a e1))))
        (check-sat-assuming ((= a e2)))")?;
    assert_eq!(out, "sat\n(((= g e1) true) ((= h e0) true))\nunsat\nsat\n");
    Ok(())
}

#[test]
fn large_recursive_distinct_models_remain_printable() -> Result<(), Error> {
    for (sort, fields) in [("L", "(bit Bool) (tail L)"), ("T", "(left T) (right T)")] {
        let names = (0..1024).map(|k| format!("x{k}")).collect::<Vec<_>>();
        let declarations = names
            .iter()
            .map(|n| format!("(declare-const {n} {sort})"))
            .collect::<String>();
        let text = format!(
            "(set-logic QF_DT)(declare-datatype {sort} ((nil) (add {fields}))){declarations}
            (assert (distinct {}))(check-sat)(get-model)(get-value ((= x0 x1023)))",
            names.join(" ")
        );
        let out = run(&text)?;
        assert!(out.starts_with("sat\n("));
        assert_eq!(out.matches("(define-fun ").count(), 1024);
        assert!(out.ends_with("(((= x0 x1023) false))\n"));
        assert!(!out.contains("(error "));
    }
    Ok(())
}

#[test]
fn cancelling_assumption_expansion_discards_temporary_terms_and_the_previous_model()
-> Result<(), Error> {
    struct Steps(std::cell::Cell<u64>);
    impl Clock for Steps {
        fn now_ticks(&self) -> u64 {
            let n = self.0.get();
            self.0.set(n + 1);
            n
        }
    }
    let text = format!(
        "(set-logic QF_DT)(declare-const x Bool){}
         (define-fun many ((a Bool)) Bool (and {}))
         (assert x)(check-sat)(get-value (x))
         (check-sat-assuming ((! x :named temporary) {}))
         (get-info :reason-unknown)(get-model)
         (declare-const temporary Bool)(assert (not temporary))
         (check-sat)(get-value (x temporary))",
        (0..256)
            .map(|k| format!("(declare-const x{k} Bool)"))
            .collect::<String>(),
        "a ".repeat(2048),
        (0..256).map(|k| format!("(many x{k})")).collect::<String>()
    );
    let clock = Steps(std::cell::Cell::new(0));
    let mut cx = Context::new();
    let mut out = String::new();
    Session::new(&mut cx, &Config::default())
        .with_time_limit(&clock, 1000)
        .feed(&text, &mut out)?;
    assert!(
        out.starts_with(
            "sat\n((x true))\nunknown\n(:reason-unknown \"the deadline passed\")\n(error "
        ),
        "{out}"
    );
    assert_eq!(out.matches("(error ").count(), 1);
    assert!(
        out.ends_with("sat\n((x true) (temporary false))\n"),
        "{out}"
    );
    Ok(())
}

#[test]
fn shared_definition_calls_respect_arguments_binders_and_rollback() -> Result<(), Error> {
    let text = format!(
        "{LIST}
         (define-fun add ((v Bool) (a L)) L (cons v a))
         (define-fun flip ((v Bool) (a L)) L (cons (not v) a))
         (define-fun keep ((v Bool) (a L)) L a)
         (assert (= x nil))
         (assert (= y (add false x)))
         (check-sat-assuming ((= (add true x) (flip false x))
          (= (add true x) (add true (keep false x)))
          (let ((x y)) (distinct (add true x) (add true nil)))))
         (get-value ((add false x) (flip false x) (add false x) (add true y)))
         (check-sat-assuming ((= (add false x) y) (distinct (add false x) y)))
         (push 1)(define-fun f ((a Bool)) Bool (not a))
         (check-sat-assuming ((f false) (f false)))(pop 1)
         (push 1)(define-fun f ((a Bool)) Bool (not (not a)))
         (check-sat-assuming ((f false) (f false)))(pop 1)
         (check-sat)(get-value ((keep false y)))"
    );
    let out = run(&text)?;
    assert_eq!(
        out,
        "sat\n(((add false x) (cons false nil)) ((flip false x) (cons true nil)) ((add false x) (cons false nil)) ((add true y) (cons true (cons false nil))))\nunsat\nsat\nunsat\nsat\n(((keep false y) (cons false nil)))\n"
    );
    Ok(())
}

#[test]
fn reset_reclaims_old_nodes_without_renaming_surviving_bindings() -> Result<(), Error> {
    let mut text = String::from("(set-logic QF_DT)(define-fun d0 ((a Bool)) Bool (not a))");
    for i in 0..11 {
        text.push_str(&format!(
            "(define-fun d{} ((a Bool)) Bool (d{i} (d{i} a)))",
            i + 1
        ));
    }
    text.push_str(
        "(assert (d11 true))
         (declare-const x Bool)(assert (! x :named namedX))
         (define-fun pick ((a Bool) (b Bool)) Bool
           (let ((unused (d11 b))) (ite a namedX b)))
         (define-fun id ((a Bool)) Bool a)
         (define-fun captured ((a Bool)) Bool x)
         (push 1)(declare-const temp Bool)(assert temp)(reset-assertions)",
    );
    // More than 100,000 distinct applications in total, but fewer than
    // 10,000 live nodes at any one time. Declarations survive each reset.
    for i in 0..52 {
        text.push_str(&format!(
            "(declare-const a{i} Bool)(assert (d11 a{i}))(reset-assertions)"
        ));
    }
    text.push_str(
        "(declare-const temp Bool)(assert (not x))(assert temp)(check-sat)
         (get-value (namedX (pick true true) (pick false true) (id false) (captured true)))
         (check-sat-assuming ((d11 x)))(check-sat-assuming ((d11 temp)))",
    );
    assert_eq!(
        run(&text)?,
        "sat\n((namedX false) ((pick true true) false) ((pick false true) true) ((id false) false) ((captured true) false))\nunsat\nsat\n"
    );
    Ok(())
}

#[test]
fn private_reductions_reuse_small_caller_arenas_and_leave_earlier_handles_valid()
-> Result<(), Error> {
    use bitwright::{ContextConfig, Width};
    let names = (0..128).map(|k| format!("(v{k})")).collect::<String>();
    for ending in ["(reset)", "(exit)", "(reset-assertions)", "(pop 1)"] {
        let mut cx = Context::with_config(ContextConfig::default().with_max_nodes(128));
        let external = cx.symbol("external", Width::W8)?;
        let base = cx.len();
        let mut out = String::new();
        {
            let mut session = Session::new(&mut cx, &Config::default());
            session.feed(
                &format!(
                    "(set-logic QF_DT)(declare-datatype E ({names}))(declare-const x E)(push 1)"
                ),
                &mut out,
            )?;
            for k in 0..128 {
                out.clear();
                let q = format!("(= x v{k})");
                session.feed(
                    &format!("(check-sat-assuming ({q}))(get-value (x {q}))"),
                    &mut out,
                )?;
                assert_eq!(out, format!("sat\n((x v{k}) ({q} true))\n"));
            }
            out.clear();
            session.feed("(check-sat-assuming ((= x true)))(get-info :tier)(get-info :decided-by)(get-value (x))", &mut out)?;
            assert_eq!(out.matches("(error ").count(), 1);
            assert!(
                !out.contains("\"\"") && out.ends_with("((x v127))\n"),
                "{out}"
            );
            session.feed(ending, &mut out)?;
        }
        assert_eq!(cx.len(), base, "{ending}");
        assert_eq!(cx.symbol_count(), 1);
        assert_eq!(cx.width(external)?, Width::W8);
        assert_eq!(cx.symbol("external", Width::W8)?, external);
    }
    Ok(())
}

#[test]
fn a_refused_reduction_does_not_exhaust_the_next_query() -> Result<(), Error> {
    use bitwright::ContextConfig;
    let labels = (0..64).map(|k| format!("(v{k})")).collect::<String>();
    let names = (0..64).map(|k| format!("x{k}")).collect::<Vec<_>>();
    let declarations = names
        .iter()
        .map(|n| format!("(declare-const {n} E)"))
        .collect::<String>();
    let mut cx = Context::with_config(ContextConfig::default().with_max_nodes(128));
    let mut out = String::new();
    Session::new(&mut cx, &Config::default()).feed(
        &format!(
            "(set-logic QF_DT)(declare-datatype E ({labels})){declarations}
         (check-sat-assuming ((or false (distinct {}))))
         (get-info :reason-unknown)(get-model)
         (check-sat-assuming ((= x0 v3)))(get-value (x0))
         (check-sat-assuming ((= x0 v2) (= x0 v3)))
         (check-sat-assuming ((= x0 v1)))(get-value (x0))(reset)",
            names.join(" ")
        ),
        &mut out,
    )?;
    assert!(
        out.starts_with("unknown\n") && out.contains("arena is full"),
        "{out}"
    );
    assert_eq!(out.matches("(error ").count(), 1);
    assert!(
        out.ends_with("sat\n((x0 v3))\nunsat\nsat\n((x0 v1))\n"),
        "{out}"
    );
    assert_eq!(cx.len(), 0);
    Ok(())
}

#[test]
fn one_shot_runs_release_private_words_even_on_output_errors() -> Result<(), Error> {
    struct Fixed;
    impl Clock for Fixed {
        fn now_ticks(&self) -> u64 {
            0
        }
    }
    struct Refuse;
    impl std::fmt::Write for Refuse {
        fn write_str(&mut self, _: &str) -> std::fmt::Result {
            Err(std::fmt::Error)
        }
    }
    let text = format!("{LIST}(assert (= x nil))(assert (hd x))(check-sat)");
    let mut cx = Context::new();
    cx.symbol("external", bitwright::Width::W8)?;
    let base = cx.checkpoint();
    let cfg = Config::default();
    let mut out = String::new();
    smtlib::run(&mut cx, &text, &cfg, &mut out)?;
    assert_eq!(cx.checkpoint(), base);
    smtlib::run_within(&mut cx, &text, &cfg, &Fixed, 100, &mut out)?;
    assert_eq!(cx.checkpoint(), base);
    assert!(smtlib::run(&mut cx, &text, &cfg, &mut Refuse).is_err());
    assert_eq!(cx.checkpoint(), base);
    // Session::script can be followed by more commands on the same session.
    let mut session = Session::new(&mut cx, &cfg);
    session.script(&text, &mut out)?;
    session.script("(get-value (x (hd nil)))(exit)", &mut out)?;
    assert_eq!(out, "sat\nsat\nsat\n((x nil) ((hd nil) true))\n");
    assert_eq!(cx.checkpoint(), base);
    Ok(())
}

#[test]
fn metadata_tracks_the_datatype_answer_across_updates() -> Result<(), Error> {
    let ask = "(get-info :tier)(get-info :decided-by)";
    let out = run(&format!(
        "{LIST}(assert (= x nil))(check-sat){ask}
         (push 0)(pop 0){ask}(assert x){ask}
         (push 1){ask}(check-sat)(assert (distinct x nil)){ask}
         (check-sat)(pop 1){ask}(check-sat)(declare-const z L){ask}"
    ))?;
    let rows = out.lines().collect::<Vec<_>>();
    assert_eq!(rows.len(), 19, "{out}");
    let empty = ["(:tier \"\")", "(:decided-by \"\")"];
    assert_eq!(rows[0], "sat");
    assert_ne!(rows[1..3], empty);
    assert_eq!(rows[1..3], rows[3..5]);
    assert!(rows[5].starts_with("(error "));
    assert_eq!(rows[1..3], rows[6..8]);
    for i in [8, 11, 14, 17] {
        assert_eq!(rows[i..i + 2], empty);
    }
    assert_eq!([rows[10], rows[13], rows[16]], ["sat", "unsat", "sat"]);

    struct Zero;
    impl Clock for Zero {
        fn now_ticks(&self) -> u64 {
            0
        }
    }
    let mut out = String::new();
    smtlib::run_within(
        &mut Context::new(),
        &format!(
            "{LIST}(check-sat)(get-info :reason-unknown)(assert true)(get-info :reason-unknown)"
        ),
        &Config::default(),
        &Zero,
        0,
        &mut out,
    )?;
    assert_eq!(
        out,
        "unknown\n(:reason-unknown \"the deadline passed\")\n(:reason-unknown \"\")\n"
    );
    Ok(())
}

#[test]
fn forced_selector_aliases_converge_without_warm_starts() -> Result<(), Error> {
    use std::fmt::Write as _;
    // A selector of nil is unconstrained, but every call must agree.
    for reverse in [false, true] {
        let n = 256;
        let mut s = LIST.to_owned();
        for i in 0..n {
            write!(s, "(declare-const a{i} L)").unwrap();
        }
        for j in 1..n {
            let i = if reverse { n - j } else { j };
            write!(s, "(assert (= a{i} (tl a{})))", i - 1).unwrap();
        }
        s.push_str("(assert (and (= a0 nil) (not (or (distinct (tl nil) nil) (not (hd nil))))))");
        s.push_str("(check-sat)(get-value (a255 (hd a255) (tl a255)))");
        s.push_str("(push 1)(assert (not (hd a255)))(check-sat)(pop 1)(check-sat)");
        assert_eq!(
            run(&s)?,
            "sat\n((a255 nil) ((hd a255) true) ((tl a255) nil))\nunsat\nsat\n"
        );
    }
    Ok(())
}

#[test]
fn selector_closure_preserves_field_definitions_and_does_not_cross_guards() -> Result<(), Error> {
    let out = run(&format!(
        "{LIST}
        (declare-const b Bool)
        (assert (= x (cons true nil)))
        (assert (= (tl x) nil))
        (assert (or (= y x) b))
        (assert (not (and (= y x) (not (hd y)))))
        (assert (not (distinct x y nil)))
        (check-sat-assuming ((= y nil) (not (hd nil))))
        (check-sat-assuming ((= y x) (not (hd y))))
        (check-sat-assuming ((= y (cons false nil))))
        (check-sat-assuming ((= y x) (not (hd nil))))
        (check-sat-assuming ((= (cons false y) x)))
        (check-sat-assuming ((= y nil) (hd nil)))
        (push 1)(assert (= y x))(assert (= (tl x) y))(check-sat)(pop 1)
        (check-sat-assuming ((= x nil)))(check-sat)"
    ))?;
    assert_eq!(
        out,
        "sat\nunsat\nunsat\nsat\nunsat\nsat\nunsat\nunsat\nsat\n"
    );
    Ok(())
}

#[test]
fn constructor_injectivity_and_boolean_results_survive_alias_reuse() -> Result<(), Error> {
    let out = run(&format!(
        "{LIST}
        (declare-const p Bool)(declare-const z L)
        (assert (= z (cons p x) (cons true y)))
        (assert (hd z))
        (check-sat-assuming ((distinct x y)))
        (check-sat-assuming ((not p)))
        (check-sat-assuming ((= (tl z) x)))
        (get-value (p (= x y) (hd z)))
        (push 1)(assert (= true false))(check-sat)(pop 1)(check-sat)"
    ))?;
    assert_eq!(
        out,
        "unsat\nunsat\nsat\n((p true) ((= x y) true) ((hd z) true))\nunsat\nsat\n"
    );
    Ok(())
}

/// Terms nest on the heap: a thread with little stack reads and answers every way of nesting.
#[test]
fn deep_terms_need_no_stack() {
    let n = 1_000;
    let cases = [
        ("(cons true ", ")", "sat"),
        ("(tl (cons p ", "))", "sat"),
        ("(ite p x (cons false ", "))", "sat"),
        ("(let ((x (cons p x))) ", ")", "unsat"),
        ("(cons p (let ((x ", ")) x))", "unsat"),
        ("(match x ((nil nil) ((cons h x) ", ")))", "sat"),
        (
            "(cons p (match ",
            " ((nil nil) ((cons h t) (cons h t)))))",
            "unsat",
        ),
        ("(cons p (! ", " :weight 1))", "unsat"),
    ];
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(move || {
            for (open, close, want) in cases {
                // In the second question the term is one `cons` or more above `x` itself.
                let script = format!(
                    "{LIST}(declare-const p Bool)(assert (= {} {}x{}))(check-sat)",
                    if want == "sat" { "y" } else { "x" },
                    open.repeat(n),
                    close.repeat(n)
                );
                assert_eq!(run(&script).unwrap().trim(), want, "{open}");
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
