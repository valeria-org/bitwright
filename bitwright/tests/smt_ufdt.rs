//! Uninterpreted functions over free datatypes in solver sessions.
#![cfg(all(feature = "smtlib", feature = "prove"))]

use bitwright::{
    Context, Error,
    engine::Clock,
    smtlib::{self, Session},
    solve::Config,
};
use std::fmt::Write as _;

fn run(script: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), script, &Config::default(), &mut out)?;
    Ok(out)
}

const LIST: &str = "(set-logic QF_UFDT)
    (declare-datatype List ((nil) (cons (hd Bool) (tl List))))
    (declare-const x List)(declare-const y List)
    (declare-fun step (List Bool) List)
    (declare-fun pred (List) Bool)";

#[test]
fn congruence_uses_ground_values_including_off_constructor_selectors() -> Result<(), Error> {
    let out = run(&format!(
        "{LIST}
        (assert ((_ is cons) x))(assert (= (tl x) nil))
        (assert (= y (cons (hd x) nil)))
        (check-sat-assuming ((distinct (step x (hd nil)) (step y (hd (tl x))))))
        (check-sat-assuming ((distinct (pred (step x true)) (pred (step y true)))))
        (assert (= (step x true) nil))(assert (= (step y false) x))
        (check-sat-assuming ((hd nil)))
        (get-value ((= x y) (step y true) (= (step x false) y) (hd (tl x))))
        (check-sat-assuming ((not (hd nil))))
        (get-value ((hd (tl x)) (= (step y (hd nil)) x)))"
    ))?;
    assert_eq!(
        out,
        "unsat\nunsat\nsat\n(((= x y) true) ((step y true) nil) ((= (step x false) y) true) ((hd (tl x)) true))\nsat\n(((hd (tl x)) false) ((= (step y (hd nil)) x) true))\n"
    );
    Ok(())
}

#[test]
fn shared_arguments_are_semantic_even_without_a_forced_equality() -> Result<(), Error> {
    let out = run("(set-logic QF_UFDT)
        (declare-sort Item 0)(declare-const a Item)(declare-const b Item)
        (declare-const guard Bool)
        (declare-datatype Answer ((no) (yes)))
        (declare-fun choose (Item Bool) Answer)
        (assert (= (choose a false) no))(assert (= (choose b false) no))
        (check-sat-assuming ((= (choose (ite guard a b) false) yes)))
        (check-sat-assuming ((= (choose (ite guard a b) true) yes)))
        (get-value ((choose (ite guard a b) true)
                    (choose (ite (not guard) b a) false)))")?;
    assert_eq!(
        out,
        "unsat\nsat\n(((choose (ite guard a b) true) yes) ((choose (ite (not guard) b a) false) no))\n"
    );
    Ok(())
}

#[test]
fn distinct_abstract_elements_can_inhabit_recursive_and_finite_fields() -> Result<(), Error> {
    let out = run("(set-logic QF_UFDT)
        (declare-sort A 0)(declare-sort B 0)
        (declare-datatype Pair ((pair (left A) (right B))))
        (declare-datatype Tree ((leaf (payload Pair)) (node (child Tree))))
        (declare-const a A)(declare-const b A)(declare-const z B)
        (declare-fun box (A) Tree)(declare-fun key (Tree) A)
        (assert (distinct a b))
        (assert (= (box a) (node (leaf (pair a z)))))
        (assert (= (box b) (node (leaf (pair b z)))))
        (assert (= (key (box a)) b))
        (check-sat-assuming ((= (box a) (box b))))
        (check-sat)
        (get-value ((= (key (node (leaf (pair a z)))) b)
            (= (left (payload (child (box a)))) a) (distinct (box a) (box b))))
        (get-model)(get-value (a b z))(get-model)")?;
    assert!(
        out.starts_with("unsat\nsat\n(((= (key (node (leaf (pair a z)))) b) true)"),
        "{out}"
    );
    assert!(out.contains("((distinct (box a) (box b)) true)"), "{out}");
    let (_, values) = out.split_once("\n(\n").unwrap();
    let (first, rest) = values.split_once("\n)\n").unwrap();
    assert!(
        first.contains("(as @bw!1!") && first.contains("(as @bw!2!"),
        "{out}"
    );
    assert!(
        first.contains("(define-fun key (") && first.contains("(define-fun box ("),
        "{out}"
    );
    assert!(rest.ends_with(&format!("(\n{first}\n)\n")), "{out}");
    Ok(())
}

#[test]
fn assumption_tables_and_defaults_survive_new_queries_only() -> Result<(), Error> {
    let script = "(set-logic QF_UFDT)
        (declare-datatype C ((red) (green) (blue)))
        (declare-fun f (C) C)(declare-fun |unused p| (C C) Bool)
        (define-fun twice ((x C)) C (f (f x)))
        (assert (! (= (f red) green) :named base))
        (check-sat-assuming ((= (f green) blue)))
        (get-value ((twice red) (f blue) (|unused p| blue red)))
        (get-value ((f (f red)) (f (twice red))))
        (push 1)(assert (! (= (f red) blue) :named changed))
        (check-sat)(get-unsat-core)(pop 1)
        (check-sat-assuming ((distinct (f red) green)))(get-unsat-assumptions)
        (check-sat)(get-value ((twice red)))
        (reset-assertions)(check-sat)(get-value ((f red) (twice red)))";
    let out = run(script)?;
    assert_eq!(
        out,
        "sat\n(((twice red) blue) ((f blue) red) ((|unused p| blue red) false))\n(((f (f red)) blue) ((f (twice red)) red))\nunsat\n(base changed)\nunsat\n((distinct (f red) green))\nsat\n(((twice red) red))\nsat\n(((f red) red) ((twice red) red))\n"
    );
    Ok(())
}

#[test]
fn invalid_requests_keep_the_model_and_pop_reclaims_signatures() -> Result<(), Error> {
    let out = run("(set-logic QF_UFDT)
        (declare-sort S 0)(declare-const a S)(declare-fun f (S) Bool)
        (assert (f a))(check-sat)
        (declare-sort Bad 1)
        (declare-fun f (Bool) S)
        (declare-fun broken (Bool Missing) S)
        (assert (f true))(assert (f a a))(assert f)
        (get-value ((match a ((_ true)))))
        (get-value ((f a)))
        (push 1)(declare-sort Bad 0)(declare-fun broken (Bad) S)
        (pop 1)(declare-datatype Bad ((one) (two)))
        (declare-fun broken (Bool) Bad)
        (assert (= (broken true) two))(check-sat)(get-value ((broken true)))
        (reset)(set-logic QF_DT)(declare-sort S 0)(declare-fun p (Bool) Bool)
        (declare-const p Bool)(assert p)(check-sat)")?;
    assert_eq!(out.matches("(error ").count(), 9, "{out}");
    assert!(
        out.contains("(((f a) true))\nsat\n(((broken true) two))"),
        "{out}"
    );
    assert!(out.ends_with("sat\n"), "{out}");
    Ok(())
}

#[test]
fn model_table_parameters_cannot_capture_constructors() -> Result<(), Error> {
    let members = (0..40).map(|k| format!("(x!{k})")).collect::<String>();
    let checks = (0..40)
        .map(|k| format!("(assert (= (f x!{k}) x!{}))", (k + 1) % 40))
        .collect::<String>();
    let prefix = format!("(set-logic QF_UFDT)(declare-datatype C ({members}))");
    let out = run(&format!(
        "{prefix}(declare-fun f (C) C){checks}(check-sat)(get-model)"
    ))?;
    let definition = out
        .strip_prefix("sat\n(\n  ")
        .and_then(|v| v.strip_suffix("\n)\n"))
        .unwrap();
    // Read the emitted total function back as a definition in a new session.
    let replay = run(&format!(
        "{prefix}{definition}{checks}(check-sat)(get-value ((f x!39)))"
    ))?;
    assert_eq!(replay, "sat\n(((f x!39) x!0))\n");
    Ok(())
}

#[test]
fn a_coloring_is_only_a_candidate_and_only_required_edges_form_a_clique() -> Result<(), Error> {
    let out = run("(set-logic QF_UFDT)
        (declare-datatype C ((a) (b)))(declare-fun f (C) C)
        (declare-const x C)(declare-const y C)(declare-const z C)
        (assert (distinct x y))(assert (not (= y z)))
        (check-sat-assuming ((not (= x y z))))
        (check-sat-assuming ((or (distinct x z) (= x z))))
        (check-sat-assuming ((not (or (= x z) (= x y)))))
        (check-sat-assuming ((distinct (f x) (f z))))
        (check-sat-assuming ((= (f y) a) (distinct (f y) (f x))))
        (get-value ((= x z) (f x) (f z)))")?;
    assert_eq!(
        out,
        "sat\nsat\nunsat\nunsat\nsat\n(((= x z) true) ((f x) b) ((f z) b))\n"
    );
    Ok(())
}

#[test]
fn large_enum_graphs_cross_word_boundaries_and_accept_alias_spellings() -> Result<(), Error> {
    let members = (0..65).map(|k| format!("(v{k})")).collect::<String>();
    let inputs = (0..66).map(|k| format!("(i{k})")).collect::<String>();
    let mut script = format!(
        "(set-logic QF_UFDT)(declare-datatype D ({inputs}))
        (declare-datatype C ({members}))(declare-fun paint (D) C)
        (assert (or ((_ is v64) (paint i0)) (= v62 (paint i0))))
        (assert (= (paint i0) v64))"
    );
    for i in 0..65 {
        for j in 0..i {
            write!(script, "(assert (distinct (paint i{i}) (paint i{j})))").unwrap();
        }
    }
    script.push_str("(check-sat)(get-value ((paint i0) (paint i65)))(push 1)");
    for i in 0..65 {
        write!(script, "(assert (not (= (paint i65) (paint i{i}))))").unwrap();
    }
    script.push_str("(check-sat)(pop 1)(check-sat)");
    assert_eq!(
        run(&script)?,
        "sat\n(((paint i0) v64) ((paint i65) v0))\nunsat\nsat\n"
    );
    Ok(())
}

#[test]
fn deadlines_stop_a_partial_enum_graph_before_a_model_is_published() -> Result<(), Error> {
    struct Ticks(std::cell::Cell<u64>);
    impl Clock for Ticks {
        fn now_ticks(&self) -> u64 {
            let n = self.0.get();
            self.0.set(n + 1);
            n
        }
    }
    let members = (0..384).map(|k| format!("(v{k})")).collect::<String>();
    let names = (0..384)
        .map(|k| format!("(f v{k})"))
        .collect::<Vec<_>>()
        .join(" ");
    let text = format!(
        "(set-logic QF_UFDT)(declare-datatype C ({members}))
        (declare-fun f (C) C)(assert (distinct {names}))(check-sat)
        (get-info :reason-unknown)(get-model)"
    );
    let mut out = String::new();
    let clock = Ticks(std::cell::Cell::new(0));
    smtlib::run_within(
        &mut Context::new(),
        &text,
        &Config::default(),
        &clock,
        20,
        &mut out,
    )?;
    assert!(
        out.starts_with("unknown\n(:reason-unknown \"the deadline passed\")\n(error "),
        "{out}"
    );
    Ok(())
}

#[test]
fn streamed_scope_recycling_and_reset_assertions_keep_only_live_calls() -> Result<(), Error> {
    let mut cx = Context::new();
    let base = cx.checkpoint();
    let mut out = String::new();
    let cfg = Config::default();
    let mut session = Session::new(&mut cx, &cfg);
    session.feed(
        "(set-logic QF_UFDT)(declare-fun g (Bool) Bool)(assert (g false))
        (define-fun wrap ((a Bool)) Bool (not (g a)))(reset-assertions)",
        &mut out,
    )?;
    for _ in 0..16 {
        session.feed(
            "(push 1)(declare-sort S 0)(declare-const x S)(declare-fun test (S) Bool)
            (assert (test x))(check-sat-assuming ((wrap false)))",
            &mut out,
        )?;
        session.feed("(get-value ((test x) (g false)))(pop 1)", &mut out)?;
    }
    session.feed("(exit)", &mut out)?;
    assert_eq!(out, "sat\n(((test x) true) ((g false) false))\n".repeat(16));
    assert_eq!(cx.checkpoint(), base);
    Ok(())
}

#[test]
fn qualified_abstract_values_are_local_to_model_queries() -> Result<(), Error> {
    let mut cx = Context::new();
    let mut session = Session::new(&mut cx, &Config::default());
    let mut out = String::new();
    session.feed(
        "(set-logic QF_UFDT)(declare-sort A 0)(declare-sort B 0)
        (declare-const x A)(declare-const y A)(declare-fun f (A) Bool)
        (assert (f x))(assert (not (f y)))(check-sat)(get-value (x))",
        &mut out,
    )?;
    let value = out
        .strip_prefix("sat\n((x ")
        .and_then(|v| v.strip_suffix("))\n"))
        .unwrap();
    assert!(
        value.starts_with("(as @bw!") && value.ends_with(" A)"),
        "{out}"
    );
    let query = format!(
        "(get-value ((f {value}) (= {value} x)))
        (assert (f {value}))(check-sat-assuming ((f {value})))
        (get-value ({}))(get-value ((f {value})))",
        value.replace(" A)", " B)")
    );
    let expected = format!("(((f {value}) true) ((= {value} x) true))\n");
    let tail = format!("(((f {value}) true))\n");
    out.clear();
    session.feed(&query, &mut out)?;
    assert!(out.starts_with(&expected) && out.ends_with(&tail), "{out}");
    assert_eq!(out.matches("(error ").count(), 3, "{out}");
    Ok(())
}

#[test]
fn all_different_can_assign_large_function_images() -> Result<(), Error> {
    let labels = (0..1000).map(|k| format!("(i{k})")).collect::<String>();
    let terms = (0..1000).map(|k| format!(" (f i{k})")).collect::<String>();
    let script = format!(
        "(set-logic QF_UFDT)(declare-sort U 0)
         (declare-datatype Label ({labels}))(declare-fun f (Label) U)
         (assert (distinct{terms}))
         (check-sat-assuming ((= (f i0) (f i999))))
         (check-sat)(get-value ((distinct (f i0) (f i999))
             (= (f (ite true i999 i0)) (f i999))))"
    );
    assert_eq!(
        run(&script)?,
        "unsat\nsat\n(((distinct (f i0) (f i999)) true) ((= (f (ite true i999 i0)) (f i999)) true))\n"
    );
    Ok(())
}

#[test]
fn long_compared_calls_need_only_congruence_of_the_common_context() -> Result<(), Error> {
    let mut script = String::from(
        "(set-logic QF_UFDT)(declare-sort U 0)
         (declare-const x0 U)(declare-const y0 U)(declare-const b Bool)
         (declare-fun f (U Bool) U)",
    );
    for k in 0..128 {
        for name in ['x', 'y'] {
            write!(script, "(define-fun {name}{} () U (f {name}{k} b))", k + 1).unwrap();
        }
    }
    script.push_str(
        "(assert (or b (= x0 y0)))
         (check-sat-assuming ((not b) (distinct x128 y128)))
         (check-sat-assuming (b (distinct x0 y0) (= x128 y128)))",
    );
    assert_eq!(run(&script)?, "unsat\nsat\n");
    Ok(())
}

#[test]
fn guarded_record_images_keep_nominal_atoms_during_model_compaction() -> Result<(), Error> {
    let out = run("(set-logic QF_UFDT)
        (declare-datatype L ((nil) (add (tail L))))
        (declare-datatype State ((make (left L))))
        (declare-sort Site 0)(declare-const a Site)
        (declare-fun f (State) Site)
        (declare-const x State)(declare-const y State)(declare-const b Bool)
        (assert (= (left x) nil))
        (assert (= (left y) (add nil)))
        (assert (ite b (= (left y) (left x)) (= (left y) (add nil))))
        (check-sat)(get-value (a (f x) (f y) (= a (f x)) b))")?;
    assert_eq!(
        out,
        "sat\n((a (as @bw!3!0 Site)) ((f x) (as @bw!3!0 Site)) ((f y) (as @bw!3!0 Site)) ((= a (f x)) true) (b false))\n"
    );
    Ok(())
}

#[test]
fn all_different_results_require_distinct_inputs_at_the_only_varying_position() -> Result<(), Error>
{
    let labels = (0..1000).map(|i| format!("(v{i})")).collect::<String>();
    let names = (0..1000)
        .map(|i| format!("(declare-const x{i} T)"))
        .collect::<String>();
    let terms = (0..1000)
        .map(|i| {
            let q = if i % 2 == 0 { "a" } else { "b" };
            format!(" (g (f {q} x{i}))")
        })
        .collect::<String>();
    let script = format!(
        "(set-logic QF_UFDT)(declare-sort U 0)
         (declare-datatype T ({labels})){names}
         (declare-const a Bool)(declare-const b Bool)
         (declare-fun f (Bool T) U)(declare-fun g (U) U)
         (assert (= a b))(assert (distinct{terms}))
         (check-sat-assuming ((= x0 x999)))
         (check-sat)(get-value ((distinct x0 x999)
            (distinct (g (f a x0)) (g (f b x999)))))"
    );
    assert_eq!(
        run(&script)?,
        "unsat\nsat\n(((distinct x0 x999) true) ((distinct (g (f a x0)) (g (f b x999))) true))\n"
    );
    Ok(())
}

#[test]
fn all_different_does_not_project_two_free_arguments_or_different_symbols() -> Result<(), Error> {
    let out = run("(set-logic QF_UFDT)
        (declare-sort U 0)(declare-datatype D ((a)(b)(c)(d)))
        (declare-fun f (D Bool) U)(declare-fun g (D Bool) U)
        (assert (or (= true false) true))
        (check-sat-assuming ((distinct (f a true) (f b true) (f c true) (f d true)
                                       (f a false) (f b false) (f c false) (f d false))))
        (check-sat-assuming ((distinct (f a true) (f b true) (f c true) (f d true)
                                       (g a true) (g b true) (g c true) (g d true))))")?;
    assert_eq!(out, "sat\nsat\n");
    Ok(())
}

#[test]
fn cycles_in_a_function_table_propagate_through_a_long_application_chain() -> Result<(), Error> {
    let mut script = String::from(
        "(set-logic QF_UFDT)
        (declare-datatype State ((a) (b) (c)))
        (declare-fun step (State) State)
        (declare-const x0 State)",
    );
    for n in 1..=192 {
        writeln!(script, "(define-fun x{n} () State (step x{}))", n - 1).unwrap();
    }
    script.push_str(
        "(assert (= x0 a))
        (assert (= (step a) b))
        (push 1)
        (assert (= (step b) a))
        (check-sat-assuming ((distinct x192 a)))
        (check-sat)
        (get-value (x1 x192))
        (pop 1)
        (assert (= (step b) c))
        (assert (= (step c) c))
        (check-sat)
        (get-value (x1 x192))",
    );
    assert_eq!(
        run(&script)?,
        "unsat\nsat\n((x1 b) (x192 a))\nsat\n((x1 b) (x192 c))\n"
    );
    Ok(())
}

#[test]
fn reindexing_congruent_arguments_preserves_positions_functions_and_scopes() -> Result<(), Error> {
    let script = "(set-logic QF_UFDT)
        (declare-sort A 0)
        (declare-datatype D ((box (key A)) (other)))
        (declare-const x A)(declare-const y A)(declare-const z A)
        (declare-fun f (A A A) D)(declare-fun g (A A A) D)
        (assert (= (f x x y) (box z)))
        (assert (= (f z z y) other))
        (assert (= (f y x x) other))
        (assert (= (g x x y) other))
        (check-sat)
        (check-sat-assuming ((= x z)))
        (check-sat-assuming ((= x y)))
        (check-sat)
        (get-value ((= (key (f x x y)) z) (= (g x x y) other)))
        (push 1)
        (assert (= x (key (f x x y))))
        (check-sat)
        (pop 1)
        (check-sat)";
    assert_eq!(
        run(script)?,
        "sat\nunsat\nunsat\nsat\n(((= (key (f x x y)) z) true) ((= (g x x y) other) true))\nunsat\nsat\n"
    );
    Ok(())
}
