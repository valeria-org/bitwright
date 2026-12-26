//! Sort identities and concrete model values across SMT-LIB sessions.
#![cfg(all(feature = "smtlib", feature = "prove"))]

use bitwright::{Context, Error, smtlib, solve::Config};

fn run(s: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn same_encoding_does_not_make_sorts_interchangeable() -> Result<(), Error> {
    let prefix = "(declare-sort U 0) (declare-sort V 0)
        (declare-const u U) (declare-const v V)
        (declare-const w (_ BitVec 64))
        (declare-fun f (U) V)
        (declare-const a (Array U V))
        (declare-const b (Array V U))
        (declare-const c (Array Bool Bool))";
    for ill_sorted in [
        "(= u w)",
        "(= v u)",
        "(distinct u u v)",
        "(= (f v) v)",
        "(= (bvadd u u) w)",
        "(= (ite false u v) u)",
        "(= a b)",
        "(= a (ite true a b))",
        "(= (select a w) v)",
        "(= (select a v) v)",
        "(= (store a u w) a)",
        "(select c #b1)",
        "(= (store c true #b0) c)",
        "(= ((as const (Array Bool U)) v) ((as const (Array Bool U)) u))",
    ] {
        let s = format!("{prefix} (assert {ill_sorted})");
        assert!(smtlib::import(&mut Context::new(), &s).is_err(), "{s}");
        let out = run(&format!("{s} (assert (= (f u) v)) (check-sat)"))?;
        assert!(
            out.starts_with("(error ") && out.ends_with("\nsat\n"),
            "{s}\n{out}"
        );
    }
    Ok(())
}

#[test]
fn sort_aliases_function_results_and_array_entries_share_abstract_values() -> Result<(), Error> {
    let out = run("(set-logic QF_AUFBV)
        (declare-sort |Index type| 0) (define-sort I () |Index type|)
        (declare-sort E 0)
        (declare-const a (Array I E)) (declare-const i I) (declare-const e E)
        (declare-const f E) (declare-fun g (I Bool) E)
        (define-const other (Array I E) (store a i f))
        (assert (distinct e f)) (assert (= (select a i) e))
        (assert (= (g i false) f)) (assert (= (g i true) e))
        (check-sat) (get-model)
        (get-value (i e f (g i true) (select other i) (= (select a i) e) (= (g i false) e)))")?;
    assert!(!out.contains("error"), "{out}");
    assert!(
        out.contains("(define-fun a () (Array |Index type| E)"),
        "{out}"
    );
    assert!(!out.contains("(define-fun other"));
    assert!(
        out.contains("(define-fun g ((x!0 |Index type|) (x!1 Bool)) E"),
        "{out}"
    );
    let abstract_value = |name| {
        let start = format!("(define-fun {name} () ");
        let line = out.lines().find(|line| line.contains(&start)).unwrap();
        let value = &line[line.find("(as @bw!").unwrap()..];
        value.strip_suffix(')').unwrap()
    };
    let (i, e, f) = (
        abstract_value("i"),
        abstract_value("e"),
        abstract_value("f"),
    );
    assert_ne!(e, f);
    assert!(i.ends_with(" |Index type|)") && e.ends_with(" E)"));
    assert!(out.ends_with(&format!("((i {i}) (e {e}) (f {f}) ((g i true) {e}) ((select other i) {f}) ((= (select a i) e) true) ((= (g i false) e) false))\n")), "{out}");
    Ok(())
}

#[test]
fn boolean_domains_and_arrays_of_declared_elements() -> Result<(), Error> {
    let src = "(declare-sort U 0)
        (declare-const u U) (declare-const v U)
        (declare-const a (Array Bool U))
        (declare-const b (Array Bool Bool))
        (assert (distinct u v))
        (assert (= (store a true v) ((as const (Array Bool U)) v)))
        (assert (= (select a true) u))
        (assert (select b true))
        (assert (not (select b false)))
        (check-sat)
        (get-model)
        (get-value ((= (select a false) v) (select b false) (select b true)))
        (assert (distinct a (store ((as const (Array Bool U)) v) true u)))
        (check-sat)";
    let out = run(src)?;
    assert!(
        out.starts_with("sat\n")
            && out.contains("(Array Bool U)")
            && out.contains("(Array Bool Bool)"),
        "{out}"
    );
    assert!(out.ends_with("(((= (select a false) v) true) ((select b false) false) ((select b true) true))\nunsat\n"), "{out}");
    Ok(())
}

#[test]
fn scoped_sorts_and_existential_witnesses() -> Result<(), Error> {
    let out = run("(declare-sort U 0) (declare-const u U)
        (push 1) (declare-sort V 0) (declare-const v V) (declare-const a (Array V U))
        (assert (exists ((i V)) (distinct i v)))
        (check-sat) (get-model) (pop 1)
        (declare-sort W 0) (declare-const v W)
        (assert (exists ((i W)) (= (ite true i v) v)))
        (check-sat) (get-model)")?;
    let parts: Vec<_> = out.split("sat\n").collect();
    assert_eq!(parts.len(), 3, "{out}");
    assert!(parts[1].contains("() V (as @bw!") && parts[1].contains("(Array V U)"));
    assert!(
        parts[2].contains("() W (as @bw!")
            && !parts[2].contains(" V")
            && !parts[2].contains("(Array ")
    );
    Ok(())
}

#[test]
fn an_uninterpreted_index_is_not_known_to_have_more_than_one_value() -> Result<(), Error> {
    // Satisfiable on a singleton. Treating the index as a fixed width
    // word here would give a spurious refutation.
    let script = "(declare-sort I 0) (declare-const i I)
        (assert (= (store ((as const (Array I Bool)) false) i true)
                     ((as const (Array I Bool)) true)))
        (check-sat)";
    let out = run(&format!("(set-logic QF_AX) {script}"))?;
    assert!(
        out.contains("constant array with an uninterpreted index sort") && !out.contains("unsat"),
        "{out}"
    );
    assert_eq!(run(script)?, "unknown\n");
    Ok(())
}

#[test]
fn eager_congruence_preserves_sorts_when_a_tuple_exceeds_one_word() -> Result<(), Error> {
    let out = run("(declare-sort U 0)
        (declare-const x U) (declare-const y U)
        (declare-const a (_ BitVec 512))
        (declare-fun f (U (_ BitVec 512)) U)
        (assert (= (f x a) x)) (assert (distinct x y))
        (check-sat) (get-model)
        (get-value ((= (f x a) x) (= (f (ite (= x y) y x) a) x)))
        (assert (distinct (f x a) (f (ite (= x y) y x) a)))
        (check-sat)")?;
    // A nondefault row is printed as an ite. Either way, both the
    // arguments and the result have to retain their original sorts.
    let f = out
        .lines()
        .find_map(|s| {
            s.trim()
                .strip_prefix("(define-fun f ((x!0 U) (x!1 (_ BitVec 512))) U ")
        })
        .unwrap_or_else(|| panic!("{out}"));
    assert!(
        f.ends_with("(as @bw!0!0 U))") || f.ends_with("(as @bw!0!0 U)))"),
        "{out}"
    );
    assert!(
        out.ends_with("(((= (f x a) x) true) ((= (f (ite (= x y) y x) a) x) true))\nunsat\n"),
        "{out}"
    );
    Ok(())
}

#[test]
fn a_projection_only_covers_the_named_arguments_inside_its_scope() -> Result<(), Error> {
    use std::fmt::Write;
    let mut s = String::from(
        "(set-logic QF_UF)(declare-sort U 0)
        (declare-fun f (U U) U)
        (declare-const x U) (declare-const y U)
        (declare-const a0 U) (declare-const a1 U)
        (declare-const a2 U) (declare-const a3 U)
        (assert (distinct a0 a1 a2 a3))",
    );
    let membership = |v: &str| format!("(or (= {v} a0) (= a1 {v}) (= {v} a2) (= a3 {v}))");
    for i in 0..4 {
        for j in 0..4 {
            let entry = format!("(f a{i} a{j})");
            write!(
                s,
                "(assert {})(assert (= {entry} a{i}))",
                membership(&entry)
            )
            .unwrap();
        }
    }
    write!(
        s,
        "(assert {})(assert (distinct (f x y) x))
        (check-sat)
        (push 1)(assert {})
        (check-sat)(check-sat-assuming ((= x a3)))
        (pop 1)(check-sat)
        (get-value ((= x a0) (= x a1) (= x a2) (= x a3)))",
        membership("y"),
        membership("x")
    )
    .unwrap();
    let out = run(&s)?;
    assert_eq!(
        out,
        "sat\nunsat\nunsat\nsat\n(((= x a0) false) ((= x a1) false) ((= x a2) false) ((= x a3) false))\n"
    );
    Ok(())
}

#[test]
fn named_boolean_arguments_survive_renaming_and_false_packing() -> Result<(), Error> {
    let mut s = String::from(
        "(set-logic QF_UF)(declare-sort U 0)
        (declare-const x U)(declare-const y U)(assert (= x y))
        (declare-fun f (Bool U) U)(declare-const b0 Bool)",
    );
    for i in 0..80 {
        let j = i + 1;
        s += &format!(
            "(declare-const b{j} Bool)
          (assert (= b{j} (ite (= x y) b{i} (not b{i}))))"
        );
    }
    s += "(assert (distinct (f b80 y) (f false x)))
        (check-sat-assuming ((not b0)))
        (check-sat)(get-value (b0 b1 b54 b80))
        (check-sat-assuming ((not b76)))";
    assert_eq!(
        run(&s)?,
        "unsat\nsat\n((b0 true) (b1 true) (b54 true) (b80 true))\nunsat\n"
    );
    Ok(())
}
