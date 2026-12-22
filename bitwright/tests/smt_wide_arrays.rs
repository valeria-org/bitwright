#![cfg(all(feature = "smtlib", feature = "prove"))]

use bitwright::{Context, Error, smtlib, solve::Config};

fn run(script: &str) -> Result<String, Error> {
    let mut out = String::new();
    let summary = smtlib::run(&mut Context::new(), script, &Config::default(), &mut out)?;
    assert_eq!(summary.errors, 0, "{out}");
    assert_eq!(summary.unknown, 0, "{out}");
    Ok(out)
}

fn high(bits: usize) -> String {
    format!("#b1{}", "0".repeat(bits - 1))
}

#[test]
fn observed_addresses_preserve_both_directions_of_equality() -> Result<(), Error> {
    let hi = high(513);
    let out = run(&format!(
        "
        (set-logic QF_ABV)
        (declare-const x (_ BitVec 513))
        (declare-const y (_ BitVec 513))
        (declare-const a (Array (_ BitVec 513) (_ BitVec 8)))
        (check-sat-assuming ((= x y) (distinct (select a x) (select a y))))
        (check-sat-assuming ((distinct x y) (= (select (store (store a x #x00) y #xff) x) #xff)))
        (assert (distinct (select a {hi}) (select a (_ bv0 513))))
        (check-sat)
        (get-value ((= (select a {hi}) (select a (_ bv0 513)))))
    "
    ))?;
    assert!(out.starts_with("unsat\nunsat\nsat\n"), "{out}");
    assert!(out.trim_end().ends_with(" false))"), "{out}");
    Ok(())
}

#[test]
fn models_join_limbs_and_preserve_unmentioned_addresses() -> Result<(), Error> {
    let hi = high(513);
    let word = high(1025);
    let shape = "(Array (_ BitVec 513) (_ BitVec 1025))";
    let out=run(&format!("
        (set-logic QF_ABV)
        (declare-const a {shape})
        (assert (= a (store ((as const {shape}) (_ bv1 1025)) {hi} {word})))
        (check-sat)
        (get-model)
        (get-value ((select a {hi}) (select a (_ bv0 513)) (select (store a (_ bv3 513) (_ bv9 1025)) (_ bv4 513))))
    "))?;
    let (_, model) = out.split_once("sat\n(").unwrap();
    let (body, values) = model.split_once("\n)\n").unwrap();
    assert!(values.contains(&word), "{values}");
    assert_eq!(
        values.matches(&format!("#b{}1", "0".repeat(1024))).count(),
        2,
        "{values}"
    );
    let replay = run(&format!(
        "
        (set-logic QF_ABV){body}
        (assert (distinct a (store ((as const {shape}) (_ bv1 1025)) {hi} {word})))
        (check-sat)
    "
    ))?;
    assert_eq!(replay, "unsat\n");
    Ok(())
}

#[test]
fn extensional_witnesses_are_present_in_the_lifted_model() -> Result<(), Error> {
    let shape = "(Array (_ BitVec 1024) (_ BitVec 520))";
    let out = run(&format!(
        "
        (set-logic QF_ABV)
        (declare-const a {shape})
        (declare-const b {shape})
        (assert (distinct a b))
        (check-sat)
        (get-model)
    "
    ))?;
    let body = out
        .strip_prefix("sat\n(")
        .unwrap()
        .strip_suffix("\n)\n")
        .unwrap();
    let replay = run(&format!(
        "(set-logic QF_ABV){body}(assert (= a b))(check-sat)"
    ))?;
    assert_eq!(replay, "unsat\n");
    Ok(())
}

#[test]
fn wide_arrays_survive_scope_changes_and_keep_boolean_sorts() -> Result<(), Error> {
    let hi = high(513);
    let out = run(&format!(
        "
        (set-logic QF_ABV)
        (declare-const a (Array Bool (_ BitVec 513)))
        (assert (= (select a true) {hi}))
        (push 1)
        (declare-const b (Array (_ BitVec 513) Bool))
        (assert (select b {hi}))
        (assert (not (select b (select a true))))
        (check-sat)
        (pop 1)
        (declare-const b (Array (_ BitVec 1024) (_ BitVec 8)))
        (assert (= (select b (_ bv0 1024)) #x13))
        (check-sat)
        (get-value ((select b (_ bv0 1024))))
        (reset-assertions)
        (assert (= (select b (_ bv0 1024)) #x17))
        (check-sat)
        (reset)
        (declare-const b (Array (_ BitVec 513) Bool))
        (assert (select b {hi}))
        (check-sat)
    "
    ))?;
    assert!(out.starts_with("unsat\nsat\n"), "{out}");
    assert!(out.contains("#x13") || out.contains("(_ bv19 8)"), "{out}");
    assert!(out.ends_with("sat\nsat\n"), "{out}");
    Ok(())
}

#[test]
fn only_sessions_can_return_multiple_limbs_per_symbol() {
    let script = "(declare-const a (Array (_ BitVec 32) (_ BitVec 513)))";
    assert!(smtlib::import(&mut Context::new(), script).is_err());
}

#[test]
fn a_payload_can_be_the_next_arrays_address() -> Result<(), Error> {
    let hi = high(1025);
    let out = run(&format!(
        "
        (set-logic QF_ABV)
        (declare-const pointer (Array (_ BitVec 2) (_ BitVec 1025)))
        (declare-const a (Array (_ BitVec 1025) (_ BitVec 2)))
        (assert (= (select pointer #b00) {hi}))
        (assert (distinct (select a {hi}) (select a (select pointer #b00))))
        (check-sat)
    "
    ))?;
    assert_eq!(out, "unsat\n");
    Ok(())
}

#[test]
fn complemented_array_equality_requires_all_element_limbs() -> Result<(), Error> {
    let shape = "(Array (_ BitVec 1) (_ BitVec 513))";
    let hi = high(513);
    let out = run(&format!(
        "
        (set-logic QF_ABV)
        (declare-const p Bool)
        (define-fun a () {shape} ((as const {shape}) (_ bv0 513)))
        (define-fun b () {shape} (store a #b1 {hi}))
        (define-fun c () {shape} (ite p a b))
        (check-sat-assuming ((distinct a b c)))
        (check-sat-assuming ((= a b)))
        (check-sat-assuming ((distinct a b)))
        (get-value ((= a b)))
    "
    ))?;
    assert_eq!(out, "unsat\nunsat\nsat\n(((= a b) false))\n");
    Ok(())
}

#[test]
fn failed_commands_cannot_poison_the_address_journal() -> Result<(), Error> {
    let script = "
        (set-logic QF_ABV)
        (declare-const a (Array (_ BitVec 513) (_ BitVec 513)))
        (declare-const x (_ BitVec 513))
        (declare-const y (_ BitVec 514))
        (assert (= (select a y) x))
        (assert (= (store a x y) a))
        (assert (= (select a x) y))
        (assert (= (ite true a x) a))
        (assert (= (select (store a x x) x) x))
        (check-sat)
        (get-value ((= (select (store a x x) x) x)))
    ";
    let mut out = String::new();
    let summary = smtlib::run(&mut Context::new(), script, &Config::default(), &mut out)?;
    assert_eq!(summary.errors, 4, "{out}");
    assert_eq!(summary.sat, 1, "{out}");
    assert!(out.ends_with(" true))\n"), "{out}");
    Ok(())
}

#[test]
fn a_temporary_query_keeps_its_address_bindings_local() -> Result<(), Error> {
    let out = run("
        (set-logic QF_ABV)
        (declare-const a (Array (_ BitVec 513) Bool))
        (declare-const x (_ BitVec 513))
        (declare-const y (_ BitVec 513))
        (assert (= x y))
        (check-sat)
        (get-value ((select (store a x true) y)))
        (push 1)
        (assert (not (select (store a x true) y)))
        (check-sat)
        (pop 1)
        (check-sat)
        (get-value ((select (store a x true) y)))
    ")?;
    assert_eq!(
        out,
        "sat\n(((select (store a x true) y) true))\nunsat\nsat\n(((select (store a x true) y) true))\n"
    );
    Ok(())
}

#[test]
fn concrete_high_addresses_do_not_need_one_refinement_per_write() -> Result<(), Error> {
    let tail = "0".repeat(505);
    let mut stores = "((as const (Array (_ BitVec 513) Bool)) false)".to_string();
    for i in 1..=96 {
        stores = format!("(store {stores} #b{i:08b}{tail} true)");
    }
    let out = run(&format!(
        "
        (set-logic QF_ABV)
        (define-fun a () (Array (_ BitVec 513) Bool) {stores})
        (declare-const x (_ BitVec 513))
        (check-sat-assuming ((select a (_ bv0 513))))
        (check-sat-assuming ((= x #b00000001{tail}) (not (select a x))))
        (check-sat-assuming ((= x (_ bv0 513)) (not (select a x))))
        (get-value ((select a #b00000000{tail}) (select a #b00000001{tail})))
    "
    ))?;
    assert!(out.starts_with("unsat\nunsat\nsat\n"), "{out}");
    assert!(
        out.contains(" false)") && out.ends_with(" true))\n"),
        "{out}"
    );
    Ok(())
}

#[test]
fn defined_functions_can_consume_and_produce_wide_arrays() -> Result<(), Error> {
    let out = run("
        (set-logic QF_ABV)
        (define-sort Key () (_ BitVec 65536))
        (define-sort Data () (_ BitVec 513))
        (define-sort Arr () (Array Key Data))
        (declare-const a Arr)
        (declare-const x Key)
        (declare-const y Data)
        (define-fun put ((a0 Arr) (k Key) (v Data)) Arr (store a0 k v))
        (define-fun fill ((v Data)) Arr ((as const Arr) v))
        (assert (distinct (select (put a x y) x) y))
        (check-sat)
        (reset-assertions)
        (assert (= (select (put a x y) x) y))
        (check-sat)
        (get-value ((= (select (fill y) x) y)))
    ")?;
    assert_eq!(out, "unsat\nsat\n(((= (select (fill y) x) y) true))\n");
    Ok(())
}

#[test]
fn arithmetic_offsets_do_not_need_one_refinement_per_write() -> Result<(), Error> {
    for shift in [0, 512] {
        let mut table = "((as const (Array (_ BitVec 769) Bool)) false)".to_owned();
        for i in 1..=64 {
            let k = format!("#b{i:0width$b}{}", "0".repeat(shift), width = 769 - shift);
            table = format!("(store {table} (bvadd x {k}) true)");
        }
        let out = run(&format!(
            "
            (set-logic QF_ABV)
            (declare-const x (_ BitVec 769))
            (assert (select {table} x))
            (check-sat)
        "
        ))?;
        assert_eq!(out, "unsat\n");
    }
    Ok(())
}

#[test]
fn arithmetic_tags_leave_possible_aliases_free() -> Result<(), Error> {
    let high = format!("#b1{}1", "0".repeat(511));
    let out = run(&format!(
        "
        (set-logic QF_ABV)
        (define-sort Key () (_ BitVec 513))
        (define-sort Table () (Array Key Bool))
        (declare-const x Key)
        (declare-const y Key)
        (assert (= x (_ bv0 513)))
        (assert (= y (bvnot (_ bv0 513))))
        (push 1)
        (define-fun t () Table (store ((as const Table) false) (bvadd x (_ bv1 513)) true))
        (assert (select t (_ bv1 513)))
        (assert (select t (bvadd y (_ bv2 513))))
        (assert (select t (bvsub x (bvneg (_ bv1 513)))))
        (assert (not (select t (bvadd x {high}))))
        (check-sat)
        (get-value ((select t (_ bv1 513))))
        (pop 1)
        (push 1)
        (define-fun t () Table (store ((as const Table) false) (_ bv1 513) true))
        (assert (select t (bvadd x (_ bv1 513))))
        (assert (not (select t (bvadd x (_ bv2 513)))))
        (check-sat)
        (pop 1)
    "
    ))?;
    assert_eq!(out, "sat\n(((select t (_ bv1 513)) true))\nsat\n");
    Ok(())
}

#[test]
fn a_base_read_can_precede_the_first_offset_and_outlive_its_scope() -> Result<(), Error> {
    let mut stores = "base".to_owned();
    for i in 1..=64 {
        stores = format!("(store {stores} (bvadd x (_ bv{i} 513)) false)");
    }
    let out = run(&format!(
        "
        (set-logic QF_ABV)
        (define-sort Key () (_ BitVec 513))
        (define-sort Arr () (Array Key Bool))
        (declare-const x Key)
        (define-fun base () Arr (store ((as const Arr) false) x true))
        (push 1)
        (define-fun writes () Arr {stores})
        (check-sat-assuming ((not (select writes x))))
        (check-sat-assuming ((= x (_ bv0 513)) (select writes (_ bv0 513))))
        (pop 1)
        (assert (select base (_ bv0 513)))
        (check-sat)
        (get-value ((= x (_ bv0 513))))
    "
    ))?;
    assert_eq!(out, "unsat\nsat\nsat\n(((= x (_ bv0 513)) true))\n");
    Ok(())
}

#[test]
fn repeated_address_queries_follow_the_current_model() -> Result<(), Error> {
    let out = run("
        (set-logic QF_ABV)
        (define-sort W () (_ BitVec 513))
        (define-sort A () (Array W Bool))
        (declare-const x W)
        (define-fun i () W (bvadd x (_ bv1 513)))
        (define-fun a () A (store ((as const A) false) (_ bv1 513) true))
        (check-sat-assuming ((= x (_ bv0 513))))
        (get-value ((select a i) (select a i)))
        (check-sat-assuming ((= x (_ bv1 513))))
        (get-value ((select a i) (select a i)))
    ")?;
    assert_eq!(
        out,
        "sat\n(((select a i) true) ((select a i) true))\nsat\n(((select a i) false) ((select a i) false))\n"
    );
    Ok(())
}

#[test]
fn conditional_addresses_need_a_common_guard_on_the_selected_limbs() -> Result<(), Error> {
    let out = run("
        (set-logic QF_ABV)
        (define-sort W () (_ BitVec 513))
        (define-sort A () (Array W Bool))
        (declare-const p Bool)
        (declare-const q Bool)
        (define-fun z () W (_ bv0 513))
        (define-fun o () W (bvnot z))
        (define-fun a () A (store (store ((as const A) false) z true) o true))
        (define-fun h () (_ BitVec 257) (ite p ((_ extract 512 256) z) ((_ extract 512 256) o)))
        (define-fun l () (_ BitVec 256) (ite q ((_ extract 255 0) z) ((_ extract 255 0) o)))
        (check-sat-assuming ((not (select a (ite p z o)))))
        (check-sat-assuming (p (not q) (not (select a (concat h l)))))
        (get-value ((select a (concat h l)) (select a (ite p z o))))
    ")?;
    assert_eq!(
        out,
        "unsat\nsat\n(((select a (concat h l)) false) ((select a (ite p z o)) true))\n"
    );
    Ok(())
}
