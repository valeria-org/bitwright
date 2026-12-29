//! Functions given by recursion, by commands of the script or by its axioms: what follows from
//! them, and what they are in a model.

use super::quantifier_tests::limited;
use super::tests::answers;
use std::cell::Cell;

thread_local! {
    /// Leaves out the short try before formulas are read as rules, which small scripts end in.
    pub(super) static RULES_FIRST: Cell<bool> = const { Cell::new(false) };
}

fn by_rules(script: &str) -> String {
    RULES_FIRST.set(true);
    let out = answers(script);
    RULES_FIRST.set(false);
    out
}

/// Runs scripts that name their logic, both ways.
fn scripts(cases: &[(&str, &str)]) {
    for (script, want) in cases {
        assert_eq!(answers(script), *want, "{script}");
        assert_eq!(by_rules(script), *want, "by rules: {script}");
    }
}

#[test]
fn definitions_by_recursion_say_what_a_function_is() {
    scripts(&[
        (
            "(set-logic ALL)
             (define-fun-rec fact ((n Int)) Int (ite (<= n 0) 1 (* n (fact (- n 1)))))
             (declare-const x Int) (push) (assert (= x (fact 6))) (check-sat)
             (get-value (x (fact 4))) (pop) (assert (> x 3)) (assert (< (fact x) 24)) (check-sat)",
            "sat ((x 720) ((fact 4) 24)) unsat",
        ),
        (
            "(set-logic ALL)
             (define-fun-rec ones ((x (_ BitVec 8))) (_ BitVec 8)
               (ite (= x #x00) #x00 (bvadd (bvand x #x01) (ones (bvlshr x #x01)))))
             (declare-const x (_ BitVec 8)) (assert (= (ones x) #x07)) (assert (bvult x #x80))
             (check-sat) (get-value (x))",
            "sat ((x #x7f))",
        ),
        // Neither argument gets less in every application, but the two in order do.
        (
            "(set-logic ALL)
             (define-fun-rec ack ((m Int) (n Int)) Int (ite (<= m 0) (+ n 1)
               (ite (<= n 0) (ack (- m 1) 1) (ack (- m 1) (ack m (- n 1))))))
             (assert (distinct (ack 2 2) 7)) (check-sat)",
            "unsat",
        ),
        // A name is free again with the level of its definition.
        (
            "(set-logic ALL) (push)
             (define-fun-rec f ((n Int)) Int (ite (<= n 0) 0 (f (- n 1))))
             (assert (= (f 2) 1)) (check-sat) (pop)
             (define-fun f ((n Int)) Int (+ n 1)) (assert (= (f 2) 3)) (check-sat)",
            "unsat sat",
        ),
        // Logics without quantifiers.
        (
            "(set-logic QF_LIA)
             (define-fun-rec f ((n Int)) Int (ite (<= n 0) 0 (+ 2 (f (- n 1)))))
             (assert (= (f 5) 10)) (check-sat)",
            "sat",
        ),
        (
            "(set-logic QF_BV)
             (define-fun-rec f ((n (_ BitVec 4))) (_ BitVec 4) (ite (= n #x0) #x0 (f (bvsub n #x1))))
             (assert (= (f #x5) #x1)) (check-sat)",
            "unsat",
        ),
    ]);
}

/// A definition is an axiom, so there has to be a function like that.
#[test]
fn not_every_definition_has_a_function() {
    scripts(&[
        (
            "(set-logic ALL) (define-fun-rec f ((n Int)) Int (+ (f n) 1)) (check-sat)",
            "unsat",
        ),
        (
            "(set-logic ALL) (declare-const x Int)
             (define-fun-rec f ((n Int)) Int (ite (> n 0) (f (- n 1)) (f (- n 1))))
             (assert (= (f 3) x)) (check-sat) (assert (distinct (f 5) x)) (check-sat)",
            "sat unsat",
        ),
    ]);
}

#[test]
fn claims_follow_by_induction_over_constants() {
    scripts(&[
        (
            "(set-logic UFNIA)
             (define-fun-rec sum ((n Int)) Int (ite (<= n 0) 0 (+ n (sum (- n 1)))))
             (assert (not (forall ((n Int)) (=> (>= n 0) (= (* 2 (sum n)) (* n (+ n 1)))))))
             (check-sat)",
            "unsat",
        ),
        // Functions that go on with each other.
        (
            "(set-logic ALL)
             (define-funs-rec ((even ((n Int)) Bool) (odd ((n Int)) Bool))
               ((ite (<= n 0) (= n 0) (odd (- n 1))) (ite (<= n 0) false (even (- n 1)))))
             (assert (not (forall ((n Int)) (=> (>= n 0) (distinct (even n) (odd n))))))
             (check-sat)",
            "unsat",
        ),
        (
            "(set-logic ALL)
             (declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))
             (define-fun-rec app ((x L) (y L)) L (match x ((nil y) ((cons h t) (cons h (app t y))))))
             (assert (not (forall ((x L) (y L) (z L))
               (= (app (app x y) z) (app x (app y z)))))) (check-sat)",
            "unsat",
        ),
        // Values that have others of their sort only inside those of another.
        (
            "(set-logic ALL)
             (declare-datatypes ((T 0) (F 0))
               (((node (key Int) (kids F))) ((none) (more (one T) (rest F)))))
             (define-funs-rec ((size ((t T)) Int) (total ((f F)) Int))
               ((+ 1 (total (kids t)))
                (ite ((_ is none) f) 0 (+ (size (one f)) (total (rest f))))))
             (assert (not (forall ((f F)) (>= (total f) 0)))) (check-sat)",
            "unsat",
        ),
    ]);
}

/// An axiom can give a function by recursion for some arguments. Elsewhere it is something else,
/// also in the values that rest on that.
#[test]
fn axioms_with_conditions_have_models() {
    scripts(&[
        (
            "(set-logic ALL) (declare-fun f (Int Int) Int) (declare-const k Int)
             (assert (forall ((x Int) (y Int)) (=> (and (<= 0 x 3) (<= 0 y 3) (distinct y 0))
               (= (f x y) (f 1 (+ x 1))))))
             (assert (distinct (f (- 1) 1) 1)) (check-sat)
             (get-value ((= (f 3 1) (f 1 4)) (= (f 2 2) (f 1 3)) (= (f 1 3) (f 1 2))))",
            "sat (((= (f 3 1) (f 1 4)) true) ((= (f 2 2) (f 1 3)) true) ((= (f 1 3) (f 1 2)) true))",
        ),
        (
            "(set-logic ALL) (declare-fun g (Int Int) Int)
             (assert (forall ((x Int) (y Int)) (=> (and (<= 0 x 3) (<= 0 y 3) (distinct y 2))
               (= (g x y) (ite (distinct x 2) (mod x 2) (g (+ y 1) 1))))))
             (check-sat) (get-value ((g 1 1) (= (g 2 3) (g 4 1)) (= (g 2 1) (g 2 1))))",
            "sat (((g 1 1) 1) ((= (g 2 3) (g 4 1)) true) ((= (g 2 1) (g 2 1)) true))",
        ),
        // At one value of an argument, with others for the rest.
        (
            "(set-logic ALL) (declare-fun p (Int) Int) (declare-fun g (Int Int) Int)
             (declare-const k Int) (declare-const x Int) (assert (= (p 0) 1))
             (assert (forall ((n Int)) (=> (> n 0) (= (p n) (* 2 (p (- n 1)))))))
             (assert (> k 1))
             (assert (forall ((a Int)) (=> (<= 0 a (- (p k) 1)) (= (g k a)
               (+ (g (- k 1) (mod a (p (- k 1)))) (div a (p (- k 1))))))))
             (assert (<= 0 x (- (p k) 1))) (assert (= (g k x) 5)) (check-sat)",
            "sat",
        ),
        // That arguments can change places is no recursion.
        (
            "(set-logic ALL) (declare-fun p (Int) Int) (declare-fun g (Int Int Int) Int)
             (declare-const k Int) (assert (= (p 0) 1))
             (assert (forall ((n Int)) (=> (> n 0) (= (p n) (* 2 (p (- n 1)))))))
             (assert (forall ((a Int) (b Int)) (=> (and (<= 0 a (p k)) (<= 0 b (p k)))
               (= (g k a b) (g k b a)))))
             (assert (forall ((a Int)) (=> (<= 0 a (p k)) (= (g k a 0) a))))
             (assert (> k 2)) (check-sat)",
            "sat",
        ),
    ]);
}

/// A model that says `f(x) = f(x)` would leave open what the function is there.
#[test]
fn models_of_recursion_without_an_end_give_values() {
    let script = "(declare-fun f (Int Int) Int) (declare-const k Int)
         (assert (forall ((x Int) (y Int)) (=> (and (<= 0 x 3) (<= 0 y 3) (<= y k))
           (= (f x y) (ite (<= y k) (f y (mod k 2)) (f y y))))))
         (assert (<= 0 k 3))";
    let out = by_rules(&format!("(set-logic ALL) {script} (check-sat) (get-model)"));
    let model = out.strip_prefix("sat (").and_then(|m| m.strip_suffix(')'));
    let model = model.unwrap_or_else(|| panic!("no model: {out}"));
    let value = |v: &str| {
        answers(&format!(
            "(set-logic ALL) {model} (assert (= (f 0 0) {v})) (check-sat)"
        ))
    };
    let found = ["(- 1)", "0", "1", "2", "3"].map(value);
    let sat = found.iter().filter(|v| *v == "sat").count();
    assert_eq!(sat, 1, "{model}: {found:?}");
}

/// Below zero nothing says where this ends, and `f(x) = 3 - f(x + 1)` would do, were it not for
/// the one place the axiom does not speak of.
#[test]
fn a_way_back_ends_where_the_axiom_does() {
    let out = {
        RULES_FIRST.set(true);
        let out = limited(
            "(set-logic ALL) (declare-fun f (Int) Int)
             (assert (forall ((x Int)) (=> (distinct x (- 5)) (= (f x)
               (ite (> x 0) (+ (f (- x 1)) 1) (ite (= x 0) 1 (- 3 (f (- x 1)))))))))
             (assert (= (f (- 5)) 1)) (check-sat) (get-value ((f (- 4))))",
        );
        RULES_FIRST.set(false);
        out
    };
    let right = out == "sat (((f (- 4)) 2))";
    assert!(right || out.starts_with("unknown"), "{out}");
}
