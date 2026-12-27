//! Quantified formulas in whole scripts: what they decide, what a model of them says, and how
//! they live in sessions. The steps are tested one by one in [`super::audit`].

use super::tests::{all, answers};

#[test]
fn instances_come_from_the_terms_there_are() {
    all(&[
        (
            "(declare-sort U 0) (declare-fun le (U U) Bool) (declare-const a U)
             (declare-const b U) (declare-const c U) (declare-const d U)
             (assert (forall ((x U) (y U) (z U)) (=> (and (le x y) (le y z)) (le x z))))
             (assert (le a b)) (assert (le b c)) (assert (le c d)) (assert (not (le a d)))
             (check-sat)",
            "unsat",
        ),
        // A witness of one instance is a term for the next.
        (
            "(declare-fun p (Int) Bool) (declare-fun q (Int Int) Bool)
             (assert (forall ((x Int)) (=> (p x) (exists ((y Int)) (and (> y x) (q x y) (p y))))))
             (assert (p 0)) (assert (forall ((x Int) (y Int)) (=> (q x y) (= y (+ x 1))))) (push)
             (assert (not (p 3))) (check-sat) (pop)",
            "unsat",
        ),
        // By a pattern of the script.
        (
            "(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))
             (declare-fun len (L) Int) (assert (= (len nil) 0))
             (assert (forall ((x Int) (l L)) (! (= (len (cons x l)) (+ 1 (len l))) :pattern ((len (cons x l))))))
             (assert (not (= (len (cons 1 (cons 2 nil))) 2))) (check-sat)",
            "unsat",
        ),
        (
            "(declare-fun f (Int) Int)
             (assert (forall ((x Int)) (= (f x) (ite (<= x 0) 0 (+ x (f (- x 1)))))))
             (assert (not (= (f 4) 10))) (check-sat)",
            "unsat",
        ),
        // Arrays, where a trigger finds one variable after the other.
        (
            "(declare-const a (Array Int Int))
             (assert (forall ((i Int) (j Int)) (=> (<= 0 i j 100) (<= (select a i) (select a j)))))
             (assert (> (select a 10) (select a 90))) (check-sat)",
            "unsat",
        ),
        (
            "(declare-const a (Array Int Int)) (declare-const b (Array Int Int))
             (declare-const n Int)
             (assert (forall ((i Int)) (=> (<= 0 i n) (= (select a i) (+ (select b i) 1)))))
             (assert (>= n 3)) (assert (= (select b 2) 6)) (push)
             (assert (not (= (select a 2) 7))) (check-sat) (pop) (check-sat)",
            "unsat sat",
        ),
        (
            "(declare-fun f (String) Int)
             (assert (forall ((s String)) (= (f s) (str.len (str.++ s \"ab\")))))
             (assert (= (f \"xyz\") 6)) (check-sat)",
            "unsat",
        ),
        // Only arrays of the same sort can be the same.
        (
            "(declare-const a (Array Int Int)) (declare-const b (Array Bool Int))
             (assert (forall ((i Int)) (= (select a i) (select b (> i 0)))))
             (assert (= (select b true) 4)) (assert (not (= (select a 7) 4))) (check-sat)",
            "unsat",
        ),
    ]);
}

#[test]
fn an_answer_can_rest_on_all_values() {
    all(&[
        (
            "(declare-const k Int)
             (assert (forall ((x Int)) (exists ((y Int)) (and (< x (* 2 y)) (<= (* 2 y) (+ x k))))))
             (push) (assert (< k 2)) (check-sat) (pop) (assert (< k 10)) (check-sat)",
            "unsat sat",
        ),
        (
            "(assert (forall ((x Real)) (=> (< 0.0 x) (exists ((y Real)) (and (< 0.0 y) (< y x))))))
             (check-sat)
             (assert (exists ((x Real)) (and (< 0.0 x) (forall ((y Real)) (=> (< 0.0 y) (<= x y))))))
             (check-sat)",
            "sat unsat",
        ),
        (
            "(declare-const a (_ BitVec 32))
             (assert (forall ((x (_ BitVec 32))) (= (bvand x a) (bvurem x #x00000010))))
             (check-sat) (get-value (a)) (assert (= ((_ extract 0 0) a) #b0)) (check-sat)",
            "sat ((a #x0000000f)) unsat",
        ),
        (
            "(declare-const a (_ FloatingPoint 8 24))
             (assert (forall ((x (_ FloatingPoint 8 24))) (=> (not (fp.isNaN x)) (fp.leq x a))))
             (check-sat) (get-value (a)) (assert (not (fp.isInfinite a))) (check-sat)",
            "sat ((a (fp #b0 #b11111111 #b00000000000000000000000))) unsat",
        ),
        (
            "(declare-datatypes ((C 0)) (((r) (g) (b)))) (declare-fun f (C) C)
             (assert (forall ((x C)) (not (= (f x) x))))
             (assert (forall ((x C)) (= (f (f (f x))) x))) (check-sat)
             (assert (forall ((x C) (y C)) (=> (= (f x) (f y)) (= x r)))) (check-sat)",
            "sat unsat",
        ),
        // An uninterpreted sort has as many elements as the formulas leave it.
        (
            "(declare-sort U 0) (declare-const a U) (declare-const b U)
             (assert (forall ((x U)) (or (= x a) (= x b)))) (check-sat) (declare-const c U)
             (assert (distinct a b c)) (check-sat)",
            "sat unsat",
        ),
        (
            "(declare-sort U 0) (declare-fun f (U) U)
             (assert (forall ((x U) (y U)) (=> (= (f x) (f y)) (= x y))))
             (assert (exists ((y U)) (forall ((x U)) (not (= (f x) y))))) (declare-const a U)
             (declare-const b U) (assert (forall ((x U)) (or (= x a) (= x b)))) (check-sat)",
            "unsat",
        ),
        // One that indexes arrays has more elements than any of them tells apart.
        (
            "(declare-sort U 0) (declare-const a U) (declare-const x (Array U Int))
             (declare-const y (Array U Int)) (declare-fun p (U) Bool)
             (assert (forall ((u U)) (=> (p u) (= (select x u) (select y u)))))
             (assert (p a)) (assert (distinct x y)) (check-sat)
             (assert (forall ((u U)) (or (p u) (= (select y u) (select x u))))) (check-sat)",
            "sat unsat",
        ),
    ]);
}

#[test]
fn definitions_of_functions_are_put_in_their_place() {
    all(&[
        (
            "(declare-fun sq (Int) Int) (assert (forall ((x Int)) (= (sq x) (* x x))))
             (declare-const n Int) (assert (= (sq n) 49)) (assert (> n 0)) (check-sat)
             (get-value (n (sq 12))) (assert (not (= n 7))) (check-sat)",
            "sat ((n 7) ((sq 12) 144)) unsat",
        ),
        // One defined by another, one by a quantified formula, and one that is in its own way.
        (
            "(declare-fun f (Int) Int) (declare-fun g (Int Int) Int) (declare-fun p (Int) Bool)
             (declare-fun h (Int) Int) (declare-const a Int)
             (assert (forall ((x Int)) (= (f x) (+ (* 2 x) 1))))
             (assert (forall ((x Int) (y Int)) (= (g y x) (- (f x) y))))
             (assert (forall ((x Int)) (= (p x) (exists ((k Int)) (and (> k x) (= (f k) 7))))))
             (assert (forall ((x Int)) (= (h x) (- (h x) 0)))) (assert (= (g 1 a) 4))
             (assert (p a)) (check-sat) (get-value (a (f 100) (g 5 6) (p a)))
             (push) (assert (p 3)) (check-sat) (pop) (push) (assert (= (f 3) 7)) (check-sat) (pop)
             (assert (= (f a) (f 7))) (check-sat)",
            "sat ((a 2) ((f 100) 201) ((g 5 6) 8) ((p a) true)) unsat sat unsat",
        ),
        // Two that define each other define nothing.
        (
            "(declare-fun f (Int) Int) (declare-fun g (Int) Int)
             (assert (forall ((x Int)) (= (f x) (+ (g x) 1))))
             (assert (forall ((x Int)) (= (g x) (- (f x) 1)))) (assert (> (f 0) 5)) (check-sat)
             (assert (= (g 0) (f 0))) (check-sat)",
            "sat unsat",
        ),
    ]);
}

#[test]
fn a_model_gives_defined_functions_as_terms() {
    let out = answers(
        "(set-logic ALL) (declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))
         (declare-fun f (Int) Int) (declare-fun g ((_ BitVec 8) (_ BitVec 1)) (_ BitVec 8))
         (declare-fun h (L) L) (declare-fun r (Int) Real) (declare-fun q (Int) Bool)
         (declare-fun s (String) String) (declare-const k Int) (declare-const b (_ BitVec 8))
         (assert (forall ((x Int)) (= (f x) (ite (> x k) (* x x) 9))))
         (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 1)))
             (= (g x y) (bvadd (bvmul x b) (concat #b0000000 y)))))
         (assert (forall ((x L)) (= (h x) (ite ((_ is cons) x) (cons (+ 1 (hd x)) (tl x)) x))))
         (assert (forall ((x Int)) (= (r x) (/ (to_real x) 4.0))))
         (assert (forall ((x Int)) (= (q x) (forall ((z Int)) (=> (< z x) (< z k))))))
         (assert (forall ((x String)) (= (s x) (str.++ x \"ab\"))))
         (assert (= k 4)) (assert (= b #x02)) (check-sat) (get-model)",
    );
    for want in [
        "(define-fun f ((x0 Int)) Int (ite (not (<= x0 4)) (* x0 x0) 9))",
        "(define-fun g ((x0 (_ BitVec 8)) (x1 (_ BitVec 1))) (_ BitVec 8) \
         (bvadd (bvmul x0 #b00000010) ((_ zero_extend 7) x1)))",
        "(define-fun h ((x0 L)) L (ite ((_ is cons) x0) (cons (+ (hd x0) 1) (tl x0)) x0))",
        "(define-fun r ((x0 Int)) Real (* (/ 1.0 4.0) (to_real x0)))",
        "(define-fun q ((x0 Int)) Bool (forall ((y!0!0 Int)) \
         (or (<= (+ x0 (* (- 1) y!0!0)) 0) (<= y!0!0 3))))",
        "(define-fun s ((x0 String)) String (str.++ x0 \"ab\"))",
    ] {
        assert!(out.contains(want), "{want}\n{out}");
    }
}

#[test]
fn formulas_can_be_named_assumed_and_taken_back() {
    all(&[
        (
            "(set-option :produce-unsat-cores true) (declare-fun f (Int) Int)
             (declare-fun g (Int) Int) (assert (! (forall ((x Int)) (> (f x) x)) :named grows))
             (assert (! (forall ((x Int)) (< (f x) 100)) :named small))
             (assert (! (= (g 0) 1) :named other)) (check-sat) (get-unsat-core)",
            "unsat (grows small)",
        ),
        (
            "(declare-fun f (Int) Int) (declare-const p Bool) (declare-const q Bool)
             (assert (=> p (forall ((x Int)) (= (f x) 0))))
             (assert (=> q (exists ((x Int)) (= (f x) 1)))) (check-sat-assuming (p))
             (check-sat-assuming (q)) (check-sat-assuming (p q)) (check-sat)",
            "sat sat unsat sat",
        ),
        // Whether one holds is a truth value like others.
        (
            "(declare-fun f (Int) Int) (declare-const p Bool)
             (assert (= p (forall ((x Int)) (>= (f x) 0)))) (assert (= (f 5) (- 1))) (check-sat)
             (get-value (p)) (assert p) (check-sat)",
            "sat ((p false)) unsat",
        ),
        (
            "(declare-fun f (Int) Int) (define-fun pos () Bool (forall ((x Int)) (> (f x) 0)))
             (assert (or pos (= (f 1) 3))) (assert (= (f 2) 0)) (check-sat)
             (get-value ((f 1) (f 2)))",
            "sat (((f 1) 3) ((f 2) 0))",
        ),
        (
            "(declare-const x Int) (assert (= x 5))
             (assert (forall ((x Int)) (=> (< x 3) (exists ((x Int)) (= x 7)))))
             (assert (not (forall ((y Int)) (=> (= y x) (= y 4))))) (check-sat) (get-value (x))",
            "sat ((x 5))",
        ),
    ]);
}

#[test]
fn many_different_terms_take_as_many_equations() {
    let sorts = [("U", "(declare-sort U 0)"), ("Int", ""), ("Real", "")];
    for (sort, declared) in sorts {
        let names: Vec<String> = (0..600).map(|i| format!("c{i}")).collect();
        let mut script = format!("(set-logic ALL) {declared} (declare-fun f ({sort}) Int)");
        for c in &names {
            script += &format!("(declare-const {c} {sort})");
        }
        script += &format!(
            "(assert (distinct {})) (assert (forall ((x {sort})) (<= 0 (f x) 1))) (check-sat)
             (assert (or (= c3 c517) (= c90 c91))) (check-sat)",
            names.join(" ")
        );
        assert_eq!(answers(&script), "sat unsat", "{sort}");
    }
}

#[test]
fn what_is_not_decided_is_unknown() {
    let limited = crate::prove::Config::default().with_max_propagations(100_000);
    let cfg = crate::solve::Config::default().with_prove(limited);
    let mut out = String::new();
    // (No function with a finite table has a value above every argument.)
    let script = "(set-logic ALL) (declare-const x Int) (declare-fun f (Int) Int)
        (assert (forall ((y Int)) (> (f y) y))) (assert (> x 7)) (check-sat)
        (assert (< (f x) 9)) (assert (> x 8)) (check-sat)";
    crate::smtlib::run(&mut crate::Context::new(), script, &cfg, &mut out).unwrap();
    assert_eq!(
        out.split_whitespace().collect::<Vec<_>>(),
        ["unknown", "unsat"]
    );
}
