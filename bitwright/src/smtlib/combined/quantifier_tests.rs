//! Quantified formulas in whole scripts: what they decide, what a model of them says, and how
//! they live in sessions. The steps are tested one by one in [`super::audit`].

use super::tests::{all, answers};
use crate::Context;
use crate::solve::Config;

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

/// Arrays of different sorts have the same operators, but not the same terms.
#[test]
fn arrays_of_different_sorts_are_kept_apart() {
    all(&[
        (
            "(define-sort FB () (_ FloatingPoint 4 4))
             (declare-const v0 Int)
             (declare-const v3 (Array FB Int))
             (declare-const v17 FB)
             (declare-const v18 Real)
             (declare-fun f0 ((Array FB Int) (Array Int Real)) Real)
             (assert (forall ((q1 (Array FB Int)) (q2 (Array Int Real))) (= (f0 q1 q2) (select q2 v0))))
             (assert (>= (to_real (select v3 v17)) (fp.to_real (fp.add RNE (_ +zero 4 4) v17))))
             (assert (forall ((q3 (Array FB Int)) (q4 (Array Int Real))) (= (f0 q3 q4) v18)))
             (check-sat)",
            "unsat",
        ),
    ]);
}

/// What holds at every integer says nothing of a half, although both are arguments of one
/// function.
#[test]
fn an_integer_variable_does_not_stand_for_a_fraction() {
    let real = "(declare-const a Real) (declare-const c Real) (assert (= a 0.5))";
    let scripts = [
        "(declare-fun f (Real) Real) (assert (= (f a) 1.0))
         (assert (forall ((x Int)) (= (f (to_real x)) 0.0)))",
        "(declare-fun g (Real Real) Real) (assert (= (g c a) 1.0))
         (assert (forall ((x Int)) (= (g c (+ (to_real x) 2.0)) 0.0)))",
        "(declare-const s (Array Real Real)) (assert (= (select s a) 1.0))
         (assert (forall ((x Int)) (= (select s (to_real x)) 0.0)))",
        "(declare-datatypes ((P 0)) (((mk (l Real) (r Real))))) (declare-fun p (P) Bool)
         (assert (p (mk a a))) (assert (forall ((x Int) (y Real)) (not (p (mk (to_real x) y)))))",
        "(assert (= (* c a) 1.5)) (declare-fun h (Int) Int) (assert (forall ((x Int))
             (! (=> (< 0.0 (* c (to_real x))) (< 2.5 (* c (to_real x))))
                :pattern ((* c (to_real x))))))",
    ];
    for script in scripts {
        let all = format!("(set-logic ALL) {real} {script} (check-sat)");
        assert_eq!(answers(&all), "sat", "{script}");
    }
    all(&[
        // A real term that is an integer is one of its values.
        (
            "(declare-fun p (Real) Bool) (declare-const n Int) (declare-const a Real)
             (assert (forall ((x Int)) (not (p (to_real x))))) (push)
             (assert (p (+ (to_real n) 1.0))) (check-sat) (pop) (assert (p a)) (check-sat)
             (assert (is_int a)) (check-sat)",
            "unsat sat unsat",
        ),
        // An integer is a value of a real variable, also as a factor.
        (
            "(declare-const v Int) (declare-fun p (Real) Bool) (assert (p (to_real v)))
             (assert (exists ((q Int) (r Int)) (>= 0 (* r r))))
             (assert (forall ((q Bool) (r Real)) (distinct (* r (to_real v)) r))) (check-sat)
             (assert (forall ((r Real)) (not (p r)))) (check-sat)",
            "unsat unsat",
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

/// Nothing but linear arithmetic between the quantifiers: a game decides it ([`super::game`]).
#[test]
fn quantifiers_over_linear_arithmetic_alternate() {
    all(&[
        // The greatest number that is no sum of fives and sevens.
        (
            "(declare-const n Int) (define-fun sum ((k Int)) Bool
                 (exists ((a Int) (b Int)) (and (>= a 0) (>= b 0) (= k (+ (* 5 a) (* 7 b))))))
             (assert (forall ((k Int)) (=> (> k n) (sum k))))
             (assert (forall ((m Int)) (=> (forall ((k Int)) (=> (> k m) (sum k))) (>= m n))))
             (check-sat) (get-value (n)) (assert (sum n)) (check-sat)",
            "sat ((n 23)) unsat",
        ),
        (
            "(assert (forall ((x Real)) (exists ((n Int)) (and (<= (to_real n) x)
                 (< x (+ (to_real n) 1.0)) (= n (to_int x)))))) (check-sat)
             (assert (exists ((x Real)) (forall ((n Int)) (ite (< (to_real n) x)
                 (< (to_real (+ n 1)) x) (> (to_real n) (+ x 0.5)))))) (check-sat)",
            "sat unsat",
        ),
        // Quantifiers on both sides of what is no conjunction or disjunction.
        (
            "(declare-const c Real) (assert (xor
                 (exists ((x Real)) (forall ((y Real)) (or (< y x) (< c y))))
                 (forall ((z Real)) (exists ((w Real)) (= (+ z w) c))))) (check-sat)",
            "unsat",
        ),
        // What decides a choice between numbers belongs to the reason, also if it is a symbol.
        (
            "(declare-const c Bool)
             (assert (forall ((x Int)) (exists ((y Int)) (= (ite c (* 2 y) (* 3 y)) (- x (mod x 2))))))
             (check-sat) (get-value (c)) (assert (not c)) (check-sat)",
            "sat ((c true)) unsat",
        ),
        (
            "(declare-const a Int) (assert (forall ((x Int)) (exists ((y Int) (z Int))
                 (and (= x (+ (* 6 y) (* a 2) (* 9 z))) (<= 0 z 2))))) (check-sat)",
            "unsat",
        ),
    ]);
}

#[test]
fn games_have_assumptions_cores_and_models() {
    all(&[
        (
            "(set-option :produce-unsat-cores true) (declare-const a Real) (declare-const b Real)
             (declare-const p Bool) (assert (! (forall ((x Real))
                 (exists ((y Real)) (and (< x y) (< y (+ x a))))) :named wide))
             (assert (! (or p (forall ((x Real)) (=> (< b x) (< (* 2.0 a) x)))) :named far))
             (assert (! (< a 1.0) :named small)) (check-sat) (get-value ((< 0.0 a) (< a 1.0)))
             (push) (assert (! (not p) :named q)) (assert (! (< b a) :named below)) (check-sat)
             (get-unsat-core) (pop) (check-sat-assuming ((= b 0.0) (not p))) (check-sat)",
            "sat (((< 0.0 a) true) ((< a 1.0) true)) unsat (wide far q below) unsat sat",
        ),
        // No later move may drop an assertion with a name.
        (
            "(set-option :produce-unsat-cores true) (assert (! (forall ((x Int)) (exists ((y Int))
                 (forall ((z Int)) (exists ((w Int)) (and (< (+ x z) (+ y w)) (< w 5)))))) :named n))
             (assert (! (exists ((x Real)) (< x 0.0)) :named other)) (check-sat)
             (get-unsat-core)",
            "unsat (n)",
        ),
        (
            "(set-option :produce-unsat-cores true) (declare-const a Real)
             (assert (exists ((x Real)) (forall ((y Real)) (< y x))))
             (assert (! (> a 1.0) :named n)) (check-sat) (get-unsat-core)",
            "unsat ()",
        ),
        // Which of the two formulas holds is part of the model.
        (
            "(declare-const a Int) (define-fun even () Bool (exists ((x Int)) (= a (* 2 x))))
             (define-fun least () Bool (forall ((x Int)) (=> (> (* 3 x) 10) (>= x a))))
             (assert (not (= even least))) (assert (<= 3 a 5)) (check-sat)
             (get-value (a even least)) (assert (> a 4)) (check-sat)",
            "sat ((a 3) (even false) (least true)) unsat",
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
    // (A core has what is needed, and can have more.)
    let core = answers(
        "(set-logic ALL) (set-option :produce-unsat-cores true) (declare-fun f (Int) Int)
         (declare-fun g (Int) Int) (assert (! (forall ((x Int)) (> (f x) x)) :named grows))
         (assert (! (forall ((x Int)) (< (f x) 100)) :named small))
         (assert (! (= (g 0) 1) :named other)) (check-sat) (get-unsat-core)",
    );
    assert!(core.starts_with("unsat (grows small"), "{core}");
    all(&[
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

#[test]
fn games_over_products_are_decided() {
    all(&[
        (
            "(declare-const m Real) (declare-const b Real) (declare-const e Real)
             (assert (forall ((t Real)) (exists ((s Real))
               (or (< t 0.0) (and (<= s t) (> s e)) (<= (* t t) (* b m))))))
             (assert (and (> e 0.0) (> b 0.0))) (check-sat)
             (assert (< m 0.0)) (check-sat)",
            "sat unsat",
        ),
        // Every cubic has a root, but not every square is one of a real number.
        (
            "(assert (forall ((a Real) (b Real)) (exists ((x Real))
               (= (+ (* x x x) (* a x) b) 0.0)))) (check-sat)
             (assert (forall ((a Real)) (exists ((x Real)) (= (* x x) a)))) (check-sat)",
            "sat unsat",
        ),
        // Where the numbers next to a point matter: a discriminant of zero.
        (
            "(declare-const b Real) (declare-const c Real)
             (assert (forall ((x Real)) (>= (+ (* x x) (* b x) c) 0.0)))
             (assert (exists ((x Real)) (= (+ (* x x) (* b x) c) 0.0)))
             (check-sat) (push) (assert (not (= (* b b) (* 4.0 c)))) (check-sat) (pop)
             (assert (= b 6.0)) (check-sat) (get-value (c))",
            "sat unsat sat ((c 9.0))",
        ),
        // Dividing by zero is a function of what is divided.
        (
            "(declare-const a Real) (declare-const b Real)
             (assert (forall ((x Real)) (=> (> (* x x) a) (< (/ x b) (* x x)))))
             (assert (= b 0.0)) (assert (> a 1.0)) (check-sat)
             (assert (> (/ 2.0 b) 4.0)) (assert (< a 4.0)) (check-sat)",
            "sat unsat",
        ),
    ]);
}

#[test]
fn a_constant_can_have_to_be_a_root() {
    assert_eq!(
        answers(
            "(set-logic NRA) (declare-const x Real) (assert (>= x 0.0))
             (assert (forall ((y Real)) (=> (> y x) (> (* y y) 2.0))))
             (assert (forall ((y Real)) (=> (and (<= 0.0 y) (< y x)) (< (* y y) 2.0))))
             (check-sat) (get-value (x (* x x) (< 1.414 x 1.415)))
             (assert (< (* x x x) 2.8)) (check-sat)"
        ),
        "sat ((x (root-obj (+ (^ x 2) (- 2)) 2)) ((* x x) 2.0) ((< 1.414 x 1.415) true)) unsat"
    );
}

/// With as much work as a few of the plans take.
pub(super) fn limited(script: &str) -> String {
    let limit = crate::prove::Config::default().with_max_propagations(1 << 25);
    let cfg = Config::default().with_prove(limit);
    let mut out = String::new();
    crate::smtlib::run(&mut Context::new(), script, &cfg, &mut out).unwrap();
    out
}

/// Powers of two, and what is known of them.
const POWERS: &str = "(set-logic UFNIA) (declare-fun f (Int) Int) (assert (= (f 0) 1))
    (assert (forall ((i Int)) (=> (> i 0) (= (f i) (* 2 (f (- i 1)))))))";

#[test]
fn functions_given_by_recursion_have_models() {
    assert_eq!(
        answers(&format!(
            "{POWERS} (declare-fun g (Int Int) Int)
             (assert (forall ((i Int) (a Int)) (=> (> i 0)
               (= (g i a) (+ (g (- i 1) (div a 2)) (* (f (- i 1)) (mod a 2)))))))
             (declare-const k Int) (assert (> k 2)) (assert (> (f k) 20)) (assert (= (g 0 0) 0))
             (check-sat) (get-value ((f 3) (g 3 2) (= (f k) (* 2 (f (- k 1))))))"
        )),
        "sat (((f 3) 8) ((g 3 2) 2) ((= (f k) (* 2 (f (- k 1)))) true))"
    );
    let model = answers(&format!("{POWERS} (check-sat) (get-model)"));
    assert!(
        model.contains(
            "(define-fun-rec f ((x0 Int)) Int (ite (not (<= x0 0)) (* 2 (f (+ x0 (- 1))))"
        ),
        "{model}"
    );
    // What a function rests on comes first, whichever was declared first.
    let model = answers(
        "(set-logic UFNIA) (declare-fun sum (Int) Int) (declare-fun one (Int) Int) (assert (= (sum 0) 0))
         (assert (forall ((i Int)) (=> (> i 0) (= (one i) (one (- i 1))))))
         (assert (forall ((i Int)) (=> (> i 0) (= (sum i) (+ (sum (- i 1)) (one i))))))
         (assert (= (sum 3) 6)) (check-sat) (get-model)",
    );
    let place = |f| model.find(&format!("define-fun-rec {f}"));
    assert!(
        place("one").is_some() && place("one") < place("sum"),
        "{model}"
    );
}

#[test]
fn claims_about_recursive_functions_follow_by_induction() {
    // No instances ever show these, but no model has to go through all numbers either.
    let claims = [
        "(forall ((k Int)) (=> (>= k 0) (>= (f k) 1)))",
        "(forall ((i Int) (j Int)) (=> (and (>= i 0) (< i j)) (< (f i) (f j))))",
        "(forall ((k Int)) (=> (>= k 0) (= (div k (f k)) 0)))",
        "(forall ((k Int) (x Int)) (=> (>= k 1) (distinct (- (f k) 1) (* 2 x))))",
        "(forall ((i Int) (j Int) (x Int))
           (=> (and (>= i 0) (>= j 0) (>= x 0) (distinct (mod (* x (f i)) (f j)) 0)) (< i j)))",
    ];
    let all: String = claims.iter().map(|c| format!("(assert {c})")).collect();
    assert_eq!(answers(&format!("{POWERS} {all} (check-sat)")), "sat");
    // Some that hold for a while.
    for no in [
        "(<= (f k) 100)",
        "(distinct (mod (f k) 7) 4)",
        "(distinct (f k) 1267650600228229401496703205376)",
    ] {
        let out = limited(&format!(
            "{POWERS} (assert (forall ((k Int)) (=> (>= k 0) {no}))) (check-sat)"
        ));
        assert!(!out.starts_with("sat"), "{no}: {out}");
    }
}

#[test]
fn values_can_suggest_a_rule() {
    let values = |last: i32| {
        format!(
            "(set-logic UFNIA) (declare-fun f (Int) Int)
             (assert (and (= (f 0) 1) (= (f 1) 2) (= (f 2) 4) (= (f 3) {last})))
             (assert (forall ((i Int) (j Int)) (=> (and (<= 0 i) (< i j)) (< (f i) (f j)))))
             (assert (forall ((i Int)) (=> (>= i 1) (= (mod (f i) 2) 0)))) (check-sat)"
        )
    };
    let more = "(get-value ((f 10)))";
    assert_eq!(answers(&(values(8) + more)), "sat (((f 10) 1024))");
    // A guess is none that has to hold.
    for other in [values(10), values(8) + "(assert (= (f 5) 40)) (check-sat)"] {
        let out = limited(&other);
        assert!(!out.contains("unsat"), "{other}: {out}");
    }
}
