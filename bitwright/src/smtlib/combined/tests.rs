use crate::Context;
use crate::solve::Config;
use crate::testutil::Rng;
use std::fmt::Write;

pub(super) fn answers(script: &str) -> String {
    let mut out = String::new();
    crate::smtlib::run(&mut Context::new(), script, &Config::default(), &mut out).unwrap();
    out.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// Runs scripts under `ALL`, which end in their checks.
pub(super) fn all(cases: &[(&str, &str)]) {
    for (script, want) in cases {
        let out = answers(&format!("(set-logic ALL) {script}"));
        assert_eq!(out, *want, "{script}");
    }
}

const LIST: &str = "(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))";

#[test]
fn theories_share_what_they_know() {
    all(&[
        // Integers and words.
        (
            "(declare-const b (_ BitVec 8)) (declare-const i Int)
             (assert (= i (* 3 (bv2nat b)))) (assert (= (bvand b #x03) #x03))
             (assert (< 750 i 760)) (check-sat) (get-value (b i))",
            "sat ((b #xfb) (i 753))",
        ),
        (
            "(declare-const i Int) (declare-fun f ((_ BitVec 8)) Int)
             (assert (= (f ((_ int2bv 8) i)) 1)) (assert (= (f ((_ int2bv 8) (+ i 256))) 2))
             (check-sat)",
            "unsat",
        ),
        // Functions of integers whose arguments the numbers force together.
        (
            "(declare-sort U 0) (declare-fun f (Int) U) (declare-const x Int) (declare-const y Int)
             (assert (<= x y)) (assert (< y (+ x 1))) (assert (distinct (f x) (f y))) (check-sat)",
            "unsat",
        ),
        // Arrays of datatypes, indexed by words.
        (
            "(declare-datatypes ((P 0)) (((mk (l Int) (r (_ BitVec 4))))))
             (declare-const a (Array (_ BitVec 4) P)) (declare-const i (_ BitVec 4))
             (assert (= (select (store a i (mk 7 i)) #x3) (mk 7 #x3)))
             (assert (not (= (select a #x3) (mk 7 #x3)))) (check-sat) (get-value (i))",
            "sat ((i #x3))",
        ),
        // Strings and reals.
        (
            "(declare-const s String) (declare-const r Real)
             (assert (= (to_real (str.len s)) (* 2.0 r))) (assert (> r 1.2)) (assert (< r 1.7))
             (assert (str.prefixof \"ab\" s)) (assert (= (str.at s 2) \"c\"))
             (check-sat) (get-value (s r))",
            "sat ((s \"abc\") (r (/ 3.0 2.0)))",
        ),
        // Floats and reals.
        (
            "(declare-const f (_ FloatingPoint 8 24)) (declare-const n Int)
             (assert (= (fp.to_real f) (to_real n))) (assert (> n 16777216)) (assert (< n 16777218))
             (check-sat) (assert (not (or (fp.isNaN f) (fp.isInfinite f)))) (check-sat)",
            "sat unsat",
        ),
        (
            "(declare-const f (_ FloatingPoint 5 11)) (declare-const r Real) (declare-const m RoundingMode)
             (assert (= f ((_ to_fp 5 11) m r))) (assert (< 2048.0 r 2050.0))
             (push) (assert (= (fp.to_real f) 2050.0)) (assert (< r 2049.0)) (check-sat)
             (assert (= m RNE)) (check-sat) (pop)
             (assert (= m RTN)) (assert (not (= (fp.to_real f) 2048.0))) (check-sat)",
            "sat unsat unsat",
        ),
        // What rounding can be off by, for thousands of floats at once.
        (
            "(declare-const f (_ FloatingPoint 8 24)) (declare-const r Real)
             (assert (= f ((_ to_fp 8 24) RTP r))) (assert (< 2048.0 r 2050.0))
             (assert (> (- (fp.to_real f) r) 0.0001)) (check-sat)
             (assert (> (- (fp.to_real f) r) 0.0003)) (check-sat)",
            "sat unsat",
        ),
        // Numbers of any size.
        (
            "(declare-const x Int) (declare-fun g (Int) Int)
             (assert (= (g x) (+ (* 100000000000000000000000000000000000000001 x) 1)))
             (assert (= (g 3) x)) (assert (= x 3)) (check-sat)",
            "unsat",
        ),
        // A truth value as an argument.
        (
            "(declare-fun f (Bool) Int) (declare-const p Bool) (declare-const q Bool)
             (assert (= (f true) 1)) (assert (= (f false) 2)) (assert (= (+ (f p) (f q)) 3))
             (assert p) (check-sat) (get-value (q))",
            "sat ((q false))",
        ),
    ]);
}

#[test]
fn operations_outside_their_domain_are_functions_of_their_arguments() {
    let list = |s: &str| format!("{LIST} {s}");
    let cases = [
        // Any value will do, but the same for the same arguments.
        (
            "(declare-const x Int) (declare-const y Int) (declare-fun f (Int) Int)
             (assert (= x y)) (assert (= (f 0) 0)) (assert (not (= (div x 0) (div y 0)))) (check-sat)"
                .to_string(),
            "unsat",
        ),
        (
            "(declare-const x Int) (declare-fun f (Int) Int) (assert (= (f x) (div x 0)))
             (assert (= (div x 0) (+ x 5))) (check-sat)"
                .to_string(),
            "sat",
        ),
        (
            list("(declare-const l L) (assert ((_ is nil) l)) (assert (= (hd l) 5))
                  (assert (= (hd nil) 6)) (check-sat)"),
            "unsat",
        ),
        (
            list("(declare-const l L) (assert ((_ is nil) l)) (assert (= (hd l) 5))
                  (check-sat) (get-value ((hd l) (hd nil)))"),
            "sat (((hd l) 5) ((hd nil) 5))",
        ),
    ];
    for (script, want) in &cases {
        all(&[(script, want)]);
    }
}

/// `(i + 1) * (i + 1)` takes `i * (i + 1)` to be known by `i * i`, where the search has it that
/// `j` is `i + 1`.
#[test]
fn products_follow_from_those_of_other_factors() {
    let steps = |more: &str| {
        format!(
            "(set-logic ALL) (declare-const q Bool) (declare-const u Int) (declare-const i Int)
             (declare-const j Int) (declare-const r Int) (declare-const s Int)
             (assert (or (and q (= r (* i i))) (= u 1))) (assert (=> q (= j (+ (* 2 i) 3))))
             (assert (=> q (= s (+ (* 4 r) (* 12 i) {more}))))
             (assert (or (distinct s (* j j)) (= u 2))) (assert (= u 0)) (check-sat)"
        )
    };
    all(&[(&steps("9"), "unsat"), (&steps("8"), "sat")]);
}

/// Scripts for this engine: another one knows integers without quantifiers.
fn quantified(cases: &[(&str, &str)]) {
    for (script, want) in cases {
        let script = format!(
            "(declare-fun p (Int) Int) (assert (forall ((i Int)) (>= (p i) 1)))
             (declare-const a Int) (declare-const b Int) (declare-const c Int)
             (declare-const d Int) {script}"
        );
        all(&[(&script, want)]);
    }
}

/// Integers in order are one apart at least, and their products with `c` are `c` apart.
#[test]
fn products_of_integers_in_order_leave_room_for_a_factor() {
    quantified(&[
        (
            "(assert (< a b)) (push) (assert (> c 0)) (push)
             (assert (> (+ (* a c) c) (* b c))) (check-sat) (pop)
             (assert (>= (+ (* a c) c) (* b c))) (check-sat) (pop)
             (assert (< c 0)) (push) (assert (< (+ (* a c) c) (* b c))) (check-sat) (pop)
             (assert (<= (+ (* a c) c) (* b c))) (check-sat)",
            "unsat sat unsat sat",
        ),
        // Fractions can be closer.
        (
            "(declare-const x Real) (declare-const y Real) (declare-const z Real)
             (assert (< x y)) (assert (> z 0.0)) (assert (> (+ (* x z) z) (* y z))) (check-sat)",
            "sat",
        ),
        // `d` divided by what is left of it gives back what that was.
        (
            "(assert (> a 0)) (assert (= b (div d a))) (assert (> b 0)) (assert (= c (div d b)))
             (assert (> c 0)) (push) (assert (distinct (div d c) b)) (check-sat) (pop)
             (push) (assert (< c a)) (check-sat) (pop) (assert (distinct c a)) (check-sat)",
            "unsat unsat sat",
        ),
    ]);
}

#[test]
fn a_factor_all_products_have_can_be_what_is_zero() {
    quantified(&[
        (
            "(declare-const e Int) (assert (= (* e (- (* (+ (* 4 a) 1) b) c d)) 0))
             (assert (distinct (* (+ (* 4 a) 1) b) (+ c d))) (push) (assert (distinct e 0))
             (check-sat) (pop) (check-sat) (get-value (e))",
            "unsat sat ((e 0))",
        ),
        (
            "(assert (= (* a b) (* 3 a c))) (push) (assert (distinct b (* 3 c))) (push)
             (assert (distinct a 0)) (check-sat) (pop) (check-sat) (get-value (a)) (pop)
             (assert (distinct a 0)) (check-sat)",
            "unsat sat ((a 0)) sat",
        ),
        // A number, or one term without the factor, is enough for that to say nothing.
        (
            "(assert (distinct a 0)) (push) (assert (= (* a b) (+ (* a c) 3)))
             (assert (> a 1)) (check-sat) (get-value (a (- b c))) (pop) (push)
             (assert (= (+ (* a b) 5) 0)) (assert (> b 1)) (check-sat) (get-value (a b)) (pop)
             (assert (> (* a b) (* a c))) (declare-const e Int) (assert (= (* a b) (+ (* a c) e)))
             (check-sat)",
            "sat ((a 3) ((- b c) 1)) sat ((a (- 1)) (b 5)) sat",
        ),
    ]);
}

/// What a remainder is by zero can be asked deep inside another one by the same.
#[test]
fn remainders_of_products_of_remainders_are_the_same() {
    let total = "(define-fun rest ((x Int) (y Int)) Int (ite (= y 0) x (mod x y)))";
    let by = |rest: &str| {
        format!(
            "{total} (assert (distinct ({rest} (* ({rest} (* a (- d a)) d) b) d)
                 ({rest} (* a ({rest} (* (- d a) b) d)) d)))"
        )
    };
    quantified(&[
        (
            &format!("{} (assert (distinct d 0)) (check-sat)", by("rest")),
            "unsat",
        ),
        // By zero the remainders of the script can be anything.
        (
            &format!(
                "{} (push) (assert (distinct d 0)) (check-sat) (pop) (check-sat) (get-value (d))",
                by("mod")
            ),
            "unsat sat ((d 0))",
        ),
        // The sum of remainders is not the remainder of the sum.
        (
            &format!(
                "{total} (assert (> d 0)) (assert (distinct (rest (+ a b) d)
                     (+ (rest a d) (rest b d)))) (check-sat)"
            ),
            "sat",
        ),
    ]);
}

#[test]
fn a_list_of_one_can_be_joined() {
    all(&[(
        "(set-logic ALL) (declare-const p Bool) (declare-const q Bool)
         (assert (and (and p) (or (or q)))) (push)
         (assert (not (and (or q) (and p)))) (check-sat) (pop) (check-sat)",
        "unsat sat",
    )]);
}

#[test]
fn datatypes_are_free_and_finite() {
    let list = |s: &str| format!("{LIST} (declare-const a L) (declare-const b L) {s} (check-sat)");
    for (script, want) in [
        // No list is its own tail, however far down.
        (
            "(assert (= a (cons 1 b))) (assert (= b (cons 2 (tl a))))",
            "unsat",
        ),
        (
            "(assert (= a (cons 1 b))) (assert (= (tl b) (cons (hd a) nil)))",
            "sat",
        ),
        (
            "(assert (= a (cons 1 b))) (assert (= b (cons 2 a)))",
            "unsat",
        ),
        (
            "(assert (= (cons 1 a) (cons (hd b) b))) (assert (not (= (hd a) 1)))
          (assert ((_ is cons) a))",
            "unsat",
        ),
        (
            "(assert (= (cons 1 a) b)) (assert (not (= (hd b) 1)))",
            "unsat",
        ),
        (
            "(assert (not ((_ is nil) a))) (assert (not ((_ is cons) a)))",
            "unsat",
        ),
        (
            "(assert (not (= a (cons (hd a) (tl a))))) (assert (not (= a nil)))",
            "unsat",
        ),
        (
            "(assert (match a ((nil false) ((cons x r) (and (= x 4) (= r b))))))
          (assert (match b ((nil true) (_ false))))",
            "sat",
        ),
    ] {
        all(&[(&list(script), want)]);
    }
    // Three colors for four things.
    all(&[(
        "(declare-datatypes ((C 0)) (((red) (green) (blue)))) (declare-fun f (Int) C)
         (assert (distinct (f 1) (f 2) (f 3))) (check-sat) (assert (distinct (f 1) (f 2) (f 4)))
         (assert (not (= (f 3) (f 4)))) (check-sat)",
        "sat unsat",
    )]);
    // Parameters, and datatypes in terms of each other.
    all(&[(
        "(declare-datatypes ((T 1) (F 1)) ((par (X) ((node (at X) (sub (F X)))))
            (par (X) ((none) (more (one (T X)) (rest (F X)))))))
         (declare-const t (T Real)) (declare-const u (T (_ BitVec 2)))
         (assert (= (sub t) (more (node 1.5 (as none (F Real))) (as none (F Real)))))
         (assert (= (at (one (sub t))) (at t))) (assert (= (at u) #b10))
         (check-sat) (get-value ((at t) (at u)))",
        "sat (((at t) (/ 3.0 2.0)) ((at u) #b10))",
    )]);
}

/// Operators that exist for several sorts are as many functions, and a sort has as many values
/// as it has, whatever the number of its bit patterns.
#[test]
fn sorts_that_look_alike_are_told_apart() {
    let one = "(assert (= n (bv2nat b))) (assert (= b #x3c00))";
    let b = "(declare-const b (_ BitVec 16)) (declare-const n Int)";
    // 0x3c00 is 1 in one format and 2^-7 in the other.
    all(&[
        (
            &format!(
                "{b} {one} (assert (= (fp.to_real ((_ to_fp 5 11) b)) 1.0))
                 (check-sat) (get-value ((fp.to_real ((_ to_fp 8 8) b))))"
            ),
            "sat (((fp.to_real ((_ to_fp 8 8) b)) (/ 1.0 128.0)))",
        ),
        (
            "(declare-sort U 0) (declare-const v Int) (declare-const u U)
             (declare-const a (Array Int Int)) (declare-const b (Array U Int))
             (assert (= a ((as const (Array Int Int)) v))) (assert (= b ((as const (Array U Int)) v)))
             (assert (= (select (store a v 5) v) (select (store b u 5) u)))
             (assert (not (= v (select (store b u 6) u)))) (check-sat)",
            "sat",
        ),
    ]);
    // Values that others leave: `nil` is taken, and any factor of 4 will do.
    let x = "(declare-const a (Array Int Int)) (declare-const x Real) (declare-const y Real)
         (declare-const m Int) (declare-const n Int) (declare-const k Int) (declare-const v L)";
    let left = format!(
        "{LIST} {x} (assert (= nil (tl nil))) (assert (distinct (cons m v) v nil)) (check-sat)"
    );
    let factor = format!(
        "{LIST} {x} (assert (= (* x y) (+ 1.0 3.0))) (assert (< (div k 5) (+ m n))) (check-sat)"
    );
    // No fraction is whole when squared, and only a root will do for `y` in the last.
    let whole = format!(
        "{LIST} {x} (assert (is_int (* x x))) (assert (> x 0.0)) (assert (not (= x 3.0)))
         (check-sat)"
    );
    let side = format!(
        "{LIST} {x} (declare-const p Bool) (assert (or (= (* y y) 2.0) p))
         (assert (= (* x y) 3.0)) (check-sat) (assert (not p)) (check-sat)"
    );
    all(&[
        (&left, "sat"),
        (&factor, "sat"),
        (&whole, "sat"),
        (&side, "sat sat"),
    ]);
    // The index has a part of another theory inside, and nothing else mentions it.
    all(&[(
        "(declare-const a (Array (_ BitVec 8) Int)) (declare-const b (Array (_ BitVec 8) Int))
         (declare-const x (_ FloatingPoint 3 5)) (declare-const i (_ BitVec 8))
         (assert (= (store a (bvadd i #x03 ((_ fp.to_ubv 8) RNE x)) 5) (store b i 5)))
         (assert (= x (_ NaN 3 5))) (assert (not (= (select a i) 5))) (check-sat)",
        "sat",
    )]);
    // Of three factors, two make a product nothing else mentions.
    all(&[(
        "(declare-const s String) (declare-const x Int) (push) (assert (< (div x x) (* x x))) (pop)
         (assert (distinct x (* x (* x x)))) (check-sat)",
        "sat",
    )]);
    // Products of an integer and a real are compared here, and both are zero.
    all(&[(
        "(declare-const n Int) (declare-const m Int) (declare-const r Real)
         (assert (= (div m m) 0)) (assert (= (/ 1 (* n n)) r))
         (assert (> 0 (* (+ n 2) (to_int r)))) (check-sat)",
        "sat",
    )]);
    // Nothing says that a declared sort has a second element.
    all(&[(
        "(declare-sort U 0) (declare-const u U) (declare-const n Int)
         (assert (= (store ((as const (Array U Int)) 1) u n) ((as const (Array U Int)) 2)))
         (check-sat) (assert (not (= n 2))) (check-sat)",
        "unknown unsat",
    )]);
    // Arrays written at every index differ from one that is constant nowhere.
    let float = |s: u32, e: u32, m: u32| format!("(fp #b{s} #b{e:02b} #b{m:02b})");
    let mut floats: Vec<String> = (0..32)
        .map(|k| (k >> 4, k >> 2 & 3, k & 3))
        .filter(|&(_, e, m)| e != 3 || m == 0)
        .map(|(s, e, m)| float(s, e, m))
        .collect();
    floats.push("(_ NaN 2 3)".into());
    let words = (0..4).map(|k| format!("(_ bv{k} 2)")).collect();
    let modes = ["RNE", "RNA", "RTP", "RTN", "RTZ"]
        .map(String::from)
        .to_vec();
    let truths = ["true", "false"].map(String::from).to_vec();
    for (sort, values) in [
        ("(_ FloatingPoint 2 3)", floats),
        ("(_ BitVec 2)", words),
        ("RoundingMode", modes),
        ("Bool", truths),
    ] {
        for count in [values.len() - 1, values.len()] {
            let mut array = format!("((as const (Array {sort} Int)) 2)");
            for v in &values[..count] {
                array = format!("(store {array} {v} 1)");
            }
            let script = format!(
                "(declare-const a (Array {sort} Int)) (assert (= a {array}))
                 (push) (assert (= a ((as const (Array {sort} Int)) 1))) (check-sat) (pop)
                 (assert (not (= a ((as const (Array {sort} Int)) 1)))) (check-sat)"
            );
            let full = count == values.len();
            let want = if full { "sat unsat" } else { "unsat sat" };
            all(&[(&script, want)]);
        }
    }
}

#[test]
fn quantifiers_answer_only_what_follows() {
    all(&[
        (
            "(declare-const a (Array Int Int))
             (assert (exists ((i Int)) (and (> i 3) (= (select a i) i)))) (check-sat)",
            "sat",
        ),
        (
            "(declare-datatypes ((C 0)) (((red) (green)))) (declare-fun f (C) Int)
             (assert (forall ((c C)) (> (f c) 2))) (assert (< (+ (f red) (f green)) 6)) (check-sat)",
            "unsat",
        ),
        // The rest is contradictory whatever the quantifier says.
        (
            "(declare-const x Int) (declare-fun f (Int) Int)
             (assert (forall ((y Int)) (> (f y) y))) (assert (= (* 2 x) 7)) (check-sat)",
            "unsat",
        ),
    ]);
}

#[test]
fn integers_on_curves_are_whole() {
    all(&[
        // Real numbers would do.
        (
            "(declare-const x Int) (assert (< 2401 (* x x x x))) (assert (<= (* x x) (* 7 x)))
             (check-sat)",
            "unsat",
        ),
        (
            "(declare-const x Int) (declare-const y Int) (declare-const u Real)
             (assert (= (* x x) (+ (* 2 y y) 1))) (assert (< 3 x)) (assert (< x 18))
             (assert (= (* u u) (to_real x))) (assert (> u 0.0)) (check-sat)
             (get-value (x (* y y) (< 4.12 u 4.13)))",
            "sat ((x 17) ((* y y) 144) ((< 4.12 u 4.13) true))",
        ),
    ]);
}

#[test]
fn numbers_do_not_grow_without_limit() {
    // The last of these squares has 2^40 digits, or that degree.
    for x in ["(assert (= x 3))", "(assert (< 2 x 5))"] {
        let mut script = format!("(declare-const x Int) (declare-fun f (Int) Int) {x}");
        script += "(assert (> (f x) (let ((a0 (* x x)))";
        for i in 1..40 {
            let _ = write!(script, "(let ((a{i} (* a{0} a{0})))", i - 1);
        }
        let _ = write!(script, "a39{}", ")".repeat(42));
        let mut out = String::new();
        let limited = crate::prove::Config::default().with_max_propagations(50_000);
        let cfg = Config::default().with_prove(limited);
        let script = format!("(set-logic ALL) {script} (check-sat)");
        crate::smtlib::run(&mut Context::new(), &script, &cfg, &mut out).unwrap();
        assert_eq!(out.trim(), "unknown", "{x}");
    }
}

#[test]
fn the_session_works_as_for_other_logics() {
    let script = "
        (declare-const x Int) (declare-const s String) (declare-const b (_ BitVec 4))
        (assert (! (= x (bv2nat b)) :named link))
        (assert (! (= (str.len s) x) :named length))
        (push)
        (assert (! (> x 20) :named big))
        (check-sat) (get-unsat-core)
        (pop)
        (check-sat-assuming ((> x 14) (< x 16) (= b #x0)))
        (get-unsat-assumptions)
        (check-sat-assuming ((> x 14)))
        (get-value (x b (str.len s)))
        (reset-assertions)
        (assert (> x 20)) (check-sat)
        (minimize b)
        (get-option :produce-proofs)";
    assert_eq!(
        answers(&format!("(set-logic ALL) {script}")),
        "unsat (link big) unsat ((> x 14) (= b #x0)) sat ((x 15) (b #xf) ((str.len s) 15)) sat \
         (error \"unsupported: optimization in arithmetic logic\") false"
    );
}

/// The engine is the one a script needs, whatever its logic is called.
#[test]
fn a_script_gets_the_engine_it_needs() {
    let by = |script: &str| answers(&format!("{script} (check-sat) (get-info :decided-by)"));
    let numbers = "(declare-const x Int) (declare-const y Int) (assert (< x y)) (assert (< y x))";
    let want = by(&format!("(set-logic QF_IDL) {numbers}"));
    for logic in ["(set-logic ALL)", "(set-logic QF_AUFDTLIA)", ""] {
        assert_eq!(by(&format!("{logic} {numbers}")), want, "{logic}");
    }
    let words = "(declare-const b (_ BitVec 8)) (assert (= (bvmul b b) #x03))";
    let want = by(&format!("(set-logic QF_BV) {words}"));
    for logic in ["(set-logic ALL)", ""] {
        assert_eq!(by(&format!("{logic} {words}")), want, "{logic}");
    }
    let mixed = format!("(set-logic ALL) {numbers} {words} (assert (= x (bv2nat b)))");
    assert_eq!(by(&mixed), "unsat (:decided-by \"Theories\")");
}

/// A session that arrives piece by piece changes its engine when it has to, and keeps its
/// scopes, names and values.
#[test]
fn a_session_changes_its_engine_and_stays_the_same() {
    let mut cx = Context::new();
    let cfg = Config::default();
    let mut s = crate::smtlib::Session::new(&mut cx, &cfg);
    for (piece, want) in [
        (
            "(declare-const b (_ BitVec 8)) (assert (= b #x11)) (check-sat)",
            "sat",
        ),
        (
            "(push) (declare-const i Int) (assert (! (= i (bv2nat b)) :named same))",
            "",
        ),
        ("(check-sat) (get-value (i b))", "sat ((i 17) (b #x11))"),
        (
            "(push) (declare-datatypes ((D 0)) (((d (n Int))))) (declare-const v D)",
            "",
        ),
        (
            "(assert (! (= (n v) (+ i 1)) :named next)) (check-sat)",
            "sat",
        ),
        (
            "(assert (! (= v (d 17)) :named given)) (check-sat)",
            "unsat",
        ),
        ("(get-unsat-core)", "(same next given)"),
        ("(pop) (check-sat) (get-value (i))", "sat ((i 17))"),
        (
            "(declare-const v (_ BitVec 8)) (assert (= v b)) (check-sat)",
            "sat",
        ),
        ("(pop) (assert (= b #x12)) (check-sat)", "unsat"),
        (
            "(reset) (declare-const n Int) (declare-const bvn Int) (assert (< 2 n 4)) (check-sat)",
            "sat",
        ),
        // A question about a model is for the engine that has it.
        (
            "(get-value ((* n n)))",
            "(error \"unsupported: the arithmetic operator *\")",
        ),
        ("(get-value (n))", "((n 3))"),
        (
            "(assert (= n nothing))",
            "(error \"undeclared symbol (at bytes 13..20)\")",
        ),
        (
            "(declare-const s String) (assert (= (str.len s) n)) (check-sat)",
            "sat",
        ),
        (
            "(reset) (declare-const b Real) (assert (= (* 3.0 b) 1.0)) (check-sat)",
            "sat",
        ),
        ("(get-value (b))", "((b (/ 1.0 3.0)))"),
    ] {
        let mut out = String::new();
        s.feed(piece, &mut out).unwrap();
        let out = out.split_whitespace().collect::<Vec<_>>().join(" ");
        assert_eq!(out, want, "{piece}");
    }
}

#[test]
fn what_one_engine_leaves_open_another_decides() {
    // Numbers beyond the one of the logic.
    let wide = "(declare-const x Int) (assert (= (* 3 x) 1000000000000000000000000000000000000000000000000003))
        (check-sat) (assert (> x 333333333333333333333333333333333333333333333333334)) (check-sat)";
    for logic in ["QF_LIA", "ALL"] {
        assert_eq!(
            answers(&format!("(set-logic {logic}) {wide}")),
            "unsat unsat",
            "{logic}"
        );
    }
    // Products of integers without bounds.
    let square =
        "(declare-const i Int) (declare-const n Int) (declare-const r Int) (declare-const p Bool)
        (assert (or p (and (<= i n) (>= i n) (= r (* i i)) (distinct r (* n n)))))
        (assert (or (not p) (and (= i (+ n 1)) (= r (* i i)) (distinct r (+ (* n n) (* 2 n) 1)))))
        (check-sat)";
    for logic in ["QF_NIA", "ALL"] {
        assert_eq!(
            answers(&format!("(set-logic {logic}) {square}")),
            "unsat",
            "{logic}"
        );
    }
    // An assertion no engine reads leaves no model to trust, but contradictions stand.
    let lost = "(set-logic ALL) (declare-const x Int) (declare-const y Real)
        (push) (assert (= x unknown_name)) (check-sat) (get-info :reason-unknown)
        (assert (= (* 2 x) 5)) (check-sat) (pop) (check-sat)";
    assert_eq!(
        answers(lost),
        "(error \"undeclared symbol (at bytes 89..101)\") unknown \
         (:reason-unknown \"an assertion could not be read\") unsat sat"
    );
}

/// A formula and its value, over `x` and `y` in -2..=2, `p`, a word `b` of two bits, and `c`
/// of three colors, with a function of integers given by a table.
struct Small {
    text: String,
    of: Box<dyn Fn(&World) -> i64>,
}

struct World {
    x: i64,
    y: i64,
    p: bool,
    b: i64,
    c: i64,
    f: [i64; 5],
}

fn number(r: &mut Rng, depth: u32) -> Small {
    let small = |text: String, of: Box<dyn Fn(&World) -> i64>| Small { text, of };
    if depth == 0 || r.below(5) == 0 {
        return match r.below(5) {
            0 => small("x".into(), Box::new(|w| w.x)),
            1 => small("y".into(), Box::new(|w| w.y)),
            2 => small("(bv2nat b)".into(), Box::new(|w| w.b)),
            _ => {
                let k = r.below(4) as i64;
                small(k.to_string(), Box::new(move |_| k))
            }
        };
    }
    let (a, b) = (number(r, depth - 1), number(r, depth - 1));
    let (s, t) = (a.text, b.text);
    let (f, g) = (a.of, b.of);
    match r.below(8) {
        0 => small(format!("(+ {s} {t})"), Box::new(move |w| f(w) + g(w))),
        1 => small(format!("(- {s} {t})"), Box::new(move |w| f(w) - g(w))),
        2 => small(format!("(* {s} {t})"), Box::new(move |w| f(w) * g(w))),
        3 => small(
            format!("(mod {s} 3)"),
            Box::new(move |w| f(w).rem_euclid(3)),
        ),
        4 => small(
            format!("(div {s} 2)"),
            Box::new(move |w| f(w).div_euclid(2)),
        ),
        5 => {
            let c = truth(r, depth - 1);
            small(
                format!("(ite {} {s} {t})", c.text),
                Box::new(move |w| if (c.of)(w) != 0 { f(w) } else { g(w) }),
            )
        }
        // The function keeps its arguments in range.
        6 => small(
            format!("(f (- (mod {s} 5) 2))"),
            Box::new(move |w| w.f[f(w).rem_euclid(5) as usize]),
        ),
        _ => small(
            format!("(select (store ((as const (Array Int Int)) {s}) x {t}) y)"),
            Box::new(move |w| if w.x == w.y { g(w) } else { f(w) }),
        ),
    }
}

fn truth(r: &mut Rng, depth: u32) -> Small {
    let small = |text: String, of: Box<dyn Fn(&World) -> i64>| Small { text, of };
    match r.below(if depth == 0 { 4 } else { 8 }) {
        0 => small("p".into(), Box::new(|w| i64::from(w.p))),
        1 => small("(bvult b #b10)".into(), Box::new(|w| i64::from(w.b < 2))),
        2 => small("(= c red)".into(), Box::new(|w| i64::from(w.c == 0))),
        3 => small(
            "(= (mk x c) (mk y green))".into(),
            Box::new(|w| i64::from(w.x == w.y && w.c == 1)),
        ),
        4 => {
            let a = truth(r, depth - 1);
            small(
                format!("(not {})", a.text),
                Box::new(move |w| 1 - (a.of)(w)),
            )
        }
        5 => {
            let (a, b) = (truth(r, depth - 1), truth(r, depth - 1));
            small(
                format!("(or {} {})", a.text, b.text),
                Box::new(move |w| (a.of)(w) | (b.of)(w)),
            )
        }
        6 => {
            let (a, b) = (number(r, depth - 1), number(r, depth - 1));
            small(
                format!("(<= {} {})", a.text, b.text),
                Box::new(move |w| i64::from((a.of)(w) <= (b.of)(w))),
            )
        }
        _ => {
            let (a, b) = (number(r, depth - 1), number(r, depth - 1));
            small(
                format!("(= {} {})", a.text, b.text),
                Box::new(move |w| i64::from((a.of)(w) == (b.of)(w))),
            )
        }
    }
}

#[test]
fn small_mixtures_agree_with_enumeration() {
    let mut r = Rng(0x59_0001);
    let mut seen = [0; 2];
    for round in 0..250 {
        let parts: Vec<Small> = (0..2 + r.below(3)).map(|_| truth(&mut r, 3)).collect();
        // One function for all assignments, or it would have to be enumerated too.
        let table = [0; 5].map(|_: i64| r.below(5) as i64 - 2);
        let mut script = String::from(
            "(set-logic ALL) (declare-const x Int) (declare-const y Int) (declare-const p Bool)
             (declare-const b (_ BitVec 2)) (declare-datatypes ((C 0) (P 0))
             (((red) (green) (blue)) ((mk (l Int) (r C))))) (declare-const c C)
             (declare-fun f (Int) Int) (assert (<= (- 2) x 2)) (assert (<= (- 2) y 2))",
        );
        for (i, v) in table.iter().enumerate() {
            let number = |k: i64| {
                if k < 0 {
                    format!("(- {})", -k)
                } else {
                    k.to_string()
                }
            };
            let _ = write!(
                script,
                "(assert (= (f {}) {}))",
                number(i as i64 - 2),
                number(*v)
            );
        }
        for s in &parts {
            let _ = write!(script, "(assert {})", s.text);
        }
        script += "(check-sat)";
        let mut possible = false;
        for k in 0..5 * 5 * 2 * 4 * 3 {
            let w = World {
                x: k % 5 - 2,
                y: k / 5 % 5 - 2,
                p: k / 25 % 2 == 1,
                b: k / 50 % 4,
                c: k / 200,
                f: table,
            };
            possible |= parts.iter().all(|s| (s.of)(&w) != 0);
        }
        let want = if possible { "sat" } else { "unsat" };
        assert_eq!(answers(&script), want, "round {round}: {script}");
        seen[usize::from(possible)] += 1;
    }
    assert!(seen.iter().all(|&n| n > 40), "{seen:?}");
}
