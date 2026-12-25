//! SMT-LIB's `=` on floats, where all NaNs are one value: over every pair of encodings, however
//! a float comes about, and in every polarity.
#![cfg(all(feature = "smtlib", feature = "prove"))]

use std::fmt::Write as _;

use bitwright::solve::{Config, Solver, Status};
use bitwright::{
    BitVec, CmpOpExt, Context, ContextConfig, Expr, FnEnv, KnownBits, SymbolKey, Width, smtlib,
};

fn run(script: &str) -> String {
    let mut out = String::new();
    let config = Config::default();
    let result = smtlib::run(&mut Context::new(), script, &config, &mut out).unwrap();
    assert_eq!(result.errors, 0, "{out}");
    out
}

/// A format of four bits: two of exponent, one of fraction. Three has every exponent bit set,
/// and with the fraction it is a NaN, of either sign.
fn is_nan(x: u32) -> bool {
    x & 7 == 7
}

/// Floats `x` and `y` with the encodings `a` and `b`, up to which NaN they are, and terms with
/// the same values: a word read as a float, one or the other, an array element, an operation.
const FLOATS: &str = "
    (define-sort F () (_ FloatingPoint 2 2))
    (declare-const a (_ BitVec 4)) (declare-const b (_ BitVec 4)) (declare-const c Bool)
    (declare-const x F) (declare-const y F)
    (declare-const M (Array (_ BitVec 1) F))
    (declare-fun f (F) F) (declare-fun g (F) (_ BitVec 4)) (declare-fun h ((_ BitVec 4)) F)
    (define-fun p () F ((_ to_fp 2 2) a)) (define-fun q () F ((_ to_fp 2 2) b))
    (assert (= x p)) (assert (= q y)) (assert (= (h #b1111) (_ NaN 2 2)))
    (define-fun ite1 () F (ite c x p)) (define-fun ite2 () F (ite c q y))
    (define-fun read () F (select (store M #b0 p) #b0))
    (define-fun parts () F (fp ((_ extract 3 3) b) ((_ extract 2 1) b) ((_ extract 0 0) b)))";

#[test]
fn equality_is_that_of_values_for_every_pair_of_encodings() {
    // Each is `x = y`.
    let atoms = [
        "(= x y)",
        "(= p q)",
        "(= x q)",
        "(= ite1 ite2)",
        "(= read y)",
        "(= x parts)",
        "(= (fp.neg x) (fp.neg q))",
        "(= (store M #b1 x) (store M #b1 q))",
        "(= (fp.max x x) (fp.min y y))",
        "(= x q (ite c y parts))",
        "(= (ite (fp.isNaN x) (h #b1111) x) q)",
        "(= (ite c x (fp.neg (fp.neg p))) y)",
        "(= (ite c x p) (fp.max y y))",
        "(not (distinct x y))",
        "(not (distinct (fp.neg p) (fp.neg y)))",
    ];
    // These follow from it.
    let consequences = [
        "(= (f x) (f y))",
        "(= (g p) (g y))",
        "(= (f read) (f parts))",
    ];
    let mut script = FLOATS.to_string();
    let mut want = Vec::new();
    for a in 0..16 {
        for b in 0..16 {
            let same = a == b || is_nan(a) && is_nan(b);
            writeln!(
                script,
                "(push 1)(assert (= a #b{a:04b}))(assert (= b #b{b:04b}))"
            )
            .unwrap();
            for atom in atoms {
                writeln!(script, "(push 1)(assert {atom})(check-sat)(pop 1)").unwrap();
                writeln!(script, "(push 1)(assert (not {atom}))(check-sat)(pop 1)").unwrap();
                want.extend([(same, a, b, atom), (!same, a, b, atom)]);
            }
            for atom in consequences {
                writeln!(script, "(push 1)(assert (not {atom}))(check-sat)(pop 1)").unwrap();
                want.push((!same, a, b, atom));
            }
            writeln!(script, "(pop 1)").unwrap();
        }
    }
    let out = run(&script);
    let answers: Vec<&str> = out.lines().collect();
    assert_eq!(answers.len(), want.len());
    for (k, (answer, (sat, a, b, atom))) in answers.iter().zip(want).enumerate() {
        let want = if sat { "sat" } else { "unsat" };
        assert_eq!(*answer, want, "{k}: a = {a:04b}, b = {b:04b}, {atom}");
    }
}

#[test]
fn two_nans_never_differ() {
    let nans = "(declare-const x Float16) (declare-const y Float16)
        (declare-const w (_ BitVec 16)) (declare-fun f (Float16) Float16)
        (assert (fp.isNaN x)) (assert (fp.isNaN y)) (assert (fp.isNaN ((_ to_fp 5 11) w)))";
    for different in [
        "(distinct x y)",
        "(not (= x y))",
        "(distinct x (fp.neg y))",
        "(distinct ((_ to_fp 5 11) w) x)",
        "(distinct (f x) (f ((_ to_fp 5 11) w)))",
        "(distinct (fp.add RNE x x) y)",
        "(xor (= x y) (= y y))",
    ] {
        let script = format!("{nans}(assert {different})");
        assert_eq!(
            run(&format!("{script}(check-sat)")),
            "unsat\n",
            "{different}"
        );
        // The same as an import, whose assertions are all there is.
        let mut cx = Context::new();
        let input = smtlib::import(&mut cx, &script).unwrap();
        let mut solver = Solver::new(Config::default());
        for e in input.assertions {
            solver.assert(&cx, e).unwrap();
        }
        assert_eq!(solver.check(&mut cx).unwrap(), Status::Unsat, "{different}");
    }
}

/// What is said of a declared float holds as long as the declaration does.
#[test]
fn a_declared_nan_stays_one_value_through_scopes_and_resets() {
    let differ = "(assert (fp.isNaN x))(assert (fp.isNaN y))(assert (distinct x y))(check-sat)";
    let script = format!(
        "(declare-const x Float16)
         (push 1)(declare-const y Float16){differ}(pop 1)
         (push 1)(declare-const y Float16){differ}(pop 1)
         (declare-const y Float16)(push 1){differ}(pop 1)
         (reset-assertions){differ}
         (reset-assertions)(assert (= x (_ NaN 5 11)))(check-sat)(get-value (x (= x y)))
         (check-sat-assuming ((fp.isNaN y) (not (= x y))))
         (check-sat-assuming ((fp.isNaN y)))(get-value ((= x y)))
         (reset)
         (declare-const y (_ BitVec 16))(declare-const x Float16)
         (assert (fp.isNaN ((_ to_fp 5 11) y)))(assert (distinct y #x7e00))(check-sat)
         (assert (= x ((_ to_fp 5 11) y)))(check-sat)(assert (not (fp.isNaN x)))(check-sat)"
    );
    let out = run(&script);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(
        lines[..5],
        ["unsat", "unsat", "unsat", "unsat", "sat"],
        "{out}"
    );
    assert!(lines[5].contains("#b11111 #b1000000000"), "{out}");
    assert_eq!(lines[6..8], ["unsat", "sat"], "{out}");
    assert!(lines[8].contains("true"), "{out}");
    assert_eq!(lines[9..], ["sat", "sat", "unsat"], "{out}");
}

/// What no one wrote is not in a core.
#[test]
fn a_core_names_only_assertions() {
    let out = run("(set-option :produce-unsat-cores true)
         (declare-const x Float16) (declare-const y Float16)
         (assert (! (fp.isNaN x) :named first)) (assert (! (fp.isNaN y) :named second))
         (assert (! (distinct x y) :named third)) (check-sat) (get-unsat-core)");
    let core = out.strip_prefix("unsat\n").expect("a core").trim();
    let mut names: Vec<&str> = core.trim_matches(['(', ')']).split_whitespace().collect();
    names.sort_unstable();
    assert_eq!(names, ["first", "second", "third"]);
}

/// A float defined by a choice or by another float is still one to the numerical proofs, at
/// any number of steps of a bisection.
#[test]
fn bisection_steps_are_proved_numerically() {
    let c = |v: &str| format!("((_ to_fp 11 53) RNE {v})");
    let mid = |l: &str, h: &str| format!("(fp.mul RNE {} (fp.add RNE {l} {h}))", c("0.5"));
    for steps in [2, 5, 12] {
        for aliased in [false, true] {
            let mut script = String::from("(declare-const l0 Float64)(declare-const h0 Float64)");
            let (mut l, mut h) = (String::from("l0"), String::from("h0"));
            if aliased {
                script += "(declare-const x Float64)(declare-const y Float64)
                    (assert (= l0 x))(assert (= h0 y))";
                (l, h) = (String::from("x"), String::from("y"));
            }
            for (low, x, high) in [("0.1", &l, "1.0"), ("1.0", &h, "2.0")] {
                write!(
                    script,
                    "(assert (fp.leq {} {x}))(assert (fp.leq {x} {}))",
                    c(low),
                    c(high)
                )
                .unwrap();
            }
            (l, h) = (String::from("l0"), String::from("h0"));
            for i in 1..=steps {
                let m = mid(&l, &h);
                if i == steps {
                    // (The last step is in the question itself.)
                    script += &format!("(declare-const c{i} Bool)");
                    let low = format!("(ite c{i} {m} {l})");
                    (l, h) = (low, format!("(ite c{i} {h} {m})"));
                    break;
                }
                write!(
                    script,
                    "(declare-const c{i} Bool)
                     (declare-const l{i} Float64)(assert (= l{i} (ite c{i} {m} {l})))
                     (declare-const h{i} Float64)(assert (= h{i} (ite c{i} {h} {m})))"
                )
                .unwrap();
                (l, h) = (format!("l{i}"), format!("h{i}"));
            }
            write!(
                script,
                "(assert (not (fp.leq {l} {h})))(check-sat)(get-info :decided-by)"
            )
            .unwrap();
            let out = run(&script);
            assert_eq!(
                out, "unsat\n(:decided-by \"Roundoff\")\n",
                "{steps} {aliased}"
            );
        }
    }
}

/// Assertions a numerical proof is not shown are not what its core counts.
#[test]
fn a_numerical_core_names_what_was_used() {
    let c = |v: &str| format!("((_ to_fp 11 53) RNE {v})");
    let product = "(fp.mul RNE x y)";
    let script = format!(
        "(set-option :produce-unsat-cores true)
         (declare-const x Float64)(declare-const y Float64)(declare-const z Float64)
         (assert (! (= z (fp.div RNE {product} (fp.add RNE {product} {}))) :named def))
         (assert (! (fp.leq {} x) :named x1))(assert (! (fp.leq x {}) :named x2))
         (assert (! (fp.leq {} y) :named y1))(assert (! (fp.leq y {}) :named y2))
         (assert (! (fp.gt z {}) :named goal))
         (check-sat)(get-info :decided-by)(get-unsat-core)",
        c("1.0"),
        c("1.0"),
        c("10.0"),
        c("1.0"),
        c("10.0"),
        c("101.5"),
    );
    let out = run(&script);
    let core = out
        .strip_prefix("unsat\n(:decided-by \"Roundoff\")\n")
        .expect(&out);
    let mut names: Vec<&str> = (core.trim().trim_matches(['(', ')']))
        .split_whitespace()
        .collect();
    names.sort_unstable();
    // Without any of these there is a model. The upper bounds are not needed, but whether that
    // is seen is up to a short search.
    names.retain(|n| !["x2", "y2"].contains(n));
    assert_eq!(names, ["def", "goal", "x1", "y1"], "{out}");
}

/// Bits the caller has declared of a symbol may be those of another NaN.
#[test]
fn a_declared_nan_payload_is_kept() {
    let w = Width::W16;
    let v = |x: u64| BitVec::from_u64(w, x).unwrap();
    for (zero, one) in [(0, 1), (!0x7e01 & 0xffff, 0x7e01)] {
        let mut cx = Context::new();
        let x = cx.symbol("x", w).unwrap();
        cx.declare_known(x, KnownBits::new(v(zero), v(one)).unwrap())
            .unwrap();
        let mut out = String::new();
        let script = "(declare-const x Float16)(declare-const y Float16)(check-sat)
            (assert (= x y))(check-sat)(assert (fp.isNaN x))(check-sat)
            (assert (= x (fp.add RNE y y)))(check-sat)
            (assert (not (= y (fp.add RNE x x))))(check-sat)";
        smtlib::run(&mut cx, script, &Config::default(), &mut out).unwrap();
        assert_eq!(out, "sat\nsat\nsat\nsat\nunsat\n", "{one:x}");
    }
}

/// What an import defines means what the script says without the import's assertions, and a
/// declaration asserts nothing.
#[test]
fn an_imported_equality_stands_by_itself() {
    let script = "(declare-const x Float16)(declare-const y Float16)
        (declare-const z (_ FloatingPoint 8 8))
        (define-fun e () Bool (= x y)) (define-fun d () Bool (distinct x y))
        (define-fun s () Bool (= x (fp.add RNE y y)))
        (declare-const c (_ BitVec 16))
        (assert (ite (fp.isNaN (fp.add RNE z z)) (= c #x7fc0)
            (= ((_ to_fp 8 8) c) (fp.add RNE z z))))
        (define-fun o () Bool (= ((_ to_fp 5 11) c) (fp.add RNE x x)))";
    let mut cx = Context::new();
    let input = smtlib::import(&mut cx, script).unwrap();
    assert!(input.assertions.is_empty());
    // (`c` is the bits of a result, whose NaN is not the canonical one of the format `o` reads.)
    let env = FnEnv(|k: &SymbolKey, _| {
        let bits = match k.to_string().as_str() {
            "x" => 0x7e01,
            "y" => 0xfe00,
            _ => 0x7fc1,
        };
        BitVec::from_u64(Width::W16, bits).ok()
    });
    let es: Vec<Expr> = (["e", "d", "s", "o"].iter())
        .map(|name| input.definition(name).unwrap())
        .collect();
    let got = cx.eval(&es, &env).unwrap();
    let bits: Vec<bool> = got.iter().map(|v| !v.is_zero()).collect();
    assert_eq!(bits, [true, false, true, true]);
}

/// A command that runs out of expressions while it reads an equality leaves nothing behind that
/// a later one relies on: two constants that are both NaN are one value whenever it is read.
#[test]
fn an_equality_refused_for_space_marks_no_float() {
    let nans = "(declare-const x Float16) (declare-const y Float16)
        (assert (fp.isNaN x)) (assert (fp.isNaN y))";
    let ask = "(assert (not (= x y)))";
    let script = format!("{nans} {ask} {ask} {ask} (check-sat)");
    let mut answers = [0; 4];
    for nodes in 1..40 {
        let limited = |script: &str| {
            let config = ContextConfig::default().with_max_nodes(nodes);
            let mut cx = Context::with_config(config);
            let x = cx.symbol("x", Width::W16).ok()?;
            let y = cx.symbol("y", Width::W16).ok()?;
            // (Then the assertion itself always has room, and the fact about the floats may not.)
            cx.cmp(CmpOpExt::Ne, x, y).ok()?;
            let mut out = String::new();
            let run = smtlib::run(&mut cx, script, &Config::default(), &mut out).ok()?;
            Some((run.errors as usize, out))
        };
        if limited(nans).is_none_or(|(errors, _)| errors > 0) {
            continue;
        }
        let (refused, out) = limited(&script).unwrap();
        if refused < 3 {
            assert!(!out.lines().any(|l| l == "sat"), "{nodes} nodes: {out}");
        }
        answers[refused.min(3)] += 1;
    }
    assert!(
        answers[0] > 0 && answers[1..].iter().any(|&n| n > 0),
        "{answers:?}"
    );
}
