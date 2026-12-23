//! Boolean consequences used in branch-local real polynomial proofs.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn run(s: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    Ok(out)
}

#[test]
fn signed_boolean_aliases_with_a_mandatory_numeric_consequence() -> Result<(), Error> {
    // At x²=2 this cubic is x/1024, which cannot vanish.
    for (gate, assumption) in [
        ("(= g r)", "g"),
        ("(not (= r g))", "(not g)"),
        ("(distinct (not g) r)", "g"),
        ("(xor r (not g))", "g"),
        ("(not (xor (not r) g))", "(not g)"),
    ] {
        let out = run(&format!(
            "(set-logic QF_NRA)
            (declare-const x Real)(declare-const y Real)(declare-const g Bool)
            (define-fun r () Bool (= y (* (- 2) x)))
            (assert (= (+ 6 (* (- (/ 2047 1024)) x) (* (- 3) x x) (* x x x)) 0))
            (assert (= (* y y) 8))(assert (< x 0))(assert (> y 0))
            (assert {gate})
            (check-sat-assuming ({assumption}))"
        ))?;
        assert_eq!(out, "unsat\n", "{gate}");
    }
    Ok(())
}

#[test]
fn cyclic_aliases_and_sibling_guards_remain_local() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)
        (declare-const a Bool)(declare-const b Bool)(declare-const g Bool)
        (assert (=> a (= (* x x x) 2)))
        (assert (=> a (= (* y y) (+ (* 9 x x) x))))
        (assert (=> a (= b (= y (* 3 x)))))
        (assert (= g b))(assert (not (xor b g)))
        (check-sat-assuming (a g))
        (push 1)
        (assert (not a))(assert (= x 1))(assert (= y 0))
        (check-sat-assuming (g))
        (get-value ((= x 1) (= y 0) g (not a)))
        (pop 1)
        (check-sat-assuming (a g))")?;
    let lines: Vec<_> = out.lines().collect();
    assert_eq!(lines.len(), 4, "{out}");
    assert_eq!(lines[0], "unsat");
    assert_eq!(lines[1], "sat");
    assert_eq!(lines[2].matches(" true)").count(), 4, "{out}");
    assert_eq!(lines[3], "unsat");
    Ok(())
}

#[test]
fn zero_denominators_and_zero_alias_scales_do_not_imply_cancellation() -> Result<(), Error> {
    let out = run("(set-logic QF_NRA)
        (declare-const x Real)(declare-const y Real)(declare-const z Real)
        (declare-const g Bool)(declare-const h Bool)
        (assert (= x 2))(assert (= y 3))(assert (= z 0))
        (assert (= (* x x) 4))(assert (= (* z z) 0))
        (assert (= g (= y (+ 3 (* z x)))))
        (assert (= h (= (* (/ x z) z) x)))
        (assert (= (/ 2 0) 7))
        (check-sat-assuming (g (not h)))
        (get-value ((= (/ x z) 7) (= y 3) g (not h)))")?;
    assert!(out.starts_with("sat\n"), "{out}");
    assert_eq!(out.matches(" true)").count(), 4, "{out}");
    Ok(())
}

#[test]
fn resolving_a_guard_keeps_endpoint_sampling_available() -> Result<(), Error> {
    // x >= 1 settles the disequality. The product bounds still need
    // a sample beyond the small grid, e.g. p=2, a=y=1, b=1/2, x=20.
    let out = run("(set-logic QF_NRA)
        (declare-const p Real)(declare-const a Real)
        (declare-const x Real)(declare-const y Real)(declare-const b Real)
        (assert (> p 1))(assert (> y 0))(assert (> b 0))
        (assert (>= x 1))(assert (distinct x 0))
        (assert (< (* (- p (* 2 a)) x y) 1))
        (assert (>= (* x y (- p (* 2 b))) 20))
        (check-sat)
        (get-value ((< (* (- p (* 2 a)) x y) 1)
                    (>= (* x y (- p (* 2 b))) 20)))
        (check-sat-assuming ((= x 0)))
        (check-sat)")?;
    assert!(out.starts_with("sat\n"), "{out}");
    assert_eq!(out.matches(" true)").count(), 2, "{out}");
    assert!(out.ends_with("\nunsat\nsat\n"), "{out}");
    Ok(())
}
