//! SAT-only sampling on small nonlinear sections of real arithmetic.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn replay(names: &str, body: &str) -> Result<(), Error> {
    let body = body.split_whitespace().collect::<Vec<_>>().join(" ");
    let declarations: String = names
        .split_whitespace()
        .map(|name| format!("(declare-const {name} Real)"))
        .collect();
    let script = format!(
        "(set-logic QF_NRA){declarations}
        (assert (and {body}))(check-sat)(get-value ((and {body})))
        (check-sat-assuming ((not (and {body}))))(check-sat)(get-value ((and {body})))"
    );
    let mut out = String::new();
    smtlib::run(&mut Context::new(), &script, &Config::default(), &mut out)?;
    let lines = out.lines().collect::<Vec<_>>();
    assert_eq!(lines.len(), 5, "{out}");
    assert_eq!(lines[0], "sat", "{out}");
    assert!(lines[1].ends_with(" true))"), "{out}");
    assert_eq!(lines[2], "unsat", "{out}");
    assert_eq!(lines[3], "sat", "{out}");
    assert!(lines[4].ends_with(" true))"), "{out}");
    Ok(())
}

#[test]
fn lines_through_a_rational_point_leave_a_quadratic() -> Result<(), Error> {
    replay("x y", "(= (- (* x x x) (* y y y)) 1) (< 1 y x 2)")?;
    replay(
        "u v z",
        "(= (* u u u) (+ (* 3 z) (/ 27 8))) (= (* 3 z) (* v v v)) (< (/ 3 2) v u 3)",
    )
}

#[test]
fn shared_parameter_between_powers() -> Result<(), Error> {
    replay(
        "u v x y r s",
        "
        (= (* u u u) (* 2 x x)) (= (* v v v) (* 2 y y))
        (= (* r r r x) 2) (= (* s s s y) 2)
        (> u v) (> x 0) (> y 0) (< 0 r s)",
    )
}

#[test]
fn paired_square_roots_use_one_exact_field() -> Result<(), Error> {
    // At t = 11/13 the first and fourth lengths are rational.
    // The other two are rational multiples of sqrt(5).
    replay(
        "t a b c d",
        "
        (< (/ 84615 100000) t (/ 846155 1000000))
        (= (* a a) (+ t (/ 73 52)))
        (= (* b b) (- (/ 109 52) t))
        (= (* c c) (- (* 2 t) (/ 287 208)))
        (= (* d d) (- (/ 1165 208) (* 3 t)))
        (> a 0) (> b 0) (> c 0) (> d 0)",
    )
}

#[test]
fn assigning_zero_exposes_an_affine_alias() -> Result<(), Error> {
    replay(
        "x y z",
        "(= (+ (* z z) (* z x)) 0)
        (= (+ (* z y) x y) 1) (= (+ (* x x) (* y y)) 2)
        (> x 0) (< y 0)",
    )
}

#[test]
fn high_powers_in_thin_intervals() -> Result<(), Error> {
    for bounds in ["(< 1.100002 x 1.100003)", "(< (- 1.100003) x (- 1.100002))"] {
        replay("x", &format!("{bounds} (> (* x x x x x x x x x x) 0)"))?;
    }
    Ok(())
}

#[test]
fn nonrational_rotations_of_disjoint_circles() -> Result<(), Error> {
    let mut names = String::new();
    let mut body = String::new();
    for i in 0..6 {
        // The variables of adjacent circles need not use the same order.
        if i % 2 == 0 {
            names.push_str(&format!("x{i} y{i} "));
        } else {
            names.push_str(&format!("y{i} x{i} "));
        }
        body.push_str(&format!("(= (+ (* x{i} x{i}) (* y{i} y{i})) 4)"));
        for j in 0..i {
            body.push_str(&format!(
                "(>= (+
                (* (- x{i} x{j}) (- x{i} x{j}))
                (* (- y{i} y{j}) (- y{i} y{j}))) 4)"
            ));
        }
    }
    replay(&names, &body)
}
