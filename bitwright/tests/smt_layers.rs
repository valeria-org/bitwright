//! Independent finite choices coupled by linear bounds.
#![cfg(all(feature = "smtlib", feature = "prove"))]
use bitwright::{Context, Error, smtlib, solve::Config};

fn run(s: &str) -> Result<String, Error> {
    let mut out = String::new();
    smtlib::run(&mut Context::new(), s, &Config::default(), &mut out)?;
    Ok(out)
}

fn pairs() -> String {
    let mut text = String::from("(set-logic QF_LIA)");
    for i in 1..=4 {
        text += &format!(
            "(declare-const x{i} Int)(declare-const y{i} Int)
             (assert (or (= x{i} 0) (= x{i} 3)))
             (assert (= y{i} (- 5 x{i})))"
        );
    }
    text
}

#[test]
fn shared_bounds_keep_their_models_and_scopes() -> Result<(), Error> {
    let text = pairs()
        + "
        (assert (<= (+ x1 x2 x3 x4) 7))
        (assert (not (> (+ y1 y2 y3 y4) 14)))
        (check-sat)
        (get-value ((+ x1 x2 x3 x4) (+ y1 y2 y3 y4)))
        (push 1) (assert (<= (+ y1 y2 y3 y4) 13)) (check-sat)
        (pop 1) (check-sat-assuming ((= x1 0) (= x2 0)))
        (get-value (x1 y1 x2 y2 x3 y3 x4 y4))
        (check-sat-assuming ((= x1 0) (= x2 0) (= x3 0)))
        (check-sat)";
    assert_eq!(
        run(&text)?,
        "sat\n(((+ x1 x2 x3 x4) 6) ((+ y1 y2 y3 y4) 14))\nunsat\nsat\n((x1 0) (y1 5) (x2 0) (y2 5) (x3 3) (y3 2) (x4 3) (y4 2))\nunsat\nsat\n"
    );
    Ok(())
}

#[test]
fn signed_costs_and_reversed_strict_inequalities() -> Result<(), Error> {
    let text = pairs()
        + "
        (assert (> (+ x1 x2 x3 x4) 8))
        (assert (> (+ y1 y2 y3 y4) 10))
        (assert (< (+ x1 x2 x3 (- x4)) 4))
        (check-sat) (get-value (x4 y4))
        (push 1) (assert (not (< (+ y1 y2 y3 y4) 12))) (check-sat)
        (pop 1) (check-sat)";
    assert_eq!(run(&text)?, "sat\n((x4 3) (y4 2))\nunsat\nsat\n");
    Ok(())
}

#[test]
fn a_common_disjunct_cannot_be_chosen_separately_for_each_variable() -> Result<(), Error> {
    let mut text = String::from("(set-logic QF_LIA)");
    for i in 1..=4 {
        text += &format!(
            "(declare-const x{i} Int)(declare-const y{i} Int)
             (assert (or (and (= x{i} 0) (= y{i} 4)) (and (= x{i} 4) (= y{i} 0))))"
        );
    }
    text += "(assert (<= (+ x1 x2 x3 x4) 6))
          (assert (<= (+ y1 y2 y3 y4) 10))
          (check-sat)
          (reset-assertions)
          (check-sat)";
    assert_eq!(run(&text)?, "unsat\nsat\n");
    Ok(())
}

#[test]
fn unbounded_columns_and_uninterpreted_guards_are_never_guessed() -> Result<(), Error> {
    let text = pairs()
        + "
        (declare-const free Int) (declare-const b Bool)
        (assert (<= (+ x1 x2 x3 x4 free) (- 10000)))
        (assert (<= (+ y1 y2 y3 y4) 9))
        (assert (or b (<= x4 1)))
        (check-sat) (get-value (b x4 y4))
        (check-sat-assuming ((not b))) (check-sat)";
    assert_eq!(run(&text)?, "sat\n((b true) (x4 3) (y4 2))\nunsat\nsat\n");
    Ok(())
}

/// Exactly one machine is selected on each row. Arithmetic values on
/// the first row distinguish the selected machine from its peers.
fn machines() -> String {
    let mut text = String::from("(set-logic QF_LIA)");
    for i in 1..=3 {
        text += &format!("(declare-const load0_{i} Int)");
    }
    for j in 0..4 {
        for i in 1..=3 {
            text += &format!("(declare-const use{j}_{i} Bool)");
            if j == 0 {
                text += &format!(
                    "(assert (or (not use0_{i}) (= load0_{i} 3)))
                     (assert (or use0_{i} (= load0_{i} 1)))"
                );
            }
        }
        text += &format!("(assert (or use{j}_1 use{j}_2 use{j}_3))");
        for (i, k) in [(1, 2), (1, 3), (2, 3)] {
            text += &format!("(assert (or (not use{j}_{i}) (not use{j}_{k})))");
        }
    }
    text += "(assert (= (+ load0_1 load0_2 load0_3) 5))";
    text
}

#[test]
fn assumptions_and_pushed_clauses_can_distinguish_machines() -> Result<(), Error> {
    let text = machines()
        + "
        (check-sat)
        (check-sat-assuming (use0_3))
        (get-value (use0_1 use0_2 use0_3 load0_3))
        (push 1)
        (assert (not use0_1))
        (assert (> load0_3 load0_2))
        (check-sat)
        (get-value (load0_1 load0_2 load0_3))
        (check-sat-assuming (use0_2))
        (pop 1)
        (check-sat-assuming (use0_2))
        (check-sat)";
    assert_eq!(
        run(&text)?,
        "sat\nsat\n((use0_1 false) (use0_2 false) (use0_3 true) (load0_3 3))\nsat\n((load0_1 1) (load0_2 1) (load0_3 3))\nunsat\nsat\nsat\n"
    );
    Ok(())
}

#[test]
fn signed_swaps_and_incomplete_rows_preserve_feasibility() -> Result<(), Error> {
    let text = machines()
        + "
        (declare-const use4_2 Bool)(declare-const use4_3 Bool)
        (assert (or use4_2 use4_3))
        (assert (or (<= load0_1 load0_2) (>= load0_1 load0_2)))
        (assert (or (<= load0_2 load0_3) (>= load0_2 load0_3)))
        (assert (or (<= load0_1 load0_3) (>= load0_1 load0_3)))
        (check-sat)
        (push 1)
        (assert (distinct load0_1 3))
        (assert (distinct load0_2 3))
        (check-sat)
        (get-value (use0_3))
        (assert (distinct load0_3 3))
        (check-sat)
        (pop 1)
        (check-sat-assuming ((not use4_2) use4_3 use0_2))";
    assert_eq!(run(&text)?, "sat\nsat\n((use0_3 true))\nunsat\nsat\n");
    Ok(())
}
