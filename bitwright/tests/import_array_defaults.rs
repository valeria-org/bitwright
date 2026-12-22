#![cfg(all(feature = "smtlib", feature = "prove"))]

use bitwright::smtlib::import;
use bitwright::solve::{Config, Solver, Status};
use bitwright::{Context, Error};

fn check(script: &str, expected: Status) -> Result<(), Error> {
    let mut cx = Context::new();
    let input = import(&mut cx, script)?;
    let mut solver = Solver::new(Config::default());
    for predicate in input.assertions {
        solver.assert(&cx, predicate)?;
    }
    assert_eq!(solver.check(&mut cx)?, expected, "{script}");
    Ok(())
}

#[test]
fn a_disequality_witness_can_alias_the_only_write() -> Result<(), Error> {
    check(
        "(assert (= ((as const (Array (_ BitVec 2) (_ BitVec 1))) #b0)
                    (store ((as const (Array (_ BitVec 2) (_ BitVec 1))) #b1) #b01 #b0)))",
        Status::Unsat,
    )
}

#[test]
fn symbolic_stores_cover_a_small_domain_only_when_distinct() -> Result<(), Error> {
    let script = "(declare-const i (_ BitVec 1))
                  (declare-const j (_ BitVec 1))
                  (assert (= ((as const (Array (_ BitVec 1) (_ BitVec 1))) #b0)
                             (store (store ((as const (Array (_ BitVec 1) (_ BitVec 1))) #b1)
                                           i #b0)
                                    j #b0)))";
    check(&format!("{script}(assert (= i j))"), Status::Unsat)?;
    check(&format!("{script}(assert (distinct i j))"), Status::Sat)
}

#[test]
fn conditional_defaults_propagate_through_symbolic_arrays() -> Result<(), Error> {
    let script = "(define-sort A () (Array (_ BitVec 64) (_ BitVec 8)))
                  (declare-const a A)
                  (declare-const b A)
                  (declare-const i (_ BitVec 64))
                  (declare-const c Bool)
                  (assert (= a ((as const A) #x00)))
                  (assert (= a b))
                  (assert (= b (ite c (store ((as const A) #xff) i #x00)
                                      ((as const A) #x00))))";
    check(&format!("{script}(assert c)"), Status::Unsat)?;
    check(&format!("{script}(assert (not c))"), Status::Sat)
}
