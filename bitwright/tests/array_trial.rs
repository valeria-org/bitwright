#![cfg(feature = "prove")]

use bitwright::{
    Context, Error, Width,
    solve::{Config, DecidedBy, Solver, Status},
};

#[test]
fn independent_arrays_can_witness_different_updates() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::W8;
    let a = cx.array_symbol("a", w, w)?;
    let b = cx.array_symbol("b", w, w)?;
    let base = cx.array_symbol("base", w, w)?;
    let at = cx.zero(w)?;
    let x = cx.array_select(a, at)?;
    let y = cx.array_select(b, at)?;
    let i = cx.symbol("i", w)?;
    let lhs = cx.array_store(base, i, x)?;
    let rhs = cx.array_store(base, i, y)?;
    let same = cx.array_eq(lhs, rhs)?;
    let different = cx.not(same)?;
    let mut solver = Solver::new(Config::default());
    solver.assert(&cx, different)?;
    assert_eq!(solver.check(&mut cx)?, Status::Sat);
    assert_eq!(solver.decided_by(), Some(DecidedBy::Congruence));
    assert_ne!(solver.value(&mut cx, x)?, solver.value(&mut cx, y)?);
    let constraint = cx.eq(x, y)?;
    solver.assert(&cx, constraint)?;
    assert_eq!(solver.check(&mut cx)?, Status::Unsat);
    Ok(())
}
