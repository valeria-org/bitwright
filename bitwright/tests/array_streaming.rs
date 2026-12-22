#![cfg(feature = "prove")]

use bitwright::prove::{Incremental, IncrementalAnswer as Answer, Limits};
use bitwright::{BitVec, Context, Error, Expr, UnOp, Width};

fn check(
    circuit: &mut Incremental,
    cx: &mut Context,
    assertions: &[Expr],
    sat: bool,
) -> Result<(), Error> {
    match circuit.solve(cx, assertions, Limits::conflicts(10000))? {
        Answer::Sat(model) if sat => {
            let arrays = circuit.array_model().expect("active arrays");
            assert!(
                cx.eval_with_arrays(assertions, &model[..], arrays)?
                    .iter()
                    .all(|v| !v.is_zero())
            );
        }
        Answer::Unsat(_) if !sat => {}
        other => panic!("expected sat={sat}, got {other:?}"),
    }
    Ok(())
}

#[test]
fn shared_store_prefixes_keep_only_symbol_models() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::W16;
    let a = cx.array_symbol("a", w, Width::W8)?;
    let v = cx.constant_u64(Width::W8, 1)?;
    let mut stem = a;
    for i in 0..1024 {
        let k = cx.constant_u64(w, i)?;
        stem = cx.array_store(stem, k, v)?;
    }
    let mut different = Vec::new();
    for i in 1024..1088 {
        let k = cx.constant_u64(w, i)?;
        let fork = cx.array_store(stem, k, v)?;
        let same = cx.array_eq(fork, a)?;
        different.push(cx.un(UnOp::Not, same)?);
    }
    // A single cell distinguishes every fork. There is no need to allocate
    // witness variables (or a full concrete map for each intermediate store).
    let mut inc = Incremental::new(65);
    check(&mut inc, &mut cx, &different, true)?;
    assert_eq!(inc.array_model().unwrap().len(), 1);
    Ok(())
}

#[test]
fn different_defaults_need_an_unwritten_index() -> Result<(), Error> {
    let mut cx = Context::new();
    let zero = cx.bool(false)?;
    let one = cx.bool(true)?;
    let zeros = cx.array_const(Width::W1, zero)?;
    let ones = cx.array_const(Width::W1, one)?;
    let left = cx.array_store(zeros, zero, one)?;
    let right = cx.array_store(ones, one, zero)?;
    let eq = cx.array_eq(left, right)?;
    let ne = cx.un(UnOp::Not, eq)?;
    let mut inc = Incremental::new(128);
    check(&mut inc, &mut cx, &[ne], false)?;
    check(&mut inc, &mut cx, &[eq], true)?;
    let eq = cx.array_eq(left, ones)?;
    let ne = cx.un(UnOp::Not, eq)?;
    let mut inc = Incremental::new(2);
    check(&mut inc, &mut cx, &[ne], true)?;
    check(&mut inc, &mut cx, &[eq], false)?;
    Ok(())
}

#[test]
fn overlapping_stores_do_not_cover_the_domain() -> Result<(), Error> {
    let mut cx = Context::new();
    let zero = cx.constant_u64(Width::W8, 0)?;
    let one = cx.constant_u64(Width::W8, 1)?;
    let x = cx.symbol("x", Width::W1)?;
    let y = cx.symbol("y", Width::W1)?;
    let low = cx.array_const(Width::W1, zero)?;
    let high = cx.array_const(Width::W1, one)?;
    let a = cx.array_store(low, x, one)?;
    let b = cx.array_store(high, y, zero)?;
    let eq = cx.array_eq(a, b)?;
    let ne = cx.un(UnOp::Not, eq)?;
    let nx = cx.un(UnOp::Not, x)?;
    let ny = cx.un(UnOp::Not, y)?;
    let mut inc = Incremental::new(256);
    for (i, ix) in [nx, x].into_iter().enumerate() {
        for (j, iy) in [ny, y].into_iter().enumerate() {
            check(&mut inc, &mut cx, &[ix, iy, eq], i != j)?;
            check(&mut inc, &mut cx, &[ix, iy, ne], i == j)?;
        }
    }
    Ok(())
}

#[test]
fn chosen_branch_and_joined_symbols_preserve_overrides() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::W8;
    let a = cx.array_symbol("a", w, w)?;
    let b = cx.array_symbol("b", w, w)?;
    let cond = cx.symbol("cond", Width::W1)?;
    let nc = cx.un(UnOp::Not, cond)?;
    let key = cx.constant_u64(w, 10)?;
    let v = cx.constant_u64(w, 27)?;
    let d = cx.constant_u64(w, 42)?;
    let base = cx.array_const(w, d)?;
    let updated = cx.array_store(b, key, v)?;
    let choice = cx.array_ite(cond, updated, b)?;
    let b_base = cx.array_eq(b, base)?;
    let a_choice = cx.array_eq(a, choice)?;
    let same = cx.array_eq(a, b)?;
    let diff = cx.un(UnOp::Not, same)?;
    let mut inc = Incremental::new(1024);
    check(&mut inc, &mut cx, &[a_choice, b_base, cond, diff], true)?;
    let arrays = inc.array_model().unwrap();
    let a_model = &arrays[0].1;
    assert_eq!(a_model.default, BitVec::wrapping_from_u64(w, 42));
    assert_eq!(
        a_model.get(&BitVec::wrapping_from_u64(w, 10)),
        BitVec::wrapping_from_u64(w, 27)
    );
    check(&mut inc, &mut cx, &[a_choice, b_base, nc, diff], false)?;
    check(&mut inc, &mut cx, &[a_choice, b_base, nc, same], true)?;
    check(&mut inc, &mut cx, &[a_choice, b_base, cond, same], false)?;
    Ok(())
}
