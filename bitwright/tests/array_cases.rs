use bitwright::{Assumptions, BinOp, Context, Error, Width, cases, engine::Engine};

#[test]
fn do_not_sample_an_array_constraint_for_a_scalar_cut() -> Result<(), Error> {
    let mut cx = Context::new();
    let y = cx.symbol("y", Width::W8)?;
    let x = cx.symbol("x", Width::W8)?;
    let array = cx.array_symbol("A", Width::W8, Width::W8)?;
    let read = cx.array_select(array, y)?;
    let zero = cx.zero(Width::W8)?;
    let guard = cx.eq(read, zero)?;
    let mut assumptions = Assumptions::new();
    assumptions.assume_true(&mut cx, guard)?;
    let three = cx.constant_u64(Width::W8, 3)?;
    let masked = cx.bin(BinOp::And, x, three)?;
    let scalar = cx.bin(BinOp::Add, masked, y)?;
    let ans = cases::decompose_simplified(
        &mut cx,
        &Engine::standard(),
        scalar,
        Some(&assumptions),
        &cases::Config::default(),
    )?;
    assert!(matches!(ans.cases,cases::Case::Leaf(e) if e==scalar));
    Ok(())
}

#[cfg(all(feature = "smtlib", feature = "prove"))]
#[test]
fn tight_limits_leave_array_cases_open_without_scalar_evaluation() -> Result<(), Error> {
    use bitwright::{smtlib, solve::Config};
    let text = "(set-logic QF_ABV)
        (declare-const A (Array (_ BitVec 2) (_ BitVec 2)))
        (declare-const p (_ BitVec 2)) (declare-const q (_ BitVec 2))
        (assert (and (distinct p q) (let ((T (store A p (bvnot (select A p)))))
            (distinct T (store T q (select A q))))))
        (check-sat)";
    let mut cfg = Config::default().with_quick(None);
    cfg.prove.max_conflicts = 3;
    for gates in [64, 1_000_000] {
        cfg.prove.max_nodes = gates;
        let mut out = String::new();
        smtlib::run(&mut Context::new(), text, &cfg, &mut out)?;
        assert!(matches!(out.trim(), "unknown" | "unsat"), "{out}");
    }
    Ok(())
}
