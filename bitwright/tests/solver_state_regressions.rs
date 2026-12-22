#![cfg(feature = "prove")]

use bitwright::prove::{Incremental, IncrementalAnswer, Limits};
use bitwright::solve::{Solver, Status};
use bitwright::{Context, Error, Truth, UnOp, Width};

#[test]
fn smaller_query_after_gate_limit_can_refine_an_extension() -> Result<(), Error> {
    use bitwright::ext::{ExtOp, ExtSig, ExtTraits, Registry};
    use bitwright::{BitVec, ContextConfig, ParseOptions};

    struct Identity;
    impl ExtOp for Identity {
        fn name(&self) -> &str {
            "test.identity"
        }
        fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
            match args {
                [w] => Ok(ExtSig::new(&[("out", *w)])),
                _ => Err("expected one argument".into()),
            }
        }
        fn traits(&self) -> ExtTraits {
            ExtTraits::default().with_opaque(true)
        }
        fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
            out[0] = args[0];
        }
    }

    let registry = Registry::builder().register(Identity).unwrap().build();
    let mut cx = Context::with_registry(ContextConfig::default(), std::sync::Arc::new(registry));
    let p = cx.parse("@test.identity(x) != 0", &ParseOptions::width(Width::W8))?;
    let wide = cx.parse("udiv(u,v) == z", &ParseOptions::width(Width::new(128)?))?;
    let mut native = Incremental::new(1 << 22).with_question_nodes(300);
    let limits = Limits::conflicts(10_000);
    assert!(matches!(
        native.solve(&mut cx, &[p, wide], limits)?,
        IncrementalAnswer::Unknown(bitwright::prove::Unknown::TooLarge { .. })
    ));
    let IncrementalAnswer::Sat(model) = native.solve(&mut cx, &[p], limits)? else {
        panic!("the identity extension has a nonzero witness");
    };
    assert!(
        model
            .iter()
            .any(|(key, val)| *key == "x".into() && !val.is_zero())
    );
    Ok(())
}

#[test]
fn fresh_arena_cannot_reuse_an_old_conflict() -> Result<(), Error> {
    let mut cx = Context::new();
    let mut solver = Solver::default();
    let mut native = Incremental::new(1 << 16);
    let limits = Limits::conflicts(1000);
    let x = cx.symbol("x", Width::W1)?;
    let nx = cx.un(UnOp::Not, x)?;
    assert_eq!(solver.check_assuming(&mut cx, &[x, nx])?, Status::Unsat);
    assert!(matches!(
        native.solve(&mut cx, &[x, nx], limits)?,
        IncrementalAnswer::Unsat(_)
    ));

    cx.clear();
    let x = cx.symbol("x", Width::W1)?;
    let y = cx.symbol("y", Width::W1)?;
    let eq = cx.eq(x, y)?;
    assert_eq!(solver.check_assuming(&mut cx, &[x, y, eq])?, Status::Sat);
    assert!(matches!(
        native.solve(&mut cx, &[x, y], limits)?,
        IncrementalAnswer::Sat(_)
    ));
    Ok(())
}

#[test]
fn independent_models_can_disagree_on_array_cells() -> Result<(), Error> {
    let w = Width::new(2)?;
    let mut cx = Context::new();
    let mut s = Solver::default();
    let a = cx.array_symbol("A", w, w)?;
    let i = cx.symbol("i", w)?;
    let x = cx.symbol("x", w)?;
    let zero = cx.zero(w)?;
    let a0 = cx.array_select(a, zero)?;
    let ai = cx.array_select(a, i)?;
    let bound = cx.eq(x, a0)?;
    assert_eq!(s.is_determined_by(&mut cx, a0, &[])?, Truth::False);
    assert_eq!(s.is_determined_by(&mut cx, ai, &[i])?, Truth::False);
    assert_eq!(s.functional_def(&mut cx, ai, &[i])?, None);
    assert_eq!(
        s.is_determined_by_within(&mut cx, x, &[], &[bound], None)?,
        Truth::False
    );
    s.assert(&cx, bound)?;
    assert_eq!(s.is_determined_by(&mut cx, x, &[])?, Truth::False);
    // Supplied reads are valid inputs. Their free arrays cannot escape elsewhere.
    let sum = cx.add(ai, x)?;
    assert_eq!(s.is_determined_by(&mut cx, sum, &[ai, x])?, Truth::True);
    assert!(s.functional_def(&mut cx, sum, &[ai, x])?.is_some());
    Ok(())
}

#[test]
fn analysis_preserves_the_joint_witness() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::new(2)?;
    let a = cx.array_symbol("A", w, w)?;
    let x = cx.symbol("x", w)?;
    let zero = cx.zero(w)?;
    let cell = cx.array_select(a, zero)?;
    let eq = cx.eq(x, cell)?;
    for tighten in [true, false] {
        let mut s = Solver::default();
        s.assert(&cx, eq)?;
        assert_eq!(s.check(&mut cx)?, Status::Sat);
        if tighten {
            let range = s.tighten_facts(&mut cx, x)?.unwrap().urange();
            assert_eq!(
                (range.lo().to_u64(), range.hi().to_u64()),
                (Some(0), Some(3))
            );
        } else {
            assert_eq!(s.functional_def(&mut cx, x, &[x])?, Some(x));
        }
        assert_eq!(s.value(&mut cx, eq)?.unwrap().to_u64(), Some(1));
        assert_eq!(s.value(&mut cx, x)?, s.value(&mut cx, cell)?);
    }

    let mut s = Solver::default();
    let three = cx.constant_u64(w, 3)?;
    let fixed = cx.eq(cell, three)?;
    s.assert(&cx, fixed)?;
    assert_eq!(s.functional_def(&mut cx, cell, &[])?, Some(three));
    assert_eq!(s.value(&mut cx, fixed)?.unwrap().to_u64(), Some(1));
    Ok(())
}

#[test]
fn extending_a_model_rechecks_assumptions_and_keeps_original_core_indices() -> Result<(), Error> {
    use bitwright::solve::{CoreItem, DecidedBy};
    let mut cx = Context::new();
    let mut solver = Solver::default();
    let mut vars = Vec::new();
    // Insert between old keys, then replace more than one binding at once.
    for i in (0..32).rev() {
        let v = cx.symbol(i as u64, Width::W1)?;
        solver.assert(&cx, v)?;
        assert_eq!(solver.check(&mut cx)?, Status::Sat);
        vars.push(v);
    }
    let fresh = cx.symbol("fresh", Width::W1)?;
    let neg = cx.un(UnOp::Not, fresh)?;
    solver.push();
    solver.assert(&cx, fresh)?;
    assert_eq!(solver.check_assuming(&mut cx, &[neg])?, Status::Unsat);
    assert_eq!(
        solver.unsat_core(&mut cx)?.unwrap(),
        [CoreItem::Assertion(32), CoreItem::Assumption(0)]
    );
    solver.pop(1)?;
    assert_eq!(solver.check_assuming(&mut cx, &[neg])?, Status::Sat);
    assert_eq!(solver.check_assuming(&mut cx, &[fresh])?, Status::Sat);
    assert_eq!(solver.check(&mut cx)?, Status::Sat);
    assert_eq!(solver.decided_by(), Some(DecidedBy::LastModel));
    let model = solver.model().unwrap();
    assert!(model.windows(2).all(|m| m[0].0 < m[1].0));
    assert!(
        cx.eval(&vars, model.as_slice())?
            .iter()
            .all(|v| !v.is_zero())
    );
    let clash = cx.un(UnOp::Not, vars[7])?;
    assert_eq!(solver.check_assuming(&mut cx, &[clash])?, Status::Unsat);
    assert_eq!(
        solver.unsat_core(&mut cx)?.unwrap(),
        [CoreItem::Assertion(7), CoreItem::Assumption(0)]
    );
    Ok(())
}

#[test]
fn popping_and_replacing_the_tail_can_join_old_slices() -> Result<(), Error> {
    let mut cx = Context::new();
    let mut solver = Solver::default();
    let x = cx.symbol("x", Width::W1)?;
    let y = cx.symbol("y", Width::W1)?;
    let z = cx.symbol("z", Width::W1)?;
    let nx = cx.un(UnOp::Not, x)?;
    let nz = cx.un(UnOp::Not, z)?;
    solver.assert(&cx, x)?;
    solver.assert(&cx, nz)?;
    solver.push();
    solver.assert(&cx, y)?;
    assert_eq!(solver.check(&mut cx)?, Status::Sat);
    solver.pop(1)?;
    solver.push();
    let yz = cx.eq(y, z)?;
    solver.assert(&cx, yz)?;
    assert_eq!(solver.check(&mut cx)?, Status::Sat);
    assert!(solver.value(&mut cx, y)?.unwrap().is_zero());
    let xy = cx.eq(x, y)?;
    assert_eq!(solver.check_assuming(&mut cx, &[xy])?, Status::Unsat);
    solver.pop(1)?;
    solver.push();
    solver.assert(&cx, nx)?;
    assert_eq!(solver.check(&mut cx)?, Status::Unsat);
    solver.reset();
    solver.assert(&cx, nx)?;
    assert_eq!(solver.check(&mut cx)?, Status::Sat);
    Ok(())
}

#[test]
fn a_default_array_cell_still_connects_the_old_and_new_constraints() -> Result<(), Error> {
    let mut cx = Context::new();
    let mut solver = Solver::default();
    let a = cx.array_symbol("A", Width::W8, Width::W1)?;
    let zero = cx.zero(Width::W8)?;
    let read = cx.array_select(a, zero)?;
    let neg = cx.un(UnOp::Not, read)?;
    solver.assert(&cx, neg)?;
    assert_eq!(solver.check(&mut cx)?, Status::Sat);
    let i = cx.symbol("i", Width::W8)?;
    let at_zero = cx.eq(i, zero)?;
    let other = cx.array_select(a, i)?;
    assert_eq!(
        solver.check_assuming(&mut cx, &[at_zero, other])?,
        Status::Unsat
    );
    assert_eq!(solver.check_assuming(&mut cx, &[other])?, Status::Sat);
    assert!(solver.value(&mut cx, read)?.unwrap().is_zero());
    Ok(())
}
