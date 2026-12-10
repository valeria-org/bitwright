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
