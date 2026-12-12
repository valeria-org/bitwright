//! Factoring a single varying input out of two host projections.

use std::sync::Arc;

use bitwright::engine::{Engine, Phase, Run, Strategy};
use bitwright::ext::{ExtId, ExtOp, ExtSig, ExtTraits, Registry};
use bitwright::{Assumptions, BitVec, CmpOpExt, Context, ContextConfig, Error, SymbolKey, Width};

struct Combine(&'static str, ExtTraits);

impl ExtOp for Combine {
    fn name(&self) -> &str {
        self.0
    }

    fn traits(&self) -> ExtTraits {
        self.1
    }

    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        if args.iter().all(|w| matches!(w.bits(), 8 | 16 | 512)) {
            Ok(ExtSig::new(&[("lo", Width::W8), ("inverted", Width::W8)]))
        } else {
            Err("expected byte, word or wide inputs".into())
        }
    }

    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        let swap = self.1.commutative && matches!(args, [a, b, ..] if a.width() == b.width());
        let mut v = args[0].limbs()[0];
        for arg in &args[1..] {
            v = v
                .wrapping_mul(if swap { 1 } else { 3 })
                .wrapping_add(arg.limbs()[0]);
        }
        out[0] = BitVec::wrapping_from_u64(Width::W8, v);
        out[1] = BitVec::wrapping_from_u64(Width::W8, !v);
    }
}

fn fixture() -> (Context, [ExtId; 3]) {
    let traits = ExtTraits::default();
    let reg = Registry::builder()
        .register(Combine("combine", traits))
        .unwrap()
        .register(Combine("sum", traits.with_commutative(true)))
        .unwrap()
        .register(Combine("opaque", traits.with_opaque(true)))
        .unwrap()
        .build();
    let ids = ["combine", "sum", "opaque"].map(|name| reg.id(name).unwrap());
    (
        Context::with_registry(ContextConfig::default(), Arc::new(reg)),
        ids,
    )
}

fn engine(phases: Vec<Phase>) -> Engine {
    Engine::builder()
        .builtin()
        .strategy(Strategy::new("factor", phases))
        .build()
        .unwrap()
}

#[test]
fn factors_each_slot_preserving_the_projection_and_input_width() -> Result<(), Error> {
    let (mut cx, [op, _, _]) = fixture();
    let engine = engine(vec![Phase::Casts]);
    let t = cx.symbol("t", Width::W1)?;
    let k = cx.constant_u64(Width::W8, 7)?;
    let x = cx.symbol("x", Width::W512)?;
    let y = cx.symbol("y", Width::W512)?;
    let s = cx.select(t, x, y)?;
    for arity in 1..=3 {
        for slot in 0..arity {
            let mut args = [k; 3];
            let mut call = |v| {
                args[slot] = v;
                cx.ext_output(op, 1, &args[..arity])
            };
            let (a, b, expected) = (call(x)?, call(y)?, call(s)?);
            let root = cx.select(t, a, b)?;
            let got = engine.simplify(&mut cx, root)?;
            assert_eq!(got.expr, expected, "{}", cx.display(root));
            assert!(got.relies_on.is_none());
            for value in [false, true] {
                let env = [
                    (SymbolKey::from("t"), BitVec::from_bool(value)),
                    (SymbolKey::from("x"), BitVec::ones(Width::W512)),
                    (SymbolKey::from("y"), BitVec::zero(Width::W512)),
                ];
                let values = cx.eval(&[root, got.expr], &env[..])?;
                assert_eq!(values[0], values[1]);
            }
        }
    }
    Ok(())
}

#[test]
fn aligns_only_interchangeable_operands() -> Result<(), Error> {
    let (mut cx, [op, sum, opaque]) = fixture();
    let engine = engine(vec![Phase::Casts]);
    let t = cx.symbol("t", Width::W1)?;
    let k = cx.symbol("k", Width::W8)?;
    let x = cx.symbol("x", Width::W8)?;
    let y = cx.symbol("y", Width::W8)?;
    let w = cx.symbol("w", Width::W16)?;
    // Whichever symbol sorts in the middle, it changes sides in one pair.
    for (fixed, p, q) in [(k, x, y), (x, y, k), (y, k, x)] {
        let a = cx.ext_output(sum, 0, &[fixed, p])?;
        let b = cx.ext_output(sum, 0, &[q, fixed])?;
        let root = cx.select(t, a, b)?;
        let s = cx.select(t, p, q)?;
        let expected = cx.ext_output(sum, 0, &[fixed, s])?;
        assert_eq!(engine.simplify(&mut cx, root)?.expr, expected);
    }
    let a = cx.ext_output(op, 0, &[k, x])?;
    for (left, right) in [
        (a, cx.ext_output(op, 1, &[k, y])?),
        (a, cx.ext_output(sum, 0, &[k, y])?),
        (a, cx.ext_output(op, 0, &[k])?),
        (a, cx.ext_output(op, 0, &[k, w])?),
        (a, cx.ext_output(op, 0, &[y, k])?),
        (
            cx.ext_output(sum, 0, &[w, x])?,
            cx.ext_output(sum, 0, &[y, w])?,
        ),
        (
            cx.ext_output(opaque, 0, &[k, x])?,
            cx.ext_output(opaque, 0, &[k, y])?,
        ),
    ] {
        let root = cx.select(t, left, right)?;
        assert_eq!(
            engine.simplify(&mut cx, root)?.expr,
            root,
            "{}",
            cx.display(root)
        );
    }
    Ok(())
}

#[test]
fn shared_projections_are_rechecked_across_runs() -> Result<(), Error> {
    let (mut cx, [op, _, _]) = fixture();
    let engine = engine(vec![Phase::Casts]);
    let t = cx.symbol("t", Width::W1)?;
    let x = cx.symbol("x", Width::W8)?;
    let y = cx.symbol("y", Width::W8)?;
    let a = cx.ext_output(op, 0, &[x])?;
    let b = cx.ext_output(op, 0, &[y])?;
    let root = cx.select(t, a, b)?;
    let s = cx.select(t, x, y)?;
    let expected = cx.ext_output(op, 0, &[s])?;
    let reader = cx.ext_output(op, 1, &[b])?;
    for shared in [a, reader, b] {
        let out = engine.run(&mut cx, &[root, shared, s], Run::default())?;
        assert_eq!(out.roots[0].expr, root);
        assert_eq!(engine.simplify(&mut cx, root)?.expr, expected);
    }
    Ok(())
}

#[test]
fn an_opaque_reader_keeps_the_whole_select_alive() -> Result<(), Error> {
    let (mut cx, [op, _, opaque]) = fixture();
    let engine = engine(vec![Phase::Casts]);
    let t = cx.symbol("t", Width::W1)?;
    let x = cx.symbol("x", Width::W8)?;
    let y = cx.symbol("y", Width::W8)?;
    let a = cx.ext_output(op, 0, &[x])?;
    let b = cx.ext_output(op, 0, &[y])?;
    let root = cx.select(t, a, b)?;
    let pinned = cx.ext_output(opaque, 0, &[root])?;
    let joined = cx.concat(root, pinned)?;
    let ancestor = cx.not(root)?;
    let pinned_ancestor = cx.ext_output(opaque, 0, &[ancestor])?;
    let nested = cx.concat(ancestor, pinned_ancestor)?;
    // Test cold and again after the standalone rewrite has been accepted.
    for _ in 0..2 {
        for roots in [[root, pinned], [pinned, root]] {
            let out = engine.run(&mut cx, &roots, Run::default())?;
            assert_eq!([out.roots[0].expr, out.roots[1].expr], roots);
        }
        assert_eq!(engine.simplify(&mut cx, joined)?.expr, joined);
        assert_eq!(engine.simplify(&mut cx, nested)?.expr, nested);
        let got = engine.simplify(&mut cx, root)?.expr;
        let s = cx.select(t, x, y)?;
        assert_eq!(got, cx.ext_output(op, 0, &[s])?);
    }
    Ok(())
}

#[test]
fn a_fixed_argument_from_an_assumption_keeps_its_proof() -> Result<(), Error> {
    let (mut cx, [op, _, _]) = fixture();
    let engine = engine(vec![Phase::FactFold, Phase::Casts]);
    let t = cx.symbol("t", Width::W1)?;
    let k = cx.symbol("k", Width::W8)?;
    let x = cx.symbol("x", Width::W8)?;
    let y = cx.symbol("y", Width::W8)?;
    let three = cx.constant_u64(Width::W8, 3)?;
    let a = cx.ext_output(op, 0, &[k, x])?;
    let b = cx.ext_output(op, 0, &[three, y])?;
    let root = cx.select(t, a, b)?;
    let s = cx.select(t, x, y)?;
    let expected = cx.ext_output(op, 0, &[three, s])?;
    let guard = cx.cmp(CmpOpExt::Eq, k, three)?;
    let mut scope = Assumptions::new();
    let id = scope.assume_true(&mut cx, guard)?;
    let run = engine.run(&mut cx, &[root], Run::default().with_assumptions(&scope))?;
    assert_eq!(run.roots[0].expr, expected);
    assert!(run.roots[0].relies_on.may_use(id));
    assert_eq!(engine.simplify(&mut cx, root)?.expr, root);
    Ok(())
}

#[test]
fn a_host_and_native_expression_can_cancel_over_a_shared_selector() -> Result<(), Error> {
    let (mut cx, [op, _, opaque]) = fixture();
    let g = cx.symbol("g", Width::W1)?;
    let h = cx.symbol("h", Width::W1)?;
    let a = cx.constant_u64(Width::W8, 42)?;
    let b = cx.constant_u64(Width::W8, 231)?;
    let choice = cx.select(g, a, b)?;
    let other = cx.select(h, a, b)?;
    let native = cx.not(choice)?;
    let host = cx.ext_output(op, 1, &[choice])?;
    let hidden = cx.ext_output(opaque, 1, &[choice])?;
    let independent = cx.ext_output(op, 1, &[other])?;
    let zero = cx.zero(Width::W8)?;
    let diff = cx.sub(host, native)?;
    let unrelated = cx.sub(independent, native)?;
    let opaque_diff = cx.sub(hidden, native)?;
    for engine in [engine(vec![Phase::Linear]), Engine::standard()] {
        assert_eq!(engine.simplify(&mut cx, diff)?.expr, zero);
        assert_ne!(engine.simplify(&mut cx, unrelated)?.expr, zero);
        assert_ne!(engine.simplify(&mut cx, opaque_diff)?.expr, zero);
    }
    Ok(())
}

#[test]
fn factoring_can_expose_a_synchronized_constant_fold() -> Result<(), Error> {
    let (mut cx, [_, sum, _]) = fixture();
    let engine = engine(vec![Phase::Casts, Phase::FactFold]);
    let t = cx.symbol("t", Width::W1)?;
    let three = cx.constant_u64(Width::W8, 3)?;
    let four = cx.constant_u64(Width::W8, 4)?;
    let fixed = cx.select(t, three, four)?;
    let a = cx.ext_output(sum, 0, &[fixed, four])?;
    let b = cx.ext_output(sum, 0, &[fixed, three])?;
    let root = cx.select(t, a, b)?;
    let got = engine.run(&mut cx, &[root], Run::default())?;
    assert_eq!(got.roots[0].expr, cx.constant_u64(Width::W8, 7)?);
    assert_eq!(got.stats.cycles_cut, 0);
    Ok(())
}
