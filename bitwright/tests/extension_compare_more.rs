//! Word comparisons across two sign/zero extensions, including differing input widths.

mod common;

use bitwright::engine::{Engine, Phase, Run, Strategy};
use bitwright::{BitVec, CmpOp, Context, Error, Expr, SymbolKey, View, Width};

fn compares() -> Engine {
    Engine::builder()
        .builtin()
        .strategy(Strategy::new("compare extensions", vec![Phase::Compares]))
        .build()
        .unwrap()
}

fn inputs(w: Width) -> Vec<BitVec> {
    if w.bits() <= 4 {
        return (0..1 << w.bits())
            .map(|x| BitVec::wrapping_from_u64(w, x))
            .collect();
    }
    vec![
        BitVec::zero(w),
        BitVec::one(w),
        BitVec::smin(w),
        BitVec::smax(w),
        BitVec::ones(w),
    ]
}

#[test]
fn opposite_extensions_of_one_word_need_only_the_sign() -> Result<(), Error> {
    let pass = compares();
    let standard = Engine::standard();
    for (bits, wide) in [(1, 2), (3, 5), (8, 32), (65, 128), (257, 512), (511, 512)] {
        let (w, u) = (Width::new(bits)?, Width::new(wide)?);
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        let s = cx.sext(x, u)?;
        let z = cx.zext(x, u)?;
        let sign = cx.extract(x, bits - 1, Width::W1)?;
        let clear = cx.not(sign)?;
        let mut roots = Vec::new();
        for (lhs, rhs) in [(s, z), (z, s)] {
            for op in CmpOp::ALL {
                let p = cx.cmp(op, lhs, rhs)?;
                let folded = pass.simplify(&mut cx, p)?;
                assert!(folded.relies_on.is_none());
                assert!(
                    folded.expr == sign
                        || folded.expr == clear
                        || cx.as_const(folded.expr)?.is_some()
                );
                let stock = standard.simplify(&mut cx, p)?.expr;
                assert_ne!(stock, p, "{}", cx.display(p));
                roots.extend([p, folded.expr, stock]);
            }
        }
        for value in inputs(w) {
            let env = [(SymbolKey::from("x"), value)];
            for triple in cx.eval(&roots, &env[..])?.as_chunks::<3>().0 {
                assert_eq!(triple[0], triple[1]);
                assert_eq!(triple[0], triple[2]);
            }
        }
    }
    Ok(())
}

fn extend(cx: &mut Context, x: Expr, u: Width, signed: bool) -> Result<Expr, Error> {
    if signed { cx.sext(x, u) } else { cx.zext(x, u) }
}

#[test]
fn retaining_a_wide_cast_can_prevent_an_otherwise_equal_cost_rewrite() -> Result<(), Error> {
    let engine = compares();
    let registry = common::registry();
    let opaque = registry.id(common::ExtKind::Mix.name()).unwrap();
    let mut cx = common::ext_context(&registry);
    let x = cx.symbol("x", Width::W8)?;
    let y = cx.symbol("y", Width::W8)?;
    let left = cx.sext(x, Width::W64)?;
    let right = cx.zext(y, Width::W64)?;
    let cmp = cx.cmp(CmpOp::Slt, left, right)?;
    let retained = cx.ext_output(opaque, 0, &[cmp])?;
    let together = cx.concat(cmp, retained)?;
    for pinned in [left, right, left] {
        let result = engine.run(&mut cx, &[cmp, pinned], Run::default())?;
        assert_eq!(result.roots[0].expr, cmp);
        assert_ne!(engine.simplify(&mut cx, cmp)?.expr, cmp);
        assert_eq!(engine.simplify(&mut cx, together)?.expr, together);
    }
    Ok(())
}

#[test]
fn preserve_both_orders_and_the_extra_zero_above_an_unsigned_input() -> Result<(), Error> {
    let engine = compares();
    for (a, b, wide) in [
        (1, 1, 2),
        (1, 3, 4),
        (3, 3, 8),
        (3, 4, 8),
        (4, 2, 8),
        (8, 16, 32),
        (127, 65, 128),
        (255, 257, 512),
        (511, 511, 512),
    ] {
        let (wa, wb, u) = (Width::new(a)?, Width::new(b)?, Width::new(wide)?);
        let mut cx = Context::new();
        let x = cx.symbol("x", wa)?;
        let y = cx.symbol("y", wb)?;
        let mut roots = Vec::new();
        for (sx, sy) in [(false, false), (true, true), (true, false), (false, true)] {
            let left = extend(&mut cx, x, u, sx)?;
            let right = extend(&mut cx, y, u, sy)?;
            let expected = match (sx, sy) {
                (true, false) => a.max(b + 1),
                (false, true) => (a + 1).max(b),
                _ => a.max(b),
            };
            for (lhs, rhs) in [(left, right), (right, left)] {
                for op in CmpOp::ALL {
                    let p = cx.cmp(op, lhs, rhs)?;
                    let result = engine.simplify(&mut cx, p)?;
                    let View::Cmp(_, l, r) = cx.view(result.expr)? else {
                        panic!("{} became {}", cx.display(p), cx.display(result.expr));
                    };
                    assert_eq!(cx.width(l)?.bits(), expected, "{}", cx.display(p));
                    assert_eq!(cx.width(r)?.bits(), expected);
                    assert!(result.relies_on.is_none());
                    roots.extend([p, result.expr]);
                }
            }
        }
        for vx in inputs(wa) {
            for vy in inputs(wb) {
                let env = [(SymbolKey::from("x"), vx), (SymbolKey::from("y"), vy)];
                let values = cx.eval(&roots, &env[..])?;
                for (pair, exprs) in values
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .zip(roots.as_chunks::<2>().0)
                {
                    assert_eq!(
                        pair[0],
                        pair[1],
                        "{} vs {} at {vx:?}, {vy:?}",
                        cx.display(exprs[0]),
                        cx.display(exprs[1])
                    );
                }
            }
        }
    }
    Ok(())
}
