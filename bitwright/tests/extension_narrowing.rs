//! Narrowing two extended operands using the casts pass alone.

use bitwright::BinOp::{AShr, LShr, SDiv, SRem, UDiv, URem};
use bitwright::engine::{Engine, Phase, Run, Strategy};
use bitwright::{Assumptions, BitVec, CmpOpExt, Context, Expr, SymbolKey, Width};

fn casts() -> Engine {
    Engine::builder()
        .builtin()
        .strategy(Strategy::new("casts", vec![Phase::Casts]))
        .build()
        .unwrap()
}

fn widths() -> impl Iterator<Item = (Width, Width)> {
    [(1, 2), (2, 9), (3, 4), (8, 64), (65, 130), (257, 512)]
        .into_iter()
        .map(|(w, u)| (Width::new(w).unwrap(), Width::new(u).unwrap()))
}

/// Evaluate all pairs at small widths, including large counts and zero divisors.
fn check_small(cx: &mut Context, w: Width, input: Expr, result: Expr, guard: Option<Expr>) {
    if w.bits() > 3 {
        return;
    }
    let roots = [input, result, guard.unwrap_or(input)];
    for x in 0..(1u64 << w.bits()) {
        for y in 0..(1u64 << w.bits()) {
            let env = [("x", x), ("y", y)]
                .map(|(k, v)| (SymbolKey::from(k), BitVec::wrapping_from_u64(w, v)));
            let values = cx.eval(&roots, &env[..]).unwrap();
            if guard.is_none() || !values[2].is_zero() {
                assert_eq!(
                    values[0],
                    values[1],
                    "{} at x={x}, y={y}",
                    cx.display(input)
                );
            }
        }
    }
}

#[test]
fn shifts_and_remainders_narrow_without_assumptions() {
    let engine = casts();
    for (w, u) in widths() {
        let mut cx = Context::new();
        let x = cx.symbol("x", w).unwrap();
        let y = cx.symbol("y", w).unwrap();
        let zx = cx.zext(x, u).unwrap();
        let zy = cx.zext(y, u).unwrap();
        let sx = cx.sext(x, u).unwrap();
        let sy = cx.sext(y, u).unwrap();
        let logical = cx.bin(LShr, x, y).unwrap();
        let arithmetic = cx.bin(AShr, x, y).unwrap();
        let unsigned_rem = cx.bin(URem, x, y).unwrap();
        let signed_rem = cx.bin(SRem, x, y).unwrap();
        let logical = cx.zext(logical, u).unwrap();
        let arithmetic = cx.sext(arithmetic, u).unwrap();
        for (op, a, b, expected) in [
            (LShr, zx, zy, logical),
            (LShr, zx, sy, logical),
            (AShr, zx, zy, logical),
            (AShr, zx, sy, logical),
            (AShr, sx, zy, arithmetic),
            (AShr, sx, sy, arithmetic),
            (SRem, zx, zy, cx.zext(unsigned_rem, u).unwrap()),
            (SRem, sx, sy, cx.sext(signed_rem, u).unwrap()),
        ] {
            let input = cx.bin(op, a, b).unwrap();
            let got = engine.simplify(&mut cx, input).unwrap();
            assert_eq!(
                got.expr,
                expected,
                "{} gave {}",
                cx.display(input),
                cx.display(got.expr)
            );
            assert!(got.relies_on.is_none());
            check_small(&mut cx, w, input, got.expr, None);
        }
    }
}

#[test]
fn mismatched_source_widths_and_unsupported_signs_stay_wide() {
    let engine = casts();
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W8).unwrap();
    let y = cx.symbol("y", Width::W8).unwrap();
    let count = cx.symbol("n", Width::W4).unwrap();
    let sx = cx.sext(x, Width::W16).unwrap();
    let sy = cx.sext(y, Width::W16).unwrap();
    let zx = cx.zext(x, Width::W16).unwrap();
    let zy = cx.zext(y, Width::W16).unwrap();
    let count = cx.zext(count, Width::W16).unwrap();
    for (op, a, b) in [
        (LShr, sx, zy),
        (SRem, zx, sy),
        (SRem, sx, zy),
        (AShr, sx, count),
        (SRem, zx, count),
    ] {
        let input = cx.bin(op, a, b).unwrap();
        assert_eq!(engine.simplify(&mut cx, input).unwrap().expr, input);
    }
}

#[test]
fn division_requires_and_retains_the_divisor_guard() {
    let engine = casts();
    for (w, u) in widths() {
        let mut cx = Context::new();
        let x = cx.symbol("x", w).unwrap();
        let y = cx.symbol("y", w).unwrap();
        let zx = cx.zext(x, u).unwrap();
        let zy = cx.zext(y, u).unwrap();
        let sx = cx.sext(x, u).unwrap();
        let sy = cx.sext(y, u).unwrap();
        let unsigned = cx.bin(UDiv, x, y).unwrap();
        let signed = cx.bin(SDiv, x, y).unwrap();
        let unsigned = cx.zext(unsigned, u).unwrap();
        let signed = cx.sext(signed, u).unwrap();
        let zero = cx.constant(&BitVec::zero(w)).unwrap();
        let ones = cx.constant(&BitVec::ones(w)).unwrap();
        let nonzero = cx.cmp(CmpOpExt::Ult, zero, y).unwrap();
        let not_minus_one = cx.cmp(CmpOpExt::Ne, y, ones).unwrap();
        for (input, guard, expected, excluded) in [
            (
                cx.bin(UDiv, zx, zy).unwrap(),
                nonzero,
                unsigned,
                BitVec::zero(w),
            ),
            (
                cx.bin(SDiv, zx, zy).unwrap(),
                nonzero,
                unsigned,
                BitVec::zero(w),
            ),
            (
                cx.bin(SDiv, sx, sy).unwrap(),
                not_minus_one,
                signed,
                BitVec::ones(w),
            ),
        ] {
            // The all-ones quotient at zero and the MIN / -1 overflow distinguish
            // full-width division from the tempting unconditional rewrite.
            let env = [
                (SymbolKey::from("x"), BitVec::smin(w)),
                (SymbolKey::from("y"), excluded),
            ];
            let values = cx.eval(&[input, expected], &env[..]).unwrap();
            assert_ne!(values[0], values[1], "{}", cx.display(input));
            assert_eq!(engine.simplify(&mut cx, input).unwrap().expr, input);

            let mut scope = Assumptions::new();
            let id = scope.assume_true(&mut cx, guard).unwrap();
            let got = engine
                .run(&mut cx, &[input], Run::default().with_assumptions(&scope))
                .unwrap()
                .roots[0];
            if w == Width::W1 && guard == not_minus_one {
                // Here the guard forces y = 0. For x = -1 the wide quotient is +1,
                // which a signed 1-bit result cannot represent.
                let env = [
                    (SymbolKey::from("x"), BitVec::ones(w)),
                    (SymbolKey::from("y"), BitVec::zero(w)),
                ];
                let values = cx.eval(&[input, expected], &env[..]).unwrap();
                assert_ne!(values[0], values[1]);
                assert_eq!(got.expr, input);
            } else {
                assert_eq!(
                    got.expr,
                    expected,
                    "{} gave {}",
                    cx.display(input),
                    cx.display(got.expr)
                );
                assert!(
                    got.relies_on.may_use(id),
                    "missing guard for {}",
                    cx.display(input)
                );
            }
            check_small(&mut cx, w, input, got.expr, Some(guard));
            assert_eq!(engine.simplify(&mut cx, input).unwrap().expr, input);
        }
    }
}
