//! Carry vectors keep different masked offsets of one word correlated.
mod common;

use bitwright::engine::{Engine, Phase, Strategy};
use bitwright::{BitVec, Context, Error, ParseOptions, Width};
use common::Canonical;

fn compares() -> Engine {
    Engine::builder()
        .builtin()
        .strategy(Strategy::new("columns", vec![Phase::Compares]))
        .build()
        .unwrap()
}

#[test]
fn masked_offsets_share_an_input_but_not_their_carries() -> Result<(), Error> {
    let pass = compares();
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W8);
    let mut roots = Vec::new();
    for (a, b, c, d, e, m, f, g, expected) in [
        (161, 11, 101, 63, 44, 137, 137, 89, true),
        (5, 6, 222, 51, 106, 236, 102, 44, false),
        (173, 104, 46, 122, 19, 141, 33, 70, true),
        (87, 53, 87, 34, 188, 202, 153, 188, false),
    ] {
        for mask in [m, 255] {
            for other in ["x", "y"] {
                let src = format!(
                    "let a = ((x & {mask}) + {a}) & {b}; let b = (({other} & {mask}) + {c}) & {d}; extract<7,1>(((a * 3 - b + {e}) ^ {f}) + {g})"
                );
                let root = cx.parse(&src, &opts)?;
                let out = pass.simplify(&mut cx, root)?.expr;
                if mask == m && other == "x" {
                    assert_eq!(out, cx.bool(expected)?, "{src} -> {}", cx.display(out));
                }
                roots.extend([root, out]);
            }
        }
    }
    let reference = Canonical::new(&mut cx, &roots);
    for x in 0..=255 {
        for y in [0, 1, 7, 128, 255] {
            let inputs = [
                ("x".into(), BitVec::from_u64(Width::W8, x)?),
                ("y".into(), BitVec::from_u64(Width::W8, y)?),
            ];
            for pair in reference.eval(&inputs, &[]).as_chunks::<2>().0 {
                assert_eq!(pair[0], pair[1], "x={x}, y={y}");
            }
        }
    }
    Ok(())
}

#[test]
fn offset_bounds_keep_carries_at_the_limb_boundary() -> Result<(), Error> {
    let pass = compares();
    for width in [64, 128, 257, 512] {
        let w = Width::new(width)?;
        let mut cx = Context::new();
        let opts = ParseOptions::width(w);
        // Place the 8-bit problem in positions 56..63. The lower bits
        // are zero and high limbs cannot affect the observed bit.
        let root = cx.parse(
            "let a = x & 0x8900000000000000;
             let p = (a + 0xa100000000000000) & 0x0b00000000000000;
             let q = (a + 0x6500000000000000) & 0x3f00000000000000;
             extract<63,1>(((p * 3 - q + 0x2c00000000000000) ^ 0x8900000000000000) + 0x5900000000000000)",
            &opts,
        )?;
        let out = pass.simplify(&mut cx, root)?.expr;
        assert_eq!(out, cx.bool(true)?, "{width} bits -> {}", cx.display(out));
        // A whole-word XOR interval plus a bias can wrap back to a
        // matching endpoint even when the observed bit varies.
        let varying = cx.parse(
            "let p = (x + 1) & 0x8000000000000000;
             let q = (x + 3) & 7;
             extract<63,1>(((p * 3 + q + 0x8000000000000000) ^ 5) + 9)",
            &opts,
        )?;
        let result = pass.simplify(&mut cx, varying)?.expr;
        let reference = Canonical::new(&mut cx, &[root, out, varying, result]);
        let mut seen = [false; 2];
        for byte in 0..=255 {
            let inputs = [("x".into(), BitVec::from_u64(w, byte << 56)?)];
            let v = reference.eval(&inputs, &[]);
            assert_eq!(v[0], v[1]);
            assert_eq!(v[2], v[3]);
            seen[usize::from(v[2].bit(0))] = true;
        }
        assert_eq!(seen, [true, true]);
    }
    Ok(())
}

#[test]
fn shared_offset_bounds_respect_assumptions_and_vetoes() -> Result<(), Error> {
    use bitwright::engine::{Hooks, Run};
    use bitwright::{Assumptions, Expr};

    struct Veto;
    impl Hooks for Veto {
        fn fold_known(&self, _: &Context, _: Expr) -> bool {
            false
        }
    }

    let pass = compares();
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W8);
    let root = cx.parse(
        "let a = (x + 161) & 11; let b = (x + 101) & 63; extract<7,1>(((3*a - b + 44) ^ 137) + 89)",
        &opts,
    )?;
    let guard = cx.parse("x & 118 == 0", &opts)?;
    let mut facts = Assumptions::new();
    facts.assume_true(&mut cx, guard)?;
    let under = Run::default().with_assumptions(&facts);
    let answer = pass.run(&mut cx, &[root], under)?;
    assert_eq!(answer.roots[0].expr, cx.bool(true)?);
    assert!(!answer.roots[0].relies_on.is_none());
    let veto = Run::default().with_assumptions(&facts).with_hooks(&Veto);
    let answer = pass.run(&mut cx, &[root], veto)?;
    assert_eq!(answer.roots[0].expr, root);
    assert_eq!(pass.simplify(&mut cx, root)?.expr, root);
    Ok(())
}

#[test]
fn recover_a_single_varying_bit_only_when_both_halves_agree() -> Result<(), Error> {
    let pass = compares();
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W8);
    let mut roots = Vec::new();
    for (m, a, b, c, d, e, f, g, bit, invert) in [
        (98, 227, 180, 118, 152, 190, 212, 83, 5, true),
        (78, 224, 162, 143, 194, 22, 112, 19, 6, false),
    ] {
        for mask in [m, 255] {
            let src = format!(
                "let u = x & {mask}; let p = (u + {a}) & {b}; let q = (u + {c}) & {d}; extract<7,1>(((p * 3 - q + {e}) ^ {f}) + {g})"
            );
            let root = cx.parse(&src, &opts)?;
            let out = pass.simplify(&mut cx, root)?.expr;
            if mask == m {
                let x = cx.symbol("x", Width::W8)?;
                let reference = cx.bit(x, bit)?;
                let reference = if invert {
                    cx.not(reference)?
                } else {
                    reference
                };
                assert_eq!(out, reference, "{}", cx.display(out));
                roots.extend([root, reference]);
            }
            roots.extend([root, out]);
        }
    }
    let reference = Canonical::new(&mut cx, &roots);
    for x in 0..=255 {
        let values = reference.eval(&[("x".into(), BitVec::from_u64(Width::W8, x)?)], &[]);
        for pair in values.as_chunks::<2>().0 {
            assert_eq!(pair[0], pair[1], "x={x}");
        }
    }
    Ok(())
}
