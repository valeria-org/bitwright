//! Synthesis of mixed, irregular packed arithmetic. Explicit extracts and
//! the packed replacement must agree even at carries and limb boundaries.
mod common;

use bitwright::engine::{Engine, Phase, Strategy};
use bitwright::{BinOp, BitVec, Context, Error, Expr, Width};
use common::{Canonical, Rng};

fn one_pass(phase: Phase) -> Engine {
    Engine::builder()
        .builtin()
        .strategy(Strategy::new("fields", vec![phase]))
        .build()
        .unwrap()
}

fn compare(cx: &mut Context, root: Expr, result: Expr, w: Width) {
    let reference = Canonical::new(cx, &[root, result]);
    let mut random = Rng(0xd38c_a1ad_f00d_17ac);
    for (x, y) in [
        (BitVec::zero(w), BitVec::ones(w)),
        (BitVec::ones(w), BitVec::one(w)),
        (BitVec::ones(w), BitVec::ones(w)),
    ]
    .into_iter()
    .chain((0..64).map(|_| (random.biased(w), random.biased(w))))
    {
        let v = reference.eval(&[("x".into(), x), ("y".into(), y)], &[]);
        assert_eq!(v[0], v[1]);
    }
}

#[test]
fn irregular_fields_can_change_operation_and_direction() -> Result<(), Error> {
    let pass = one_pass(Phase::Casts);
    for widths in [
        &[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 9][..],
        &[2, 4, 7, 9, 11, 13, 16, 3, 17, 18, 27, 2],
        &[63, 1, 1, 63, 2, 62, 1, 63, 2, 62, 1, 63, 2, 62, 1, 63],
    ] {
        let w = Width::new(widths.iter().sum())?;
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        let y = cx.symbol("y", w)?;
        for mode in 0..5 {
            let mut off = 0;
            let mut stack = None;
            for (i, &len) in widths.iter().enumerate() {
                let a = cx.extract(x, off, Width::new(len)?)?;
                let b = cx.extract(y, off, Width::new(len)?)?;
                let field = match mode {
                    0 => cx.bin(BinOp::Add, a, b)?,
                    1 => cx.bin(BinOp::Sub, a, b)?,
                    2 => {
                        if i % 2 == 0 {
                            a
                        } else {
                            b
                        }
                    }
                    3 if i % 5 == 3 => a,
                    3 if i % 5 == 4 => b,
                    _ => match i % 4 {
                        0 => cx.bin(BinOp::Add, a, b)?,
                        1 => cx.bin(BinOp::Sub, a, b)?,
                        2 => cx.bin(BinOp::Sub, b, a)?,
                        _ => cx.bin(BinOp::Xor, a, b)?,
                    },
                };
                stack = Some(if let Some(prev) = stack {
                    cx.concat(field, prev)?
                } else {
                    field
                });
                off += len;
            }
            let root = stack.unwrap();
            let out = pass.simplify(&mut cx, root)?.expr;
            assert!(
                cx.post_order(&[out])?.len() < cx.post_order(&[root])?.len(),
                "{w:?} mode {mode}: {}",
                cx.display(out)
            );
            compare(&mut cx, root, out, w);
            #[cfg(feature = "prove")]
            if w == Width::W64 {
                use bitwright::prove::{self, Config, Outcome};
                let cfg = Config::default().with_simplify(false);
                assert!(matches!(
                    prove::equal(&mut cx, root, out, &cfg)?,
                    Outcome::Proved(_)
                ));
            }
        }
    }
    Ok(())
}

#[test]
fn bit_interleaving_across_limbs_recovers_one_mux() -> Result<(), Error> {
    let pass = one_pass(Phase::Casts);
    let mut cx = Context::new();
    let w = Width::W128;
    let x = cx.symbol("x", w)?;
    let y = cx.symbol("y", w)?;
    let mut root = cx.bit(x, 0)?;
    for i in 1..w.bits() {
        let b = cx.bit(if i % 2 == 0 { x } else { y }, i)?;
        root = cx.concat(b, root)?;
    }
    let out = pass.simplify(&mut cx, root)?.expr;
    assert!(cx.post_order(&[out])?.len() <= 6, "{}", cx.display(out));
    compare(&mut cx, root, out, w);
    Ok(())
}

#[test]
fn sparse_masked_arithmetic_and_a_one_bit_leak() -> Result<(), Error> {
    let pass = one_pass(Phase::Bitwise);
    let mut cx = Context::new();
    let w = Width::W16;
    let x = cx.symbol("x", w)?;
    let y = cx.symbol("y", w)?;
    let mut results = Vec::new();
    for leak in [false, true] {
        let mut root = cx.zero(w)?;
        // Gap at bit 7. A single extra bit below the third field can
        // supply an incoming carry that a per-field sum would miss.
        for mask in [7, 0x78, 0x700, 0xf800] {
            let m = cx.constant(&BitVec::from_u64(w, mask)?)?;
            let mask = if mask == 0x700 && leak {
                mask | 0x80
            } else {
                mask
            };
            let c = cx.constant(&BitVec::from_u64(w, mask)?)?;
            let a = cx.bin(BinOp::And, x, c)?;
            let b = cx.bin(BinOp::And, y, c)?;
            let sum = cx.bin(BinOp::Add, a, b)?;
            let field = cx.bin(BinOp::And, sum, m)?;
            root = cx.bin(BinOp::Or, root, field)?;
        }
        let out = pass.simplify(&mut cx, root)?.expr;
        if !leak {
            assert!(
                cx.post_order(&[out])?.len() < cx.post_order(&[root])?.len(),
                "{}",
                cx.display(out)
            );
        }
        compare(&mut cx, root, out, w);
        results.extend([root, out]);
    }
    let val = BitVec::from_u64(w, 128)?;
    let env = [(bitwright::SymbolKey::from("x"), val), ("y".into(), val)];
    let v = cx.eval(&results, &env[..])?;
    assert_eq!(v[0], v[1]);
    assert_eq!(v[2], v[3]);
    assert_ne!(v[0], v[2]);
    Ok(())
}
