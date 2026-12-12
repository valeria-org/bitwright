//! Cross-check packed arithmetic against independent per-lane operations.
mod common;

use bitwright::engine::{Engine, Phase, Strategy};
use bitwright::{BinOp, BitVec, Context, Error, SymbolKey, Width};
use common::{Canonical, Rng};

fn casts() -> Engine {
    Engine::builder()
        .builtin()
        .strategy(Strategy::new("lanes", vec![Phase::Casts]))
        .build()
        .unwrap()
}

fn periodic(w: Width, first: u16, step: u16) -> BitVec {
    let mut limbs = [0; 8];
    for bit in (first..w.bits()).step_by(step.into()) {
        limbs[usize::from(bit / 64)] |= 1u64 << (bit % 64);
    }
    BitVec::wrapping_from_limbs(w, &limbs)
}

#[test]
fn masked_add_and_subtract_read_one_lane() -> Result<(), Error> {
    let engine = casts();
    let mut rng = Rng(0xb1a5_07ab_3147);
    for (bits, lane) in [
        (32, 8),
        (64, 8),
        (64, 16),
        (128, 32),
        (130, 13),
        (255, 85),
        (512, 128),
    ] {
        let w = Width::new(bits)?;
        let l = Width::new(lane)?;
        for sub in [false, true] {
            let mut cx = Context::new();
            let x = cx.symbol("x", w)?;
            let y = cx.symbol("y", w)?;
            let hi = cx.constant(&periodic(w, lane - 1, lane))?;
            let lo = cx.not(hi)?;
            let a = if sub {
                cx.bin(BinOp::Or, x, hi)?
            } else {
                cx.bin(BinOp::And, x, lo)?
            };
            let b = cx.bin(BinOp::And, y, lo)?;
            let op = if sub { BinOp::Sub } else { BinOp::Add };
            let t = cx.bin(op, a, b)?;
            let xy = cx.bin(BinOp::Xor, x, y)?;
            let xy = if sub { cx.not(xy)? } else { xy };
            let fix = cx.bin(BinOp::And, xy, hi)?;
            let full = cx.bin(BinOp::Xor, t, fix)?;
            let mut roots = vec![];
            for off in (0..bits).step_by(lane.into()) {
                let piece = cx.extract(full, off, l)?;
                let reduced = engine.simplify(&mut cx, piece)?.expr;
                let lhs = cx.extract(x, off, l)?;
                let rhs = cx.extract(y, off, l)?;
                let expected = cx.bin(op, lhs, rhs)?;
                assert_eq!(
                    reduced,
                    expected,
                    "{op:?} {off} at {bits} -> {}",
                    cx.display(reduced)
                );
                roots.extend([piece, reduced]);
            }
            let reference = Canonical::new(&mut cx, &roots);
            for _ in 0..24 {
                let env = vec![
                    (SymbolKey::from("x"), rng.biased(w)),
                    (SymbolKey::from("y"), rng.biased(w)),
                ];
                for pair in reference.eval(&env, &[]).as_chunks::<2>().0 {
                    assert_eq!(pair[0], pair[1]);
                }
            }
        }
    }
    Ok(())
}

#[test]
fn extract_disjoint_broadcast_and_reject_carry_poison() -> Result<(), Error> {
    let pass = casts();
    for bits in [32, 64, 128, 256, 512] {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let byte = cx.symbol("b", Width::W8)?;
        let z = cx.zext(byte, w)?;
        let spread = cx.constant(&periodic(w, 0, 8))?;
        let p = cx.bin(BinOp::Mul, z, spread)?;
        let last = cx.extract(p, bits - 8, Width::W8)?;
        let result = pass.simplify(&mut cx, last)?.expr;
        assert_eq!(
            result,
            byte,
            "broadcast at {bits} -> {}",
            cx.display(result)
        );
        // One extra bit in the source leaks into the second byte.
        let x = cx.symbol("x", Width::new(9)?)?;
        let bad = cx.zext(x, w)?;
        let p = cx.bin(BinOp::Mul, bad, spread)?;
        let second = cx.extract(p, 8, Width::W8)?;
        let got = pass.simplify(&mut cx, second)?.expr;
        let env = [(SymbolKey::from("x"), BitVec::from_u64(Width::new(9)?, 256)?)];
        assert_eq!(cx.eval(&[got], &env[..])?[0], BitVec::one(Width::W8));
    }
    Ok(())
}

#[test]
fn missing_barrier_allows_an_incoming_carry() -> Result<(), Error> {
    let mut cx = Context::new();
    let root = cx.parse(
        "extract<8, 8>(((x & 0x7fff) + (y & 0x7f7f)) ^ ((x ^ y) & 0x8080))",
        &bitwright::ParseOptions::width(Width::W16),
    )?;
    let result = Engine::deobfuscate().simplify(&mut cx, root)?.expr;
    let env = [
        (SymbolKey::from("x"), BitVec::from_u64(Width::W16, 255)?),
        (SymbolKey::from("y"), BitVec::one(Width::W16)),
    ];
    for v in cx.eval(&[root, result], &env[..])? {
        assert_eq!(v, BitVec::one(Width::W8));
    }
    Ok(())
}
