//! Sparse dependencies through carries, shifts and weighted bitwise sums.
mod common;

use bitwright::engine::Engine;
use bitwright::{BinOp, BitVec, Context, Error, SymbolKey, Width};
use common::{Canonical, Rng};

#[test]
fn aligned_offsets_and_scaled_sparse_demands() -> Result<(), Error> {
    let mut rng = Rng(0x12141ab3c1a356ac);
    let engine = Engine::standard();
    for bits in [8, 64, 127, 128, 129, 257, 512] {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        let k = |cx: &mut Context, v| cx.constant(&BitVec::wrapping_from_u64(w, v));
        for (op, scale, observe, noise) in [
            (BinOp::Add, 16, 0x42, 8),
            (BinOp::Mul, 4, 0x44, 2),
            (BinOp::Mul, 132, 0x44, 2),
            // A lower bit of a second copy can carry into a requested bit.
            (BinOp::Mul, 12, 0x44, 2),
            (BinOp::Add, 8, 0x42, 8),
        ] {
            let flip = k(&mut cx, noise)?;
            let noisy = cx.bin(BinOp::Xor, x, flip)?;
            let just_a_shift = op == BinOp::Mul && scale == 4;
            let scale = k(&mut cx, scale)?;
            let root = cx.bin(op, noisy, scale)?;
            let mask = BitVec::wrapping_from_u64(w, observe);
            let answer = engine.under_mask(&mut cx, root, &mask)?;
            // A factor of four acts as a shift. The bit flipped in its input
            // can only reach bit three, which the mask does not read.
            if just_a_shift {
                assert_eq!(answer, cx.bin(op, x, scale)?);
            }
            let reference = Canonical::new(&mut cx, &[root, answer]);
            for i in 0..256 {
                let v = if bits == 8 {
                    BitVec::from_u64(w, i)?
                } else {
                    rng.biased(w)
                };
                let vals = reference.eval(&[(SymbolKey::from("x"), v)], &[]);
                for b in 0..8 {
                    if mask.bit(b) == Some(true) {
                        assert_eq!(vals[0].bit(b), vals[1].bit(b), "{bits} {op:?} {b}");
                    }
                }
            }
        }
    }
    Ok(())
}

#[cfg(feature = "prove")]
#[test]
fn deep_weighted_terms_cancel_on_a_rotated_slice() -> Result<(), Error> {
    use bitwright::engine::{Budget, Run};
    let mut rng = Rng(0x1de1b777714aabde);
    let engine = Engine::deobfuscate();
    let w = Width::W64;
    for poison in [0u64, 1 << 25] {
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        let y = cx.symbol("y", w)?;
        let both = cx.bin(BinOp::And, x, y)?;
        let either = cx.bin(BinOp::Or, x, y)?;
        let mut sum = x;
        // The masks in the weights differ in the high bits. Their low 26 bits cancel.
        for j in 1..=48u64 {
            for (term, weight) in [
                (both, j),
                (either, j),
                (x, j.wrapping_neg()),
                (y, (j << 26).wrapping_sub(j)),
            ] {
                let c = cx.constant(&BitVec::from_u64(w, weight)?)?;
                let term = cx.bin(BinOp::Mul, term, c)?;
                sum = cx.bin(BinOp::Add, sum, term)?;
            }
        }
        let p = cx.constant(&BitVec::from_u64(w, poison)?)?;
        let sum = cx.bin(BinOp::Add, sum, p)?;
        let count = cx.constant(&BitVec::from_u64(w, 22)?)?;
        let rotated = cx.bin(BinOp::RotR, sum, count)?;
        let root = cx.bit(rotated, 3)?;
        let out = engine.run(
            &mut cx,
            &[root],
            Run::default().with_per_call(Budget::fuel(1 << 14)),
        )?;
        let answer = out.roots[0].expr;
        assert!(
            out.stats
                .passes
                .get("demanded")
                .is_some_and(|s| s.changed > 0)
        );
        assert!(cx.post_order(&[answer])?.len() < 10);
        let reference = Canonical::new(&mut cx, &[root, answer]);
        for _ in 0..64 {
            let a = rng.biased(w);
            let vals = reference.eval(&[("x".into(), a), ("y".into(), rng.biased(w))], &[]);
            assert_eq!(vals[0], vals[1]);
            assert_eq!(vals[0].bit(0), a.bit(25).unwrap() ^ (poison != 0));
        }
    }
    Ok(())
}
