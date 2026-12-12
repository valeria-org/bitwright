//! Cascades of weighted bitwise functions on truncated and full words.
#![cfg(feature = "prove")]
mod common;

use bitwright::engine::{Budget, Engine, Run};
use bitwright::{BinOp, BitVec, Context, Error, Width};
use common::{Canonical, Rng};

#[test]
fn narrow_carries_survive_widening_and_weighting() -> Result<(), Error> {
    let mut rng = Rng(0xd67f_4c06_d08a_3b19);
    let engine = Engine::deobfuscate();
    for bits in [17u16, 37, 64] {
        let w = Width::new(bits)?;
        for poison in [false, true] {
            let mut cx = Context::new();
            let x = cx.symbol("x", w)?;
            let scale = cx.constant_u64(w, 11)?;
            let mut sum = cx.zero(w)?;
            let mut expected = 0u64;
            for i in 0..48u16 {
                // In the wider ring, (lo ^ key) + 2*(lo & key) - lo = key.
                // A changed bit of the last AND makes the result depend on x.
                let k = 6 + i % (bits - 6);
                let narrow = Width::new(k)?;
                let low = (1u64 << k) - 1;
                let key = 0xa185_b536_d08a_3b19u64.rotate_left(i.into()) & low;
                let word = cx.trunc(x, narrow)?;
                let key1 = cx.constant_u64(narrow, key)?;
                let key2 = cx.constant_u64(narrow, key ^ u64::from(poison && i == 47))?;
                let xor = cx.bin(BinOp::Xor, word, key1)?;
                let and = cx.bin(BinOp::And, word, key2)?;
                let u = cx.zext(xor, w)?;
                let v = cx.zext(and, w)?;
                let m = cx.constant_u64(w, low)?;
                let source = cx.bin(BinOp::And, x, m)?;
                let a = 3 + 2 * u64::from(i);
                let k1 = cx.constant_u64(w, a)?;
                let k2 = cx.constant_u64(w, 2 * a)?;
                let u = cx.bin(BinOp::Mul, u, k1)?;
                let v = cx.bin(BinOp::Mul, v, k2)?;
                let source = cx.bin(BinOp::Mul, source, k1)?;
                let t = cx.bin(BinOp::Add, u, v)?;
                let t = cx.bin(BinOp::Sub, t, source)?;
                sum = cx.bin(BinOp::Mul, sum, scale)?;
                sum = cx.bin(BinOp::Add, sum, t)?;
                expected = expected.wrapping_mul(11).wrapping_add(a.wrapping_mul(key));
            }
            let budget = Budget::fuel(1 << 14);
            let out = engine.run(&mut cx, &[sum], Run::default().with_per_call(budget))?;
            let result = out.roots[0].expr;
            let expected = BitVec::wrapping_from_u64(w, expected);
            if !poison {
                assert_eq!(cx.as_const(result)?, Some(expected));
            }
            assert!(cx.post_order(&[result])?.len() < 16);
            let reference = Canonical::new(&mut cx, &[sum, result]);
            for input in [BitVec::zero(w), BitVec::ones(w), rng.biased(w)] {
                let values = reference.eval(&[("x".into(), input)], &[]);
                assert_eq!(values[0], values[1]);
                // The perturbation is twice an odd weight, so bit one flips.
                assert_eq!(
                    values[0].bit(1) != expected.bit(1).unwrap(),
                    poison && input.bit(0) == Some(true)
                );
            }
        }
    }
    Ok(())
}
