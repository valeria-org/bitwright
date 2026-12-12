//! Variable rotations share one bit permutation between forward facts,
//! backward reasoning and the demanded-bits walk.
mod common;

use bitwright::engine::{Engine, Phase, Run, Strategy};
use bitwright::{Assumptions, BinOp, BitVec, Context, Error, ParseOptions, SymbolKey, Width};
use common::{Canonical, Rng, from_ref};

#[test]
fn periodic_masks_survive_unknown_wide_counts() -> Result<(), Error> {
    let mut rng = Rng(0xa6ce_831a_aafe_1abc);
    for bits in [8, 62, 64, 66, 128, 130, 256, 510, 512] {
        let w = Width::new(bits)?;
        let even = BitVec::wrapping_from_limbs(w, &[0x5555_5555_5555_5555; 8]);
        let odd = BitVec::wrapping_from_limbs(w, &[0xaaaa_aaaa_aaaa_aaaa; 8]);
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        let s = cx.symbol("s", w)?;
        let one = cx.one(w)?;
        let count = cx.bin(BinOp::Or, s, one)?;
        let mask = cx.constant(&even)?;
        let data = cx.bin(BinOp::And, x, mask)?;
        for op in [BinOp::RotL, BinOp::RotR] {
            let root = cx.bin(op, data, count)?;
            let facts = cx.facts(root)?;
            assert_eq!(facts.known().known_zero(), even, "{op:?} at {bits}");
            let reduced = Engine::standard().under_mask(&mut cx, root, &odd)?;
            assert_eq!(reduced, cx.bin(op, x, count)?, "{op:?} at {bits}");
            let reference = Canonical::new(&mut cx, &[root, reduced]);
            for _ in 0..16 {
                let env = vec![
                    (SymbolKey::from("x"), rng.bitvec(w)),
                    (SymbolKey::from("s"), rng.bitvec(w)),
                ];
                let vals = reference.eval(&env, &[]);
                assert!(facts.contains(&from_ref(&vals[0])));
                for i in (1..bits).step_by(2) {
                    assert_eq!(vals[0].bit(i), vals[1].bit(i));
                }
            }
        }
    }
    Ok(())
}

#[test]
fn only_power_of_two_widths_can_ignore_high_count_bits() -> Result<(), Error> {
    let pass = Engine::builder()
        .builtin()
        .strategy(Strategy::new("counts", vec![Phase::Demanded]))
        .build()
        .unwrap();
    for bits in [7u16, 8, 64, 127, 128, 129, 256, 257, 512] {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let opts = ParseOptions::width(w);
        let x = cx.symbol("x", w)?;
        let s = cx.symbol("s", w)?;
        let high = cx.constant(&BitVec::smin(w))?;
        let noisy = cx.bin(BinOp::Xor, s, high)?;
        let root = cx.bin(BinOp::RotR, x, noisy)?;
        let simplified = pass.simplify(&mut cx, root)?.expr;
        let clean = cx.bin(BinOp::RotR, x, s)?;
        assert_eq!(simplified == clean, bits.is_power_of_two(), "{bits}");
        let shared = cx.parse("rotl(s + 128, s + 128)", &opts);
        let mut pairs = vec![root, simplified];
        if bits >= 8 {
            let shared = shared?;
            pairs.extend([shared, pass.simplify(&mut cx, shared)?.expr]);
        }
        let env = [
            (SymbolKey::from("x"), BitVec::one(w)),
            (SymbolKey::from("s"), BitVec::one(w)),
        ];
        let vals = cx.eval(&pairs, &env[..])?;
        for pair in vals.as_chunks::<2>().0 {
            assert_eq!(pair[0], pair[1], "{bits}");
        }
    }
    Ok(())
}

#[test]
fn scoped_rotation_facts_do_not_leak() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::new(128)?;
    let opts = ParseOptions::width(w);
    let s = cx.symbol("s", w)?;
    let bit = cx.bit(s, 0)?;
    let root = cx.parse("rotl(x & 0x55555555555555555555555555555555, s)", &opts)?;
    let low = cx.bit(root, 0)?;
    let engine = Engine::standard();
    for odd in [true, false, true] {
        let mut a = Assumptions::new();
        let id = if odd {
            a.assume_true(&mut cx, bit)?
        } else {
            a.assume_false(&mut cx, bit)?
        };
        let (facts, rel) = cx.facts_under(root, &a)?.unwrap();
        assert_eq!(facts.known().bit(0), odd.then_some(false));
        assert!(rel.may_use(id));
        let out = engine
            .run(&mut cx, &[low], Run::default().with_assumptions(&a))?
            .roots[0];
        if odd {
            assert_eq!(out.expr, cx.zero(Width::W1)?);
            assert!(out.relies_on.may_use(id));
        } else {
            assert_ne!(out.expr, cx.zero(Width::W1)?);
        }
        assert_eq!(cx.facts(root)?.known().bit(0), None);
    }
    Ok(())
}
