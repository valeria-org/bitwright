mod common;

use bitwright::{
    Assumptions, BinOp, BitVec, Context, Error, Facts, KnownBits, SRange, URange, Width,
};
use common::{from_ref, ref_bin, to_ref};

fn progression(w: Width, lo: u128, hi: u128, step: u64) -> Facts {
    let lo = BitVec::from_u128(w, lo).unwrap();
    let hi = BitVec::from_u128(w, hi).unwrap();
    Facts::new(
        KnownBits::unknown(w),
        URange::strided(lo, hi, step).unwrap(),
        SRange::full(w),
    )
    .unwrap()
}

#[test]
fn all_shift_and_rotate_transfers_join_the_small_strided_count_set() -> Result<(), Error> {
    for bits in [32, 63, 64, 65, 127, 128, 129, 512] {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let value = BitVec::smin(w);
        let input = cx.constant(&value)?;
        let count = cx.symbol("count", w)?;
        let mut assumptions = Assumptions::new();
        // Five count bits are unknown, but the stride leaves only 0 and 31.
        assumptions.assume(&mut cx, count, progression(w, 0, 31, 31))?;
        for op in [
            BinOp::Shl,
            BinOp::LShr,
            BinOp::AShr,
            BinOp::RotL,
            BinOp::RotR,
        ] {
            let expr = cx.bin(op, input, count)?;
            let facts = cx.facts_under(expr, &assumptions)?.unwrap().0;
            let results = [0, 31].map(|n| {
                from_ref(&bitwright_ref::bin(
                    ref_bin(op),
                    &to_ref(&value),
                    &to_ref(&BitVec::wrapping_from_u64(w, n)),
                ))
            });
            assert!(
                results.iter().all(|v| facts.contains(v)),
                "{op:?} at {bits} bits"
            );
            let hull = Facts::constant(&results[0])
                .join(&Facts::constant(&results[1]))
                .unwrap();
            assert_eq!(facts, hull, "{op:?} at {bits} bits");
        }
    }
    Ok(())
}

#[test]
fn rotation_count_stride_preserves_every_input_fact_at_zero_residue() -> Result<(), Error> {
    for bits in [32, 64, 65, 129, 512] {
        let w = Width::new(bits)?;
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        let count = cx.symbol("count", w)?;
        let width = u128::from(bits);
        let lo = if bits >= 65 {
            (1u128 << 64).div_ceil(width) * width
        } else {
            0
        };
        let values = progression(w, 3, 93, 3);
        let mut assumptions = Assumptions::new();
        assumptions.assume(&mut cx, x, values)?;
        assumptions.assume(
            &mut cx,
            count,
            progression(w, lo, lo + width * 100, u64::from(bits)),
        )?;
        for op in [BinOp::RotL, BinOp::RotR] {
            let expr = cx.bin(op, x, count)?;
            let facts = cx.facts_under(expr, &assumptions)?.unwrap().0;
            assert_eq!(facts, values, "{op:?} at {bits} bits");
            for n in [lo, lo + width * 51, lo + width * 100] {
                for v in [3, 30, 93] {
                    let input = BitVec::wrapping_from_u64(w, v);
                    let output = from_ref(&bitwright_ref::bin(
                        ref_bin(op),
                        &to_ref(&input),
                        &to_ref(&BitVec::from_u128(w, n)?),
                    ));
                    assert_eq!(output, input);
                    assert!(facts.contains(&output));
                }
            }
        }
    }
    Ok(())
}

#[test]
fn an_odd_word_width_uses_every_limb_of_the_rotation_count() -> Result<(), Error> {
    let w = Width::new(193)?;
    let mut cx = Context::new();
    let input = BitVec::from_u64(w, 7)?;
    let x = cx.constant(&input)?;
    let c = cx.symbol("c", w)?;
    let first = BitVec::from_limbs(w, &[3, 0, 0, 1])?;
    let span = BitVec::from_u64(w, 193 * 80)?;
    let last = BitVec::apply_bin(BinOp::Add, &first, &span)?;
    let counts = Facts::new(
        KnownBits::unknown(w),
        URange::strided(first, last, 193).unwrap(),
        SRange::full(w),
    )
    .unwrap();
    let mut assumptions = Assumptions::new();
    assumptions.assume(&mut cx, c, counts)?;
    for op in [BinOp::RotL, BinOp::RotR] {
        let expr = cx.bin(op, x, c)?;
        let expected = from_ref(&bitwright_ref::bin(
            ref_bin(op),
            &to_ref(&input),
            &to_ref(&first),
        ));
        assert_eq!(
            cx.facts_under(expr, &assumptions)?.unwrap().0.as_constant(),
            Some(expected)
        );
        assert!(cx.facts(expr)?.as_constant().is_none());
    }
    Ok(())
}

#[test]
fn a_small_signed_count_range_can_cross_unsigned_zero() -> Result<(), Error> {
    let w = Width::new(65)?;
    let mut cx = Context::new();
    let value = BitVec::smin(w);
    let input = cx.constant(&value)?;
    let count = cx.symbol("c", w)?;
    let signed = SRange::new(BitVec::from_i128(w, -3)?, BitVec::from_u64(w, 2)?).unwrap();
    let counts = Facts::new(KnownBits::unknown(w), URange::full(w), signed).unwrap();
    let mut assumptions = Assumptions::new();
    assumptions.assume(&mut cx, count, counts)?;
    for op in [BinOp::LShr, BinOp::AShr, BinOp::RotR] {
        let expr = cx.bin(op, input, count)?;
        let facts = cx.facts_under(expr, &assumptions)?.unwrap().0;
        let hull = [0, 1, 2, -3, -2, -1]
            .into_iter()
            .map(|n| {
                let count = BitVec::wrapping_from_i128(w, n);
                let expected = from_ref(&bitwright_ref::bin(
                    ref_bin(op),
                    &to_ref(&value),
                    &to_ref(&count),
                ));
                assert!(facts.contains(&expected));
                Facts::constant(&expected)
            })
            .reduce(|a, b| a.join(&b).unwrap())
            .unwrap();
        assert_eq!(facts, hull, "{op:?}");
    }
    Ok(())
}
