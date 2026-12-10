use bitwright::{BitVec, Context, Error, Facts, KnownBits, SRange, URange, Width};

#[test]
fn eleven_sparse_bits_enumerate_at_the_exact_limit() -> Result<(), Error> {
    let w = Width::W32;
    let mask = 0x15_5555u32;
    let known = KnownBits::new(BitVec::from_u64(w, u64::from(!mask))?, BitVec::zero(w)).unwrap();
    let facts = Facts::from_known(known);
    let expected: Vec<_> = (0..=mask)
        .filter(|value| value & !mask == 0)
        .map(|value| BitVec::wrapping_from_u64(w, u64::from(value)))
        .collect();
    assert_eq!(expected.len(), 2048);
    let mut cx = Context::new();
    let x = cx.symbol("x", w)?;
    cx.declare_known(x, known)?;
    for (limit, want) in [(0, None), (2047, None), (2048, Some(expected))] {
        assert_eq!(facts.enumerate_values(limit), want);
        assert_eq!(cx.enumerate_values(x, limit)?, want);
        assert_eq!(cx.enumerate_values_under(x, None, limit)?, want);
    }
    Ok(())
}

#[test]
fn sparse_assignments_preserve_fixed_ones_and_cross_limb_carries() -> Result<(), Error> {
    let w = Width::W512;
    let positions = [0usize, 7, 63, 64, 65, 127, 128, 191, 255, 320, 511];
    let mut zeros = [u64::MAX; 8];
    for p in positions {
        zeros[p / 64] ^= 1 << (p % 64);
    }
    let mut fixed = [0u64; 8];
    fixed[3] = 1 << 8;
    zeros[3] ^= fixed[3];
    let known = KnownBits::new(
        BitVec::from_limbs(w, &zeros)?,
        BitVec::from_limbs(w, &fixed)?,
    )
    .unwrap();
    let values = Facts::from_known(known).enumerate_values(2048).unwrap();
    assert_eq!(values.len(), 2048);
    for (ordinal, found) in values.iter().enumerate() {
        let mut expected = fixed;
        for (i, p) in positions.iter().enumerate() {
            expected[p / 64] |= (((ordinal >> i) & 1) as u64) << (p % 64);
        }
        assert_eq!(*found, BitVec::from_limbs(w, &expected)?);
    }
    Ok(())
}

#[test]
fn a_signed_interval_crossing_zero_filters_the_unsigned_stride_and_sorts() -> Result<(), Error> {
    let w = Width::W8;
    let signed = SRange::new(BitVec::from_i128(w, -11)?, BitVec::from_i128(w, 13)?).unwrap();
    let unsigned = URange::strided(BitVec::zero(w), BitVec::ones(w), 3).unwrap();
    let facts = Facts::new(KnownBits::unknown(w), unsigned, signed).unwrap();
    let expected: Vec<_> = (0..=u8::MAX)
        .filter(|v| v % 3 == 0 && (-11..=13).contains(&(*v as i8)))
        .map(|v| BitVec::wrapping_from_u64(w, u64::from(v)))
        .collect();
    let limit = expected.len() as u32;
    assert_eq!(facts.enumerate_values(limit - 1), None);
    assert_eq!(facts.enumerate_values(limit), Some(expected));
    Ok(())
}
