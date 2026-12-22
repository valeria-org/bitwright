use bitwright::{BitVec, ConcreteArray, Context, Error, SymbolKey, View, Width};

#[test]
fn full_table_is_a_weighted_sum_modulo_the_element_width() -> Result<(), Error> {
    let mut cx = Context::new();
    let iw = Width::new(4)?;
    let ew = Width::new(5)?;
    let key = cx.symbol("k", iw)?;
    let stale = cx.symbol("stale", ew)?;
    let mut table = cx.array_symbol("base", iw, ew)?;
    let at = cx.constant_u64(iw, 3)?;
    table = cx.array_store(table, at, stale)?;
    let expected = |i: u64| {
        let v = 27 + (i & 1) + 3 * ((i >> 1) & 1) + 29 * (i >> 3);
        BitVec::wrapping_from_u64(ew, v)
    };
    for j in 0..16 {
        let i = (j * 5) % 16;
        let cell = cx.constant_u64(iw, i)?;
        let value = cx.constant(&expected(i))?;
        table = cx.array_store(table, cell, value)?;
    }
    let read = cx.array_select(table, key)?;
    assert!(!matches!(cx.view(read)?, View::ArraySelect { .. }));
    for i in 0..16 {
        let env = [(SymbolKey::from("k"), BitVec::wrapping_from_u64(iw, i))];
        assert_eq!(cx.eval(&[read], &env[..])?, [expected(i)]);
    }
    Ok(())
}

#[test]
fn partial_or_nonadditive_tables_keep_their_actual_values() -> Result<(), Error> {
    let mut cx = Context::new();
    let iw = Width::new(3)?;
    let key = cx.symbol("k", iw)?;
    let mut table = cx.array_symbol("base", iw, Width::W8)?;
    for i in 0..7 {
        let cell = cx.constant_u64(iw, i)?;
        let value = cx.constant_u64(Width::W8, i)?;
        table = cx.array_store(table, cell, value)?;
    }
    let partial = cx.array_select(table, key)?;
    let last = cx.constant_u64(iw, 7)?;
    let other = cx.constant_u64(Width::W8, 41)?;
    table = cx.array_store(table, last, other)?;
    let changed = cx.array_select(table, key)?;
    let symbolic = cx.symbol("s", iw)?;
    let one = cx.constant_u64(Width::W8, 1)?;
    let conditional = cx.array_store(table, symbolic, one)?;
    let updated = cx.array_select(conditional, key)?;
    let arrays = [(
        SymbolKey::from("base"),
        ConcreteArray::constant(iw, BitVec::wrapping_from_u64(Width::W8, 19)),
    )];
    for i in 0..8 {
        for j in 0..8 {
            let env = [
                (SymbolKey::from("k"), BitVec::wrapping_from_u64(iw, i)),
                (SymbolKey::from("s"), BitVec::wrapping_from_u64(iw, j)),
            ];
            let values = cx.eval_with_arrays(&[partial, changed, updated], &env[..], &arrays)?;
            let changed = if i == 7 { 41 } else { i };
            assert_eq!(values[0].limbs()[0], if i == 7 { 19 } else { i });
            assert_eq!(values[1].limbs()[0], changed);
            assert_eq!(values[2].limbs()[0], if i == j { 1 } else { changed });
        }
    }
    Ok(())
}

#[test]
fn weights_above_a_machine_word_survive_extraction() -> Result<(), Error> {
    let mut cx = Context::new();
    let iw = Width::new(2)?;
    let ew = Width::new(129)?;
    let key = cx.symbol("k", iw)?;
    let mut table = cx.array_symbol("base", iw, ew)?;
    let expected = |i: u64| BitVec::wrapping_from_limbs(ew, &[i & 1, 0, i >> 1]);
    for i in 0..4 {
        let at = cx.constant_u64(iw, i)?;
        let value = cx.constant(&expected(i))?;
        table = cx.array_store(table, at, value)?;
    }
    let read = cx.array_select(table, key)?;
    for i in 0..4 {
        let env = [(SymbolKey::from("k"), BitVec::wrapping_from_u64(iw, i))];
        assert_eq!(cx.eval(&[read], &env[..])?, [expected(i)]);
    }
    Ok(())
}
