use bitwright::{BitVec, Context, Error, Expr, SymbolKey, View, Width};

fn count(cx: &mut Context, x: Expr, w: Width) -> Result<Expr, Error> {
    let mut sum = cx.zero(w)?;
    for j in 0..8 {
        let bit = cx.extract(x, j, Width::W1)?;
        let term = cx.zext(bit, w)?;
        sum = cx.add(sum, term)?;
    }
    Ok(sum)
}

#[test]
fn widening_keeps_wrapping_bit_counts_narrow() -> Result<(), Error> {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W8)?;
    let narrow = count(&mut cx, x, Width::new(3)?)?;
    let enough = count(&mut cx, x, Width::new(4)?)?;
    let w = Width::new(129)?;
    let wrapped = cx.zext(narrow, w)?;
    let exact = cx.zext(enough, w)?;
    assert!(matches!(cx.view(wrapped)?, View::Zext(_)));
    assert!(matches!(cx.view(exact)?, View::Bin(_, _, _)));
    for v in 0u64..256 {
        let env = [(
            SymbolKey::from("x"),
            BitVec::wrapping_from_u64(Width::W8, v),
        )];
        let values = cx.eval(&[wrapped, exact], &env[..])?;
        assert_eq!(values[0].to_u64(), Some(u64::from(v.count_ones() % 8)));
        assert_eq!(values[1].to_u64(), Some(u64::from(v.count_ones())));
    }
    Ok(())
}

#[test]
fn one_available_node_still_suffices_for_a_cast() -> Result<(), Error> {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W8)?;
    let sum = count(&mut cx, x, Width::new(4)?)?;
    cx.set_max_nodes(cx.len() as u32 + 1);
    let result = cx.zext(sum, Width::W64)?;
    assert!(matches!(cx.view(result)?, View::Zext(_)));
    Ok(())
}
