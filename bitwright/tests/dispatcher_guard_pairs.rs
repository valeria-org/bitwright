use bitwright::{BitVec, CmpOpExt, Context, Error, Expr, Width};

fn check(cx: &mut Context, target: Expr, expected: &[u64]) -> Result<(), Error> {
    let w = cx.width(target)?;
    let values = expected
        .iter()
        .map(|&v| BitVec::wrapping_from_u64(w, v))
        .collect();
    assert_eq!(
        cx.enumerate_values(target, expected.len() as u32)?,
        Some(values)
    );
    Ok(())
}

#[test]
fn nested_shared_decisions_pair_both_levels() -> Result<(), Error> {
    let mut cx = Context::new();
    let [g, h, k] = ["g", "h", "k"].map(|s| cx.symbol(s, Width::W1).unwrap());
    let [a, b, c, d, e, f] = [1, 2, 3, 10, 20, 30].map(|v| cx.constant_u64(Width::W8, v).unwrap());
    let inner = cx.select(h, a, b)?;
    let left = cx.select(g, inner, c)?;
    for (guard, expected) in [(h, &[11, 22, 33][..]), (k, &[11, 12, 21, 22, 33][..])] {
        let inner = cx.select(guard, d, e)?;
        let right = cx.select(g, inner, f)?;
        let sum = cx.add(left, right)?;
        check(&mut cx, sum, expected)?;
    }
    Ok(())
}

#[test]
fn guard_as_data_pairs_with_selector() -> Result<(), Error> {
    let mut cx = Context::new();
    let g = cx.symbol("g", Width::W1)?;
    let h = cx.symbol("h", Width::W1)?;
    let ng = cx.not(g)?;
    let w = Width::W8;
    let [one, seven] = [1, 7].map(|v| cx.constant_u64(w, v).unwrap());
    let arm = cx.select(g, one, seven)?;
    for (bit, expected) in [(g, &[2, 7][..]), (ng, &[1, 8][..]), (h, &[1, 2, 7, 8][..])] {
        let as_word = cx.zext(bit, w)?;
        let sum = cx.add(arm, as_word)?;
        check(&mut cx, sum, expected)?;
    }
    let mask = cx.sext(g, w)?;
    let sum = cx.add(arm, mask)?;
    check(&mut cx, sum, &[0, 7])?;
    // The Boolean used as data can itself contain a selector.
    let word = cx.symbol("x", w)?;
    let predicate = cx.eq(arm, word)?;
    let choice = cx.select(g, predicate, h)?;
    for bit in [predicate, choice] {
        let arm = cx.select(bit, one, seven)?;
        let as_word = cx.zext(bit, w)?;
        let sum = cx.add(arm, as_word)?;
        check(&mut cx, sum, &[2, 7])?;
    }
    Ok(())
}

#[test]
fn sibling_comparisons_split_only_as_far_as_their_bounds_allow() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::W8;
    let x = cx.symbol("x", w)?;
    let [one, two, three, four, seven, ten] =
        [1, 2, 3, 4, 7, 10].map(|v| cx.constant_u64(w, v).unwrap());
    let g = cx.cmp(CmpOpExt::Ult, x, two)?;
    let a = cx.select(g, one, seven)?;
    let h = cx.cmp(CmpOpExt::Ult, x, four)?;
    let b = cx.select(h, three, ten)?;
    let sum = cx.add(a, b)?;
    check(&mut cx, sum, &[4, 10, 17])?;

    // Sharing x licenses a split, but neither result determines the signed
    // comparison. For x = 0 or x = 3, y = 8 and y = 0xff realize both arms.
    let y = cx.symbol("y", w)?;
    let h = cx.cmp(CmpOpExt::Slt, x, y)?;
    let b = cx.select(h, three, ten)?;
    let sum = cx.add(a, b)?;
    check(&mut cx, sum, &[4, 10, 11, 17])?;
    Ok(())
}
