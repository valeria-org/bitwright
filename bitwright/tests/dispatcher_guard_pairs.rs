use bitwright::{Assumptions, BinOp, BitVec, CmpOpExt, Context, Error, Expr, Width};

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

    // Neither result determines the signed comparison. For x = 0 or x = 3,
    // y = 8 and y = 0xff realize both arms.
    let y = cx.symbol("y", w)?;
    let h = cx.cmp(CmpOpExt::Slt, x, y)?;
    let b = cx.select(h, three, ten)?;
    let sum = cx.add(a, b)?;
    check(&mut cx, sum, &[4, 10, 11, 17])?;
    // The thresholds have ordered domains even though both are symbolic.
    let z = cx.symbol("z", w)?;
    let lo = cx.and(y, three)?;
    let hi = cx.and(z, three)?;
    let hi = cx.add(hi, seven)?;
    let g = cx.cmp(CmpOpExt::Ult, x, lo)?;
    let h = cx.cmp(CmpOpExt::Ult, x, hi)?;
    let a = cx.select(g, one, seven)?;
    let b = cx.select(h, three, ten)?;
    let sum = cx.add(a, b)?;
    check(&mut cx, sum, &[4, 10, 17])?;
    Ok(())
}

#[test]
fn selector_constrains_masked_arithmetic_on_its_tested_word() -> Result<(), Error> {
    for w in [Width::W8, Width::W64, Width::new(129)?] {
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        let y = cx.symbol("y", w)?;
        let [zero, one, three, seven] = [0, 1, 3, 7].map(|n| cx.constant_u64(w, n).unwrap());
        let g = cx.eq(x, zero)?;
        let tag = cx.select(g, one, seven)?;
        let low_bit = cx.extract(x, 0, Width::W1)?;
        let flag = cx.zext(low_bit, w)?;
        let address = cx.add(tag, flag)?;
        check(&mut cx, address, &[1, 7, 8])?;
        for (word, expected) in [
            (x, &[1, 7, 8, 9, 10][..]),
            (y, &[1, 2, 3, 4, 7, 8, 9, 10][..]),
        ] {
            let masked = cx.and(word, three)?;
            let target = cx.add(tag, masked)?;
            check(&mut cx, target, expected)?;
            let reverse = cx.sub(masked, tag)?;
            // x=0 on the selected arm gives -1. x=4 still realizes -7.
            let mut expected = Vec::new();
            if word == y {
                expected.extend([0, 1, 2].map(|n| BitVec::wrapping_from_u64(w, n)));
            }
            for n in [7, 6, 5, 4, 1] {
                expected.push(BitVec::apply_un(
                    bitwright::UnOp::Neg,
                    &BitVec::wrapping_from_u64(w, n),
                )?);
            }
            assert_eq!(
                cx.enumerate_values(reverse, expected.len() as u32)?,
                Some(expected)
            );
        }
    }
    Ok(())
}

#[test]
fn strict_unsigned_order_controls_quotients_and_remainders() -> Result<(), Error> {
    for w in [Width::W8, Width::W64, Width::new(129)?] {
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        let y = cx.symbol("y", w)?;
        let three = cx.constant_u64(w, 3)?;
        let bias = cx.constant_u64(w, 64)?;
        let miss = cx.constant_u64(w, 221)?;
        let order = cx.cmp(CmpOpExt::Ult, x, y)?;
        let q = cx.bin(BinOp::UDiv, x, y)?;
        let address = cx.add(q, bias)?;
        let target = cx.select(order, address, miss)?;
        check(&mut cx, target, &[64, 221])?;
        let small = cx.cmp(CmpOpExt::Ult, x, three)?;
        let both = cx.and(order, small)?;
        let rem = cx.bin(BinOp::URem, x, y)?;
        let target = cx.select(both, rem, miss)?;
        check(&mut cx, target, &[0, 1, 2, 221])?;
        let mut a = Assumptions::new();
        a.assume_true(&mut cx, order)?;
        assert_eq!(
            cx.enumerate_values_under(address, Some(&a), 1)?,
            Some(vec![BitVec::wrapping_from_u64(w, 64)])
        );
        a.assume_true(&mut cx, small)?;
        assert_eq!(
            cx.enumerate_values_under(rem, Some(&a), 3)?,
            Some([0, 1, 2].map(|v| BitVec::wrapping_from_u64(w, v)).to_vec())
        );

        // Signed order admits x=-1,y=1, with unsigned quotient all ones.
        let signed = cx.cmp(CmpOpExt::Slt, x, y)?;
        let control = cx.select(signed, q, miss)?;
        if let Some(cover) = cx.enumerate_values(control, 256)? {
            assert!(cover.contains(&BitVec::ones(w)));
            assert!(cover.contains(&BitVec::wrapping_from_u64(w, 221)));
        }
    }
    Ok(())
}

#[test]
fn diagonal_division_retains_the_zero_exception() -> Result<(), Error> {
    for w in [Width::W8, Width::W64, Width::new(129)?] {
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        let y = cx.symbol("y", w)?;
        let eq = cx.eq(x, y)?;
        let miss = cx.constant_u64(w, 221)?;
        let zero = cx.zero(w)?;
        let nonzero = cx.cmp(CmpOpExt::Ne, x, zero)?;
        for op in [BinOp::SDiv, BinOp::UDiv] {
            let q = cx.bin(op, x, y)?;
            let target = cx.select(eq, q, miss)?;
            assert_eq!(
                cx.enumerate_values(target, 3)?,
                Some(vec![
                    BitVec::one(w),
                    BitVec::wrapping_from_u64(w, 221),
                    BitVec::ones(w)
                ])
            );
            let mut scope = Assumptions::new();
            scope.assume_true(&mut cx, eq)?;
            assert_eq!(
                cx.enumerate_values_under(q, Some(&scope), 2)?,
                Some(vec![BitVec::one(w), BitVec::ones(w)])
            );
            let mut only_zero = scope.clone();
            only_zero.assume_false(&mut cx, nonzero)?;
            assert_eq!(
                cx.enumerate_values_under(q, Some(&only_zero), 1)?,
                Some(vec![BitVec::ones(w)])
            );
            scope.assume_true(&mut cx, nonzero)?;
            assert_eq!(
                cx.enumerate_values_under(q, Some(&scope), 1)?,
                Some(vec![BitVec::one(w)])
            );
        }
    }
    Ok(())
}
