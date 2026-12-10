use bitwright::{Assumptions, BinOp, BitVec, Context, ContextConfig, Error, Width};

#[test]
fn finite_odd_product_preimages_survive_address_decoding() -> Result<(), Error> {
    for w in [Width::W8, Width::W64, Width::new(129)?, Width::new(512)?] {
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        let bound = cx.constant_u64(w, 3)?;
        let bias = cx.constant_u64(w, 17)?;
        let miss = cx.constant_u64(w, 221)?;
        for factor in [3, 5, 11] {
            let k = cx.constant_u64(w, factor)?;
            let product = cx.mul(x, k)?;
            let guard = cx.cmp(bitwright::CmpOpExt::Ult, product, bound)?;
            let mut scope = Assumptions::new();
            scope.assume_true(&mut cx, guard)?;
            let arm = cx.add(x, bias)?;
            for (value, offset) in [(x, 0), (arm, 17)] {
                let target = cx.select(guard, value, miss)?;
                let set = cx.enumerate_values(target, 4)?.expect("four targets");
                let word = |v| BitVec::wrapping_from_u64(w, v);
                assert!(set.contains(&word(221)));
                let expected = set.iter().copied().filter(|v| *v != word(221)).collect();
                assert_eq!(
                    cx.enumerate_values_under(value, Some(&scope), 3)?,
                    Some(expected)
                );
                let mut products = Vec::new();
                for v in set.iter().filter(|v| **v != word(221)) {
                    let input = BitVec::apply_bin(BinOp::Sub, v, &word(offset))?;
                    products.push(BitVec::apply_bin(BinOp::Mul, &input, &word(factor))?);
                }
                products.sort_unstable();
                assert_eq!(products, [word(0), word(1), word(2)]);
            }
        }
    }

    // At an even factor each accepted product can have multiple preimages.
    let mut cx = Context::new();
    let w = Width::W8;
    let x = cx.symbol("x", w)?;
    let [k, hi, miss] = [6, 3, 221].map(|n| cx.constant_u64(w, n).unwrap());
    let product = cx.mul(x, k)?;
    let guard = cx.cmp(bitwright::CmpOpExt::Ult, product, hi)?;
    let target = cx.select(guard, x, miss)?;
    let cover = cx.enumerate_values(target, 256)?.unwrap();
    for v in 0u8..=255 {
        let expected = if v.wrapping_mul(6) < 3 { v } else { 221 };
        assert!(cover.contains(&BitVec::wrapping_from_u64(w, u64::from(expected))));
    }
    Ok(())
}

#[test]
fn finite_preimages_keep_the_cheaper_product_in_either_guard_order() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::W8;
    let x = cx.symbol("x", w)?;
    let y = cx.symbol("y", w)?;
    let [three, five, wide, miss] = [3, 5, 250, 221].map(|v| cx.constant_u64(w, v).unwrap());
    let word = |v: u8| BitVec::wrapping_from_u64(w, u64::from(v));
    let accepted: Vec<_> = (0..=u8::MAX)
        .filter(|v| v.wrapping_mul(3) < 3 && v.wrapping_mul(5) < 250)
        .map(word)
        .collect();
    let mut targets = accepted.clone();
    targets.push(word(221));
    let narrow_product = cx.mul(x, three)?;
    let broad_product = cx.mul(x, five)?;
    let narrow = cx.cmp(bitwright::CmpOpExt::Ult, narrow_product, three)?;
    let broad = cx.cmp(bitwright::CmpOpExt::Ult, broad_product, wide)?;
    for (first, second) in [(narrow, broad), (broad, narrow)] {
        let inner = cx.select(second, x, miss)?;
        let outer = cx.select(first, inner, miss)?;
        assert_eq!(cx.enumerate_values(outer, 4)?, Some(targets.clone()));

        let mut scope = Assumptions::new();
        scope.assume_true(&mut cx, first)?;
        let mixed = cx.enumerate_values_under(inner, Some(&scope), 4)?.unwrap();
        assert!(mixed == targets || (first == narrow && mixed == accepted));
        scope.assume_true(&mut cx, second)?;
        assert_eq!(
            cx.enumerate_values_under(x, Some(&scope), 3)?,
            Some(accepted.clone())
        );
    }

    // Both classes have an indexed product when they merge. Each possible
    // representative must inherit the cheaper product, regardless of its owner.
    let eq = cx.eq(x, y)?;
    for (n, b) in [(x, y), (y, x)] {
        let np = cx.mul(n, three)?;
        let bp = cx.mul(b, five)?;
        let ng = cx.cmp(bitwright::CmpOpExt::Ult, np, three)?;
        let bg = cx.cmp(bitwright::CmpOpExt::Ult, bp, wide)?;
        let mut scope = Assumptions::new();
        for g in [ng, bg, eq] {
            scope.assume_true(&mut cx, g)?;
        }
        for value in [x, y] {
            assert_eq!(
                cx.enumerate_values_under(value, Some(&scope), 3)?,
                Some(accepted.clone())
            );
        }
    }
    Ok(())
}

#[test]
fn scoped_odd_product_preimages_follow_merged_equality_classes() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::W8;
    let y = cx.symbol("y", w)?;
    let x = cx.symbol("x", w)?;
    let three = cx.constant_u64(w, 3)?;
    let product = cx.mul(three, x)?;
    let guard = cx.cmp(bitwright::CmpOpExt::Ult, product, three)?;
    let eq = cx.eq(x, y)?;
    for (first, second) in [(eq, guard), (guard, eq)] {
        let mut scope = Assumptions::new();
        scope.assume_true(&mut cx, first)?;
        scope.assume_true(&mut cx, second)?;
        let expected = [0, 86, 171].map(|v| BitVec::wrapping_from_u64(w, v));
        assert_eq!(
            cx.enumerate_values_under(y, Some(&scope), 3)?,
            Some(expected.to_vec())
        );
        assert_eq!(cx.enumerate_values(y, 3)?, None);
    }
    Ok(())
}

#[test]
fn guarded_native_table_reads_follow_stores_and_the_default() -> Result<(), Error> {
    for w in [Width::W8, Width::W64, Width::new(129)?] {
        let mut cx = Context::new();
        let i = cx.symbol("i", w)?;
        let [zero, one, two, six, a, b, d, miss] =
            [0, 1, 2, 6, 17, 110, 93, 207].map(|v| cx.constant_u64(w, v).unwrap());
        let table = cx.array_const(w, d)?;
        let table = cx.array_store(table, zero, a)?;
        let table = cx.array_store(table, one, b)?;
        let read = cx.array_select(table, i)?;
        let addr = cx.add(read, six)?;
        let guard = cx.cmp(bitwright::CmpOpExt::Ult, i, two)?;
        let target = cx.select(guard, addr, miss)?;
        let words = |ns: &[u64]| {
            ns.iter()
                .map(|&v| BitVec::wrapping_from_u64(w, v))
                .collect()
        };
        assert_eq!(
            cx.enumerate_values(target, 3)?,
            Some(words(&[23, 116, 207]))
        );
        let mut scope = Assumptions::new();
        scope.assume_true(&mut cx, guard)?;
        assert_eq!(
            cx.enumerate_values_under(addr, Some(&scope), 2)?,
            Some(words(&[23, 116]))
        );
        assert_eq!(cx.enumerate_values(addr, 3)?, Some(words(&[23, 99, 116])));
        assert_eq!(cx.enumerate_values(addr, 2)?, None);
    }
    Ok(())
}

#[test]
fn sparse_guard_covers_every_reachable_table_slot_through_a_symbolic_write() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::W8;
    let i = cx.symbol("i", w)?;
    let j = cx.symbol("j", w)?;
    let three = cx.constant_u64(w, 3)?;
    let product = cx.mul(i, three)?;
    let guard = cx.cmp(bitwright::CmpOpExt::Ult, product, three)?;
    let mut table = cx.array_symbol("slots", w, w)?;
    for (key, address) in [(0, 16), (86, 48), (171, 112)] {
        let key = cx.constant_u64(w, key)?;
        let address = cx.constant_u64(w, address)?;
        table = cx.array_store(table, key, address)?;
    }
    let updated = cx.constant_u64(w, 170)?;
    let table = cx.array_store(table, j, updated)?;
    let read = cx.array_select(table, i)?;
    let six = cx.constant_u64(w, 6)?;
    let address = cx.add(read, six)?;
    let fallback = cx.constant_u64(w, 221)?;
    let target = cx.select(guard, address, fallback)?;
    let expected = [22, 54, 118, 176, 221].map(|v| BitVec::wrapping_from_u64(w, v));
    assert_eq!(cx.enumerate_values(target, 5)?, Some(expected.to_vec()));
    let mut scope = Assumptions::new();
    scope.assume_true(&mut cx, guard)?;
    assert_eq!(
        cx.enumerate_values_under(address, Some(&scope), 4)?,
        Some(expected[..4].to_vec())
    );
    assert_eq!(cx.enumerate_values(address, 5)?, None);
    Ok(())
}

#[test]
fn possibly_aliasing_writes_and_unknown_table_defaults_keep_reachable_values() -> Result<(), Error>
{
    let mut cx = Context::new();
    let w = Width::W8;
    let i = cx.symbol("i", w)?;
    let j = cx.symbol("j", w)?;
    let g = cx.symbol("g", Width::W1)?;
    let [zero, one, two, a, b, d, newer] =
        [0, 1, 2, 17, 110, 93, 207].map(|v| cx.constant_u64(w, v).unwrap());
    let base = cx.array_symbol("table", w, w)?;
    let known = cx.array_store(base, zero, a)?;
    let known = cx.array_store(known, one, b)?;
    let changed = cx.array_store(known, j, newer)?;
    let other = cx.array_const(w, d)?;
    let table = cx.array_ite(g, changed, other)?;
    let read = cx.array_select(table, i)?;
    let in_table = cx.cmp(bitwright::CmpOpExt::Ult, i, two)?;
    let mut scope = Assumptions::new();
    scope.assume_true(&mut cx, in_table)?;
    let words = |ns: &[u64]| {
        ns.iter()
            .map(|&v| BitVec::wrapping_from_u64(w, v))
            .collect()
    };
    assert_eq!(
        cx.enumerate_values_under(read, Some(&scope), 4)?,
        Some(words(&[17, 93, 110, 207]))
    );
    assert_eq!(cx.enumerate_values(read, 4)?, None);
    // Even an unknown base is completely shadowed when the scoped indices alias.
    let alias = cx.eq(i, j)?;
    let mut same_slot = Assumptions::new();
    same_slot.assume_true(&mut cx, alias)?;
    let recent = cx.array_select(changed, i)?;
    assert_eq!(
        cx.enumerate_values_under(recent, Some(&same_slot), 1)?,
        Some(words(&[207]))
    );
    let five = cx.constant_u64(w, 5)?;
    let nine = cx.constant_u64(w, 9)?;
    let low = cx.cmp(bitwright::CmpOpExt::Ult, i, five)?;
    let high = cx.cmp(bitwright::CmpOpExt::Ult, nine, i)?;
    let impossible = cx.and(low, high)?;
    let selected = cx.array_ite(impossible, base, other)?;
    let read = cx.array_select(selected, i)?;
    assert_eq!(cx.enumerate_values(read, 1)?, Some(words(&[93])));
    Ok(())
}

#[test]
fn guarded_table_indices_bound_the_decoded_addresses() -> Result<(), Error> {
    use bitwright::CmpOpExt;

    for w in [Width::W8, Width::W64, Width::new(129)?] {
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        let [offset, three, base, scale, miss] =
            [0x71, 3, 0x40, 8, 0xdd].map(|v| cx.constant_u64(w, v).unwrap());
        let index = cx.sub(x, offset)?;
        let in_table = cx.cmp(CmpOpExt::Ult, index, three)?;
        let scaled = cx.mul(index, scale)?;
        let address = cx.add(base, scaled)?;
        let dispatch = cx.select(in_table, address, miss)?;
        let words = |ns: &[u64]| {
            ns.iter()
                .map(|&v| BitVec::wrapping_from_u64(w, v))
                .collect()
        };
        assert_eq!(
            cx.enumerate_values(dispatch, 4)?,
            Some(words(&[64, 72, 80, 221]))
        );

        // The same decoder also handles three negative indices in a different arm.
        // Both path-specific results must contribute, even though the node ID is shared.
        let zero = cx.zero(w)?;
        let minus_three = cx.sub(zero, three)?;
        let in_tail = cx.cmp(CmpOpExt::Ule, minus_three, index)?;
        let tail = cx.select(in_tail, address, miss)?;
        let both = cx.select(in_table, address, tail)?;
        assert_eq!(
            cx.enumerate_values(both, 7)?,
            Some(words(&[40, 48, 56, 64, 72, 80, 221]))
        );
        assert_eq!(cx.enumerate_values(address, 7)?, None);
    }
    Ok(())
}

#[test]
fn sparse_dispatch_values_survive_decode_and_scoped_queries() -> Result<(), Error> {
    for w in [Width::W8, Width::W64, Width::new(129)?, Width::new(512)?] {
        let mut cx = Context::new();
        let c = cx.symbol("c", Width::W1)?;
        let d = cx.symbol("d", Width::W1)?;
        let [a, b, k] = [3, 65, 194].map(|v| cx.constant_u64(w, v).unwrap());
        let tail = cx.select(d, b, k)?;
        let raw = cx.select(c, a, tail)?;
        let mask = cx.constant_u64(w, 91)?;
        let decoded = cx.xor(raw, mask)?;
        let values = |xs: &[u64]| {
            xs.iter()
                .map(|v| BitVec::wrapping_from_u64(w, *v))
                .collect::<Vec<_>>()
        };
        let expected = values(&[26, 88, 153]);
        assert_eq!(cx.enumerate_values(decoded, 3)?, Some(expected.clone()));
        // 89 is inside the unsigned hull but cannot be a decoded target.
        let absent = cx.constant_u64(w, 89)?;
        assert_eq!(
            cx.prove(bitwright::Query::Eq(decoded, absent))?,
            bitwright::Truth::False
        );
        assert_eq!(cx.enumerate_values(decoded, 2)?, None);
        let mut path = Assumptions::new();
        path.assume_false(&mut cx, c)?;
        assert_eq!(
            cx.enumerate_values_under(decoded, Some(&path), 2)?,
            Some(values(&[26, 153]))
        );
        path.assume_true(&mut cx, d)?;
        assert_eq!(
            cx.enumerate_values_under(decoded, Some(&path), 1)?,
            Some(values(&[26]))
        );
        assert_eq!(cx.enumerate_values_under(decoded, None, 3)?, Some(expected));
    }
    Ok(())
}

#[test]
fn two_operands_controlled_by_the_same_selector_use_matching_arms() -> Result<(), Error> {
    let w = Width::W4;
    let mut cx = Context::new();
    let guard = cx.symbol("guard", Width::W1)?;
    for a in 0..16 {
        for b in 0..16 {
            let [x, y, z, t] = [a, b, 15 - a, 15 - b].map(|v| cx.constant_u64(w, v).unwrap());
            let lhs = cx.select(guard, x, y)?;
            let rhs = cx.select(guard, z, t)?;
            for op in [
                BinOp::Add,
                BinOp::Sub,
                BinOp::Mul,
                BinOp::Xor,
                BinOp::UDiv,
                BinOp::URem,
            ] {
                let result = cx.bin(op, lhs, rhs)?;
                let reference = |x: u64, y: u64| match op {
                    BinOp::Add => (x + y) & 15,
                    BinOp::Sub => x.wrapping_sub(y) & 15,
                    BinOp::Mul => (x * y) & 15,
                    BinOp::Xor => x ^ y,
                    BinOp::UDiv => x.checked_div(y).unwrap_or(15),
                    BinOp::URem => x.checked_rem(y).unwrap_or(x),
                    _ => unreachable!(),
                };
                let mut expected = [reference(a, 15 - a), reference(b, 15 - b)]
                    .map(|v| BitVec::wrapping_from_u64(w, v))
                    .to_vec();
                expected.sort();
                expected.dedup();
                assert_eq!(
                    cx.enumerate_values(result, 2)?,
                    Some(expected),
                    "{op:?} {a} {b}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn finite_sets_and_opaque_predicates_cover_all_small_dispatch_paths() -> Result<(), Error> {
    use bitwright::{CmpOpExt, Query, Truth};
    use std::collections::BTreeSet;

    let w = Width::new(3)?;
    let mut cx = Context::new();
    let x = cx.symbol("x", w)?;
    let y = cx.symbol("y", w)?;
    let cases: Vec<_> = (0u64..8)
        .flat_map(|x| (0u64..8).map(move |y| (x, y)))
        .collect();
    let mut pool = vec![
        (x, cases.iter().map(|p| p.0).collect::<Vec<_>>()),
        (y, cases.iter().map(|p| p.1).collect()),
    ];
    for k in 0..8 {
        pool.push((cx.constant_u64(w, k)?, vec![k; cases.len()]));
    }
    let mut state = 0x9183_3224_u32;
    let mut pick = |n: usize| {
        state = state.wrapping_mul(1664525).wrapping_add(1013904223);
        (state >> 8) as usize % n
    };
    for step in 0..240 {
        let (a, av) = &pool[pick(pool.len())];
        let (b, bv) = &pool[pick(pool.len())];
        let (c, cv) = &pool[pick(pool.len())];
        let (root, values): (_, Vec<u64>) = if step % 2 == 0 {
            let guard = cx.cmp(CmpOpExt::Ult, *a, *b)?;
            (
                cx.select(guard, *c, *b)?,
                (0..cases.len())
                    .map(|i| if av[i] < bv[i] { cv[i] } else { bv[i] })
                    .collect(),
            )
        } else {
            let op = [
                BinOp::Add,
                BinOp::Sub,
                BinOp::Mul,
                BinOp::Xor,
                BinOp::And,
                BinOp::Shl,
                BinOp::URem,
            ][pick(7)];
            let values = av
                .iter()
                .zip(bv)
                .map(|(&a, &b)| match op {
                    BinOp::Add => (a + b) & 7,
                    BinOp::Sub => a.wrapping_sub(b) & 7,
                    BinOp::Mul => (a * b) & 7,
                    BinOp::Xor => a ^ b,
                    BinOp::And => a & b,
                    BinOp::Shl => (a << b) & 7,
                    BinOp::URem => a.checked_rem(b).unwrap_or(a),
                    _ => unreachable!(),
                })
                .collect();
            (cx.bin(op, *a, *b)?, values)
        };
        let reachable: BTreeSet<_> = values.iter().copied().collect();
        for limit in [1, 3, 8] {
            if let Some(set) = cx.enumerate_values(root, limit)? {
                assert!(set.len() <= limit as usize && set.windows(2).all(|p| p[0] < p[1]));
                assert!(
                    reachable
                        .iter()
                        .all(|v| set.contains(&BitVec::wrapping_from_u64(w, *v))),
                    "step {step}"
                );
            }
        }
        for k in 0..8 {
            let constant = cx.constant_u64(w, k)?;
            match cx.prove(Query::Eq(root, constant))? {
                Truth::True => assert!(values.iter().all(|v| *v == k)),
                Truth::False => assert!(!reachable.contains(&k)),
                _ => {}
            }
        }
        pool.push((root, values));
    }
    Ok(())
}

#[test]
fn a_long_dispatch_chain_enumerates_sparse_targets_after_xor() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::W32;
    let key = 0x9e37_79b9u32;
    let mut root = cx.zero(w)?;
    let mut expected = vec![BitVec::wrapping_from_u64(w, key.into())];
    for i in 1..160u32 {
        let c = cx.symbol(format!("branch{i}"), Width::W1)?;
        let address = i.wrapping_mul(0x71ca_010d);
        let value = cx.constant_u64(w, address.into())?;
        root = cx.select(c, value, root)?;
        expected.push(BitVec::wrapping_from_u64(w, (address ^ key).into()));
    }
    let xor_key = cx.constant_u64(w, key.into())?;
    let target = cx.xor(root, xor_key)?;
    expected.sort();
    assert_eq!(cx.enumerate_values(target, 160)?, Some(expected));
    assert_eq!(cx.enumerate_values(target, 159)?, None);
    Ok(())
}

#[test]
fn a_work_cutoff_never_returns_a_partial_target_set() -> Result<(), Error> {
    let mut cx = Context::with_config(ContextConfig::default().with_fact_work(3));
    let w = Width::W32;
    let mut root = cx.zero(w)?;
    let mut targets = vec![BitVec::zero(w)];
    for i in 1..=64 {
        let c = cx.symbol(format!("c{i}"), Width::W1)?;
        let v = BitVec::wrapping_from_u64(w, i * 0x17049);
        let arm = cx.constant(&v)?;
        root = cx.select(c, arm, root)?;
        targets.push(v);
    }
    for limit in [1, 32, 64, 65] {
        if let Some(set) = cx.enumerate_values(root, limit)? {
            assert!(targets.iter().all(|v| set.contains(v)));
        }
    }
    Ok(())
}

#[test]
#[cfg(feature = "prove")]
fn an_unreachable_dispatch_arm_is_never_certified_by_enumeration() -> Result<(), Error> {
    use bitwright::CmpOpExt;
    use bitwright::solve::{Config, Solver, Values};
    let mut cx = Context::new();
    let w = Width::W32;
    let x = cx.symbol("x", w)?;
    let [zero, two, a, b, dead] = [0, 2, 99, 7, 42].map(|v| cx.constant_u64(w, v).unwrap());
    let outer = cx.cmp(CmpOpExt::Ult, x, two)?;
    let is_zero = cx.eq(x, zero)?;
    let tail = cx.select(is_zero, dead, b)?;
    let target = cx.select(outer, a, tail)?;
    let expected = [7, 99].map(|v| BitVec::wrapping_from_u64(w, v)).to_vec();
    assert_eq!(cx.enumerate_values(target, 2)?, Some(expected.clone()));

    // Multiplication by an odd number permutes the words, so the zero product
    // still requires x == 0. This time the two guards test different operands.
    let three = cx.constant_u64(w, 3)?;
    let product = cx.mul(x, three)?;
    let inner = cx.eq(product, zero)?;
    let tail = cx.select(inner, dead, b)?;
    let target = cx.select(outer, a, tail)?;
    let cover = cx.enumerate_values(target, 3)?.unwrap();
    assert!(cover.contains(&BitVec::wrapping_from_u64(w, 42)));
    let mut config = Config::default();
    config.prove.enumeration_work = 0;
    let mut solver = Solver::new(config);
    assert_eq!(
        solver.enumerate_values(&mut cx, target, 3)?,
        Values::Exact(expected)
    );
    Ok(())
}
