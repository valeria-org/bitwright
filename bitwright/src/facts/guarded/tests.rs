use crate::{Assumptions, BinOp, BitVec, CmpOpExt, Context, Error, Expr, Width};

fn numbers(cx: &mut Context, e: Expr, limit: u32) -> Result<Option<Vec<u64>>, Error> {
    Ok(cx
        .enumerate_values(e, limit)?
        .map(|vs| vs.iter().map(|v| v.to_u64().unwrap()).collect()))
}

#[test]
fn compound_guards_narrow_only_the_polarities_that_force_both_inputs() -> Result<(), Error> {
    for w in [Width::W8, Width::W64, Width::new(129)?] {
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        let y = cx.symbol("y", w)?;
        let three = cx.constant_u64(w, 3)?;
        let other = cx.constant_u64(w, 221)?;
        let sum = cx.add(x, y)?;
        let gx = cx.cmp(CmpOpExt::Ult, x, three)?;
        let gy = cx.cmp(CmpOpExt::Ult, y, three)?;
        let both = cx.and(gx, gy)?;
        let target = cx.select(both, sum, other)?;
        let nx = cx.not(gx)?;
        let ny = cx.not(gy)?;
        let reject = cx.or(nx, ny)?;
        let guarded = cx.select(reject, other, sum)?;
        for e in [target, guarded] {
            assert_eq!(numbers(&mut cx, e, 6)?, Some(vec![0, 1, 2, 3, 4, 221]));
        }
        if w == Width::W8 {
            let either = cx.or(gx, gy)?;
            let target = cx.select(either, sum, other)?;
            let both_large = cx.and(nx, ny)?;
            let alternate = cx.select(both_large, other, sum)?;
            // x=0 makes the sum range over all y in both forms.
            for e in [target, alternate] {
                assert_eq!(numbers(&mut cx, e, 256)?, Some((0..256).collect()));
            }
        }
    }
    Ok(())
}

#[test]
fn compound_decisions_reach_nested_boolean_selectors() -> Result<(), Error> {
    let mut cx = Context::new();
    let g = cx.symbol("g", Width::W1)?;
    let h = cx.symbol("h", Width::W1)?;
    let [a, b, c] = [11, 22, 33].map(|v| cx.constant_u64(Width::W8, v).unwrap());
    let inner = cx.select(g, a, b)?;
    let both = cx.and(g, h)?;
    let either = cx.or(g, h)?;
    let accept = cx.select(both, inner, c)?;
    let reject = cx.select(either, c, inner)?;
    assert_eq!(numbers(&mut cx, accept, 2)?, Some(vec![11, 33]));
    assert_eq!(numbers(&mut cx, reject, 2)?, Some(vec![22, 33]));
    Ok(())
}

#[test]
fn guard_on_a_biased_index_bounds_the_original_address_operand() -> Result<(), Error> {
    for w in [Width::W8, Width::W64, Width::new(129)?] {
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        let [bias, three, eight, other] = [113, 3, 8, 221].map(|v| cx.constant_u64(w, v).unwrap());
        let index = cx.sub(x, bias)?;
        let valid = cx.cmp(CmpOpExt::Ult, index, three)?;
        let address = cx.mul(x, eight)?;
        let target = cx.select(valid, address, other)?;
        let expected = if w == Width::W8 {
            vec![136, 144, 152, 221]
        } else {
            vec![221, 904, 912, 920]
        };
        assert_eq!(numbers(&mut cx, target, 4)?, Some(expected));

        if w == Width::W8 {
            let bias = cx.constant_u64(w, 254)?;
            let index = cx.sub(x, bias)?;
            let valid = cx.cmp(CmpOpExt::Ult, index, three)?;
            let target = cx.select(valid, address, other)?;
            let cover = numbers(&mut cx, target, 256)?.unwrap();
            assert!([0, 221, 240, 248].iter().all(|v| cover.contains(v)));
        }
    }
    Ok(())
}

#[test]
fn nested_order_decisions_preserve_signed_unsigned_distinctions() -> Result<(), Error> {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W4)?;
    let y = cx.symbol("y", Width::W4)?;
    let [bias, a, b, c] = [9, 253, 21, 73].map(|v| cx.constant_u64(Width::W8, v).unwrap());
    let g = cx.cmp(CmpOpExt::Ult, x, y)?;
    for (op, expected) in [
        (CmpOpExt::Ult, vec![30, 82]),
        (CmpOpExt::Eq, vec![30, 82]),
        (CmpOpExt::Slt, vec![6, 30, 82]),
    ] {
        let h = cx.cmp(op, y, x)?;
        let inner = cx.select(h, a, b)?;
        let target = cx.select(g, inner, c)?;
        let decoded = cx.add(target, bias)?;
        assert_eq!(
            numbers(&mut cx, decoded, expected.len() as u32)?,
            Some(expected)
        );
    }
    Ok(())
}

#[test]
fn guarded_equal_operands_reduce_subtraction_and_xor() -> Result<(), Error> {
    for w in [Width::W8, Width::W64, Width::new(129)?] {
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        let y = cx.symbol("y", w)?;
        let eq = cx.eq(x, y)?;
        let ne = cx.cmp(CmpOpExt::Ne, y, x)?;
        let bias = cx.constant_u64(w, 64)?;
        let other = cx.constant_u64(w, 221)?;
        let mut equal = Assumptions::new();
        equal.assume_true(&mut cx, eq)?;
        let mut different = Assumptions::new();
        different.assume_false(&mut cx, eq)?;
        for op in [BinOp::Sub, BinOp::Xor] {
            let diff = cx.bin(op, x, y)?;
            let value = cx.add(diff, bias)?;
            let a = cx.select(eq, value, other)?;
            let b = cx.select(ne, other, value)?;
            for target in [a, b] {
                assert_eq!(numbers(&mut cx, target, 2)?, Some(vec![64, 221]));
                for (scope, value) in [(&equal, 64), (&different, 221)] {
                    assert_eq!(
                        cx.enumerate_values_under(target, Some(scope), 1)?,
                        Some(vec![BitVec::wrapping_from_u64(w, value)])
                    );
                }
            }
            if w == Width::W8 {
                let opposite = cx.select(ne, value, other)?;
                let cover = numbers(&mut cx, opposite, 256)?.unwrap();
                // All nonzero differences occur; neither operation stays zero under !=.
                assert!((0..=255).filter(|v| *v != 64).all(|v| cover.contains(&v)));
            }
        }
    }
    Ok(())
}

#[test]
fn narrowed_comparisons_revisit_equal_operands_in_either_guard_order() -> Result<(), Error> {
    for w in [Width::W8, Width::W64, Width::new(129)?] {
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        let y = cx.symbol("y", w)?;
        let eq = cx.eq(x, y)?;
        let three = cx.constant_u64(w, 3)?;
        let bound = cx.cmp(CmpOpExt::Ult, x, three)?;
        let fall = cx.constant_u64(w, 221)?;
        for (outer, inner) in [(bound, eq), (eq, bound)] {
            let arm = cx.select(inner, y, fall)?;
            let target = cx.select(outer, arm, fall)?;
            assert_eq!(numbers(&mut cx, target, 4)?, Some(vec![0, 1, 2, 221]));
        }
    }
    Ok(())
}

#[test]
fn branch_bounds_follow_scoped_equality_and_do_not_escape_the_scope() -> Result<(), Error> {
    for w in [Width::W8, Width::W64, Width::new(129)?] {
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        let y = cx.symbol("y", w)?;
        let z = cx.symbol("z", w)?;
        let eq = cx.eq(x, y)?;
        let mut scope = Assumptions::new();
        scope.assume_true(&mut cx, eq)?;
        let three = cx.constant_u64(w, 3)?;
        let fall = cx.constant_u64(w, 221)?;
        for (bounded, value) in [(x, y), (y, x), (x, z)] {
            let guard = cx.cmp(CmpOpExt::Ult, bounded, three)?;
            let target = cx.select(guard, value, fall)?;
            let result = cx.enumerate_values_under(target, Some(&scope), 4)?;
            let expected = (value != z).then(|| {
                [0, 1, 2, 221]
                    .map(|v| BitVec::wrapping_from_u64(w, v))
                    .to_vec()
            });
            assert_eq!(result, expected);
            assert_eq!(numbers(&mut cx, target, 4)?, None);
        }
    }
    Ok(())
}

#[test]
fn branch_comparisons_propagate_bounds_through_a_remainder_dispatch() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::new(3)?;
    let [x, y, z] = ["x", "y", "z"].map(|s| cx.symbol(s, w).unwrap());
    let xy = cx.cmp(CmpOpExt::Ult, x, y)?;
    let yz = cx.cmp(CmpOpExt::Ult, y, z)?;
    let rem = cx.bin(BinOp::URem, x, z)?;
    let widened = cx.zext(rem, Width::W8)?;
    let [a, b, base] = [73, 221, 101].map(|v| cx.constant_u64(Width::W8, v).unwrap());
    let sum = cx.add(widened, base)?;
    for (outer, inner) in [(xy, yz), (yz, xy)] {
        let arm = cx.select(inner, sum, a)?;
        let target = cx.select(outer, arm, b)?;
        assert_eq!(
            numbers(&mut cx, target, 8)?,
            Some(vec![73, 101, 102, 103, 104, 105, 106, 221])
        );
    }
    Ok(())
}

#[test]
fn infeasible_compound_guards_prune_constant_arms() -> Result<(), Error> {
    for w in [Width::W8, Width::W64, Width::new(129)?] {
        let mut cx = Context::new();
        let x = cx.symbol("x", w)?;
        let y = cx.symbol("y", w)?;
        let [lo, hi, dead] = [5, 9, 65].map(|v| cx.constant_u64(w, v).unwrap());
        let below = cx.cmp(CmpOpExt::Ult, x, lo)?;
        let above = cx.cmp(CmpOpExt::Ult, hi, x)?;
        let reverse = cx.cmp(CmpOpExt::Ule, y, x)?;
        let forward = cx.cmp(CmpOpExt::Ult, x, y)?;
        for (a, b) in [(below, above), (forward, reverse)] {
            let both = cx.and(a, b)?;
            let target = cx.select(both, dead, lo)?;
            assert_eq!(numbers(&mut cx, target, 1)?, Some(vec![5]));
            let na = cx.not(a)?;
            let nb = cx.not(b)?;
            let either = cx.or(na, nb)?;
            let target = cx.select(either, lo, dead)?;
            assert_eq!(numbers(&mut cx, target, 1)?, Some(vec![5]));
        }
        let independent = cx.cmp(CmpOpExt::Ult, hi, y)?;
        let both = cx.and(below, independent)?;
        let target = cx.select(both, dead, lo)?;
        assert_eq!(numbers(&mut cx, target, 2)?, Some(vec![5, 65]));
    }
    Ok(())
}

#[test]
fn transitive_order_prunes_only_incompatible_dispatch_arms() -> Result<(), Error> {
    for w in [Width::W8, Width::W64, Width::new(129)?] {
        let mut cx = Context::new();
        let [x, y, z] = ["x", "y", "z"].map(|s| cx.symbol(s, w).unwrap());
        let [a, b, c, d] = [3, 8, 49, 221].map(|v| cx.constant_u64(w, v).unwrap());
        for (lt, le, mixed) in [
            (CmpOpExt::Ult, CmpOpExt::Ule, CmpOpExt::Sle),
            (CmpOpExt::Slt, CmpOpExt::Sle, CmpOpExt::Ule),
        ] {
            let p = cx.cmp(lt, x, y)?;
            let q = cx.cmp(le, y, z)?;
            for (op, expected) in [(le, vec![3, 8, 221]), (mixed, vec![3, 8, 49, 221])] {
                let r = cx.cmp(op, z, x)?;
                let leaf = cx.select(r, c, b)?;
                let arm = cx.select(q, leaf, a)?;
                let target = cx.select(p, arm, d)?;
                assert_eq!(
                    numbers(&mut cx, target, expected.len() as u32)?,
                    Some(expected)
                );
            }
        }
    }
    Ok(())
}

#[test]
fn propagation_cutoff_keeps_unexamined_guards_feasible() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::W8;
    let x = cx.symbol("x", w)?;
    let five = cx.constant_u64(w, 5)?;
    let nine = cx.constant_u64(w, 9)?;
    let below = cx.cmp(CmpOpExt::Ult, x, five)?;
    let above = cx.cmp(CmpOpExt::Ult, nine, x)?;
    let both = cx.and(below, above)?;
    for (guard, truth) in [(both, true), (both, false)] {
        let path = [(guard.index(), truth)];
        for fuel in [0, 1] {
            let mut left = fuel;
            let bounds = super::bounds(&cx, &path, None, |_| None, &mut left);
            assert!(!bounds.infeasible);
        }
        let mut left = 32;
        let bounds = super::bounds(&cx, &path, None, |_| None, &mut left);
        assert_eq!(bounds.infeasible, truth);
    }
    Ok(())
}
