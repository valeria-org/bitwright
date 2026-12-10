use super::*;
use crate::{Assumptions, CmpOpExt, Error, Expr, Width};

fn numbers(values: Option<Vec<BitVec>>) -> Option<Vec<u64>> {
    values.map(|vs| vs.into_iter().map(|v| v.to_u64().unwrap()).collect())
}

#[test]
fn shared_and_complementary_guards_survive_decoders() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::W8;
    let x = cx.symbol("x", w)?;
    let y = cx.symbol("y", w)?;
    let [one, two, three, seven, ten] = [1, 2, 3, 7, 10].map(|n| cx.constant_u64(w, n).unwrap());
    for (forward, complement) in [
        (CmpOpExt::Ult, CmpOpExt::Ule),
        (CmpOpExt::Slt, CmpOpExt::Sle),
        (CmpOpExt::Eq, CmpOpExt::Ne),
    ] {
        let g = cx.cmp(forward, x, y)?;
        let ng = cx.cmp(complement, y, x)?;
        let s = cx.select(g, two, seven)?;
        let decoded = cx.xor(s, three)?;
        let sum = cx.add(s, decoded)?;
        assert_eq!(numbers(cx.enumerate_values(sum, 2)?), Some(vec![3, 11]));
        let a = cx.select(g, one, seven)?;
        let b = cx.select(ng, three, ten)?;
        let sum = cx.add(a, b)?;
        assert_eq!(numbers(cx.enumerate_values(sum, 2)?), Some(vec![10, 11]));
    }
    // The converse strict order shares the equality case. Likewise, signed and
    // unsigned comparisons need not agree across the sign boundary.
    let g = cx.cmp(CmpOpExt::Ult, x, y)?;
    let a = cx.select(g, one, seven)?;
    for (op, reachable) in [
        (CmpOpExt::Ult, vec![10, 11, 17]),
        (CmpOpExt::Ule, vec![10, 11]),
        (CmpOpExt::Sle, vec![4, 10, 11, 17]),
    ] {
        let h = cx.cmp(op, y, x)?;
        let b = cx.select(h, three, ten)?;
        let sum = cx.add(a, b)?;
        let cover = numbers(cx.enumerate_values(sum, 4)?).unwrap();
        assert!(
            reachable.iter().all(|v| cover.contains(v)),
            "{op:?} {cover:?}"
        );
    }
    Ok(())
}

#[test]
fn nested_selectors_keep_their_path_and_shared_arms() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::W8;
    let g = cx.symbol("g", Width::W1)?;
    let h = cx.symbol("h", Width::W1)?;
    let [one, three, seven, ten] = [1, 3, 7, 10].map(|v| cx.constant_u64(w, v).unwrap());
    let a = cx.select(g, one, seven)?;
    let b = cx.select(g, three, ten)?;
    let nested = cx.select(g, a, b)?;
    assert_eq!(numbers(cx.enumerate_values(nested, 2)?), Some(vec![1, 10]));

    let shared = cx.select(h, one, seven)?;
    let a = cx.select(g, shared, three)?;
    let b = cx.select(g, shared, one)?;
    let delta = cx.sub(a, b)?;
    assert_eq!(numbers(cx.enumerate_values(delta, 2)?), Some(vec![0, 2]));
    Ok(())
}

#[test]
fn scoped_choice_chains_remain_iterative_and_filter_inner_values() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::W32;
    let g = cx.symbol("g", Width::W1)?;
    let arms = [0, 65535, 390].map(|v| cx.constant_u64(w, v).unwrap());
    let mut root = cx.select(g, arms[0], arms[1])?;
    for i in 0..96 {
        let h = cx.symbol(format!("h{i}"), Width::W1)?;
        root = cx.select(h, arms[i % 3], root)?;
    }
    let mut path = Assumptions::new();
    path.assume_true(&mut cx, g)?;
    assert_eq!(
        numbers(cx.enumerate_values_under(root, Some(&path), 3)?),
        Some(vec![0, 390, 65535])
    );

    let h = cx.symbol("outer", Width::W1)?;
    let large = cx.constant_u64(w, 70_000)?;
    let joined = cx.select(h, large, root)?;
    let restricted = cx.cmp(CmpOpExt::Ule, root, arms[2])?;
    path.assume_true(&mut cx, restricted)?;
    assert_eq!(
        numbers(cx.enumerate_values_under(joined, Some(&path), 3)?),
        Some(vec![0, 390, 70_000])
    );
    Ok(())
}

#[test]
fn shared_selector_dag_bounds_repeated_path_visits() -> Result<(), Error> {
    let mut cx = Context::new();
    let mut layer = [0, 390, 65535].map(|v| cx.constant_u64(Width::W32, v).unwrap());
    for level in 0..96 {
        let g = cx.symbol(format!("g{level}"), Width::W1)?;
        let [a, b, c] = layer;
        layer = [
            cx.select(g, a, b)?,
            cx.select(g, b, c)?,
            cx.select(g, c, a)?,
        ];
    }
    // The three states reconverge each round. Visiting each incoming guard
    // history separately would exhaust the finite budget on this small DAG.
    assert_eq!(
        numbers(cx.enumerate_values(layer[0], 3)?),
        Some(vec![0, 390, 65535])
    );
    Ok(())
}

#[test]
fn finite_pair_cutoff_charges_only_examined_pairs() -> Result<(), Error> {
    fn choices(cx: &mut Context, prefix: &str, scale: u64) -> Result<Expr, Error> {
        let mut v = cx.zero(Width::W32)?;
        for i in 1..52 {
            let g = cx.symbol(format!("{prefix}{i}"), Width::W1)?;
            let k = cx.constant_u64(Width::W32, i * scale)?;
            v = cx.select(g, k, v)?;
        }
        Ok(v)
    }
    let mut cx = Context::new();
    let a = choices(&mut cx, "a", 128)?;
    let b = choices(&mut cx, "b", 1)?;
    let sum = cx.add(a, b)?;
    let facts = cx.facts(sum)?;
    let mut remaining = 4096;
    assert!(candidates_with_work(&cx, sum.index(), facts, false, 56, &mut remaining).is_none());
    // Charge for both selector walks and the 57 distinct sums needed to stop.
    // Prepaying the full 52 x 52 product consumes more than 2,700 units.
    let used = 4096 - remaining;
    assert!((57..1024).contains(&used), "{used} units");
    Ok(())
}

#[test]
fn independent_guards_reuse_the_same_arithmetic_decoder() -> Result<(), Error> {
    for (count, fuel) in [(54, 133), (2050, 4096)] {
        let mut cx = Context::with_config(crate::ContextConfig::default().with_fact_work(fuel));
        let w = Width::W32;
        let h = cx.symbol("h", Width::W1)?;
        let a = cx.constant_u64(w, 0x6973aa23)?;
        let b = cx.constant_u64(w, 0x122ba211)?;
        let mut decoder = cx.select(h, a, b)?;
        for i in 0..16 {
            let k = cx.constant_u64(w, 0xaac53 + 25 * i)?;
            decoder = if i % 2 == 0 {
                cx.add(decoder, k)?
            } else {
                cx.xor(decoder, k)?
            };
        }
        let mut root = cx.constant_u64(w, 0x83a19573)?;
        for i in 0..count {
            let g = cx.symbol(format!("g{i}"), Width::W1)?;
            root = cx.select(g, decoder, root)?;
        }
        assert_eq!(
            numbers(cx.enumerate_values(root, 3)?),
            Some(vec![0x1299a271, 0x69a12e43, 0x83a19573])
        );
    }
    Ok(())
}

#[test]
fn unrelated_guards_preserve_small_scalar_covers_in_either_creation_order() -> Result<(), Error> {
    let w = Width::W32;
    for (count, fuel) in [(1usize, 16u32), (80, 4096)] {
        for early in [true, false] {
            let mut cx = Context::with_config(crate::ContextConfig::default().with_fact_work(fuel));
            let make_inputs = |cx: &mut Context| -> Result<Vec<_>, Error> {
                // x560 and y collided in the original symbol-name mask at width 32.
                (0..count)
                    .map(|i| cx.symbol(format!("x{}", i + 560), w))
                    .collect()
            };
            let inputs = if early {
                Some(make_inputs(&mut cx)?)
            } else {
                None
            };
            let y = cx.symbol("y", w)?;
            let mask = cx.constant_u64(w, 3)?;
            let mut arms = Vec::new();
            for i in 0..count {
                let mut v = y;
                for j in 0..48 {
                    let k = cx.constant_u64(w, 0x5523 + 1536 * i as u64 + 24 * j)?;
                    v = if j % 2 == 0 {
                        cx.mul(v, k)?
                    } else {
                        cx.add(v, k)?
                    };
                }
                arms.push(cx.and(v, mask)?);
            }
            let xs = match inputs {
                Some(xs) => xs,
                None => make_inputs(&mut cx)?,
            };
            let mut root = cx.constant_u64(w, 0x71a1b)?;
            for (x, arm) in xs.into_iter().zip(arms) {
                let g = cx.cmp(CmpOpExt::Ult, x, mask)?;
                root = cx.select(g, arm, root)?;
            }
            // Warm the transfer cache so the comparison isolates finite-search work.
            for _ in 0..=cx.len() {
                if cx.try_facts(root)?.is_some() {
                    break;
                }
            }
            assert_eq!(
                numbers(cx.enumerate_values(root, 5)?),
                Some(vec![0, 1, 2, 3, 0x71a1b])
            );
        }
    }
    Ok(())
}

#[test]
fn cached_arm_keeps_indirect_guard_dependencies() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::W8;
    let x = cx.symbol("x", w)?;
    let y = cx.symbol("y", w)?;
    let eq = cx.eq(x, y)?;
    let three = cx.constant_u64(w, 3)?;
    let bound = cx.cmp(CmpOpExt::Ult, x, three)?;
    let other = cx.constant_u64(w, 221)?;
    let arm = cx.select(bound, y, other)?;
    let root = cx.select(eq, arm, other)?;
    assert_eq!(
        numbers(cx.enumerate_values(root, 4)?),
        Some(vec![0, 1, 2, 221])
    );
    Ok(())
}

#[test]
fn scalar_arms_use_the_requested_cover_limit() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::W32;
    let g = cx.symbol("g", Width::W1)?;
    let y = cx.symbol("y", w)?;
    let miss = cx.constant_u64(w, 0x71a1b)?;
    for mask in [31u64, 63] {
        let k = cx.constant_u64(w, mask)?;
        let arm = cx.and(y, k)?;
        let root = cx.select(g, arm, miss)?;
        let expected = (0..=mask).chain([0x71a1b]).collect::<Vec<_>>();
        assert_eq!(
            numbers(cx.enumerate_values(root, expected.len() as u32)?),
            Some(expected)
        );
        assert_eq!(cx.enumerate_values(root, mask as u32 + 1)?, None);
    }
    Ok(())
}

#[test]
fn shared_unconstrained_comparison_operand_fits_default_work() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::W32;
    let x = cx.symbol("x", w)?;
    let [a, b, c, d, mut target] =
        [0x1171, 0x523, 0x1762, 0xa31, 0xcac137].map(|k| cx.constant_u64(w, k).unwrap());
    for i in 0..96 {
        let y = cx.symbol(format!("y{i}"), w)?;
        let z = cx.symbol(format!("z{i}"), w)?;
        let g = cx.cmp(CmpOpExt::Ult, x, y)?;
        let h = cx.cmp(CmpOpExt::Ult, x, z)?;
        let l = cx.select(g, a, b)?;
        let r = cx.select(h, c, d)?;
        let arm = cx.add(l, r)?;
        let enabled = cx.symbol(format!("f{i}"), Width::W1)?;
        target = cx.select(enabled, arm, target)?;
    }
    let expected = vec![3924, 7074, 7301, 10451, 13287735];
    assert_eq!(numbers(cx.enumerate_values(target, 5)?), Some(expected));
    Ok(())
}

#[test]
fn input_summary_collision_preserves_cheap_scalar_cover() -> Result<(), Error> {
    let w = Width::W32;
    for (early, key, wide) in [
        (false, "x", false),
        (false, "x1", false),
        (true, "x", false),
        (true, "x1", false),
        (true, "x", true),
    ] {
        let mut cx = Context::new();
        let early_x = early.then(|| cx.symbol(key, w)).transpose()?;
        let y = cx.symbol("y", w)?;
        let t = cx.symbol("t", w)?;
        let mut base = cx.add(y, t)?;
        if wide {
            // Force the guard to hit a membership bit of a three-input
            // decoder, where the compact summary is no longer exact.
            let bit = Inputs::symbol(early_x.unwrap().index()).mask();
            let third = (0..256)
                .map(|i| cx.symbol(format!("u{i}"), w).unwrap())
                .find(|e| Inputs::symbol(e.index()).mask() == bit)
                .unwrap();
            base = cx.add(base, third)?;
        }
        let mask = cx.constant_u64(w, 3)?;
        let miss = cx.constant_u64(w, 465435)?;
        let mut arms = Vec::new();
        for i in 0..96 {
            let mut v = base;
            for j in 0..32 {
                let k = cx.constant_u64(w, 0x5523 + 1536 * i + 24 * j)?;
                v = if j % 2 == 0 {
                    cx.mul(v, k)?
                } else {
                    cx.add(v, k)?
                };
            }
            arms.push(cx.and(v, mask)?);
        }
        let x = match early_x {
            Some(x) => x,
            None => cx.symbol(key, w)?,
        };
        let small = cx.cmp(CmpOpExt::Ult, x, mask)?;
        let mut target = miss;
        for (i, arm) in arms.into_iter().enumerate() {
            let value = cx.select(small, arm, miss)?;
            let enabled = cx.symbol(format!("f{i}"), Width::W1)?;
            target = cx.select(enabled, value, target)?;
        }
        assert_eq!(
            numbers(cx.enumerate_values(target, 5)?),
            Some(vec![0, 1, 2, 3, 465435]),
            "symbol {key}, early {early}"
        );
    }
    Ok(())
}

#[test]
fn genuine_three_input_guard_refines_a_deep_decoder() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::new(3)?;
    let [x, y, z] = ["x", "y", "z"].map(|s| cx.symbol(s, w).unwrap());
    let zero = cx.zero(w)?;
    let three = cx.constant_u64(w, 3)?;
    let equal = cx.eq(x, y)?;
    let z_zero = cx.eq(z, zero)?;
    let guard = cx.and(equal, z_zero)?;
    let difference = cx.sub(x, y)?;
    let mut arm = cx.xor(difference, z)?;
    for _ in 0..16 {
        arm = cx.add(arm, three)?;
        arm = cx.xor(arm, three)?;
    }
    let wide = cx.zext(arm, Width::W8)?;
    let miss = cx.constant_u64(Width::W8, 221)?;
    let target = cx.select(guard, wide, miss)?;
    assert_eq!(numbers(cx.enumerate_values(target, 2)?), Some(vec![0, 221]));
    Ok(())
}
