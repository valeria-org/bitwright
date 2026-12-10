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
