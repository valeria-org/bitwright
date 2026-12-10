use bitwright::{BitVec, ConcreteArray, Context, SymbolKey, View, Width};

#[test]
fn read_through_a_possible_alias_keeps_the_newest_write() {
    let mut cx = Context::new();
    let w = Width::new(2).unwrap();
    let a = cx.array_symbol("a", w, Width::W1).unwrap();
    let i = cx.symbol("i", w).unwrap();
    let j = cx.symbol("j", w).unwrap();
    let k = cx.symbol("k", w).unwrap();
    let x = cx.symbol("x", Width::W1).unwrap();
    let y = cx.symbol("y", Width::W1).unwrap();
    let one = cx.one(w).unwrap();
    let next = cx.add(i, one).unwrap();
    let first = cx.array_store(a, i, x).unwrap();
    let other = cx.array_store(first, next, y).unwrap();
    let last = cx.array_store(other, j, y).unwrap();
    let read = cx.array_select(last, i).unwrap();
    let aliases = cx.eq(i, j).unwrap();
    let expected = cx.select(aliases, y, x).unwrap();
    assert_eq!(read, expected);

    let same_value = cx.array_store(other, j, x).unwrap();
    assert_eq!(cx.array_select(same_value, i).unwrap(), x);
    let filled = cx.array_const(w, x).unwrap();
    let filled_update = cx.array_store(filled, j, y).unwrap();
    assert_eq!(cx.array_select(filled_update, i).unwrap(), expected);

    // Two unresolved stores retain the original read, including the newest value.
    let twice = cx.array_store(last, k, x).unwrap();
    let unresolved = cx.array_select(twice, i).unwrap();
    assert!(
        matches!(cx.view(unresolved).unwrap(), View::ArraySelect { array, .. } if array == twice)
    );
    for iv in 0..4 {
        for jv in 0..4 {
            for kv in 0..4 {
                for xv in [false, true] {
                    for yv in [false, true] {
                        let env = [
                            (SymbolKey::from("i"), BitVec::wrapping_from_u64(w, iv)),
                            (SymbolKey::from("j"), BitVec::wrapping_from_u64(w, jv)),
                            (SymbolKey::from("k"), BitVec::wrapping_from_u64(w, kv)),
                            (SymbolKey::from("x"), BitVec::from_bool(xv)),
                            (SymbolKey::from("y"), BitVec::from_bool(yv)),
                        ];
                        let latest = if iv == jv { yv } else { xv };
                        let values = cx
                            .eval_with_arrays(&[read, unresolved], &env[..], &[])
                            .unwrap();
                        assert_eq!(
                            values,
                            [
                                BitVec::from_bool(latest),
                                BitVec::from_bool(if iv == kv { xv } else { latest })
                            ]
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn read_lookahead_keeps_the_possible_alias_at_its_limit() {
    let mut cx = Context::new();
    let w = Width::W8;
    let a = cx.array_symbol("a", w, w).unwrap();
    let i = cx.symbol("i", w).unwrap();
    let j = cx.symbol("j", w).unwrap();
    let old = cx.constant_u64(w, 11).unwrap();
    let new = cx.constant_u64(w, 22).unwrap();
    let mut stores = cx.array_store(a, i, old).unwrap();
    for k in 1..=16 {
        let offset = cx.constant_u64(w, k).unwrap();
        let disjoint = cx.add(i, offset).unwrap();
        stores = cx.array_store(stores, disjoint, new).unwrap();
    }
    let possible = cx.array_store(stores, j, new).unwrap();
    let one = cx.one(w).unwrap();
    let next = cx.add(i, one).unwrap();
    let outer = cx.array_store(possible, next, old).unwrap();
    let read = cx.array_select(outer, i).unwrap();
    assert!(matches!(cx.view(read).unwrap(), View::ArraySelect { array, .. } if array == possible));
    for (jv, expected) in [(255, 22), (0, 11)] {
        let env = [
            (SymbolKey::from("i"), BitVec::ones(w)),
            (SymbolKey::from("j"), BitVec::wrapping_from_u64(w, jv)),
        ];
        assert_eq!(
            cx.eval_with_arrays(&[read], &env[..], &[]).unwrap()[0].to_u64(),
            Some(expected)
        );
    }
}

#[test]
fn comparing_an_update_with_its_base_observes_the_written_cell() {
    let mut cx = Context::new();
    let w = Width::new(2).unwrap();
    let a = cx.array_symbol("a", w, Width::W1).unwrap();
    let i = cx.symbol("i", w).unwrap();
    let x = cx.symbol("x", Width::W1).unwrap();
    let stored = cx.array_store(a, i, x).unwrap();
    let same = cx.array_eq(a, stored).unwrap();
    let old = cx.array_select(a, i).unwrap();
    assert_eq!(same, cx.eq(old, x).unwrap());
    assert_eq!(same, cx.array_eq(stored, a).unwrap());
    for table in 0..16 {
        let mut array = ConcreteArray::constant(w, BitVec::from_bool(false));
        for address in 0..4 {
            array = array.store(
                BitVec::wrapping_from_u64(w, address),
                BitVec::from_bool((table >> address) & 1 == 1),
            );
        }
        let arrays = [(SymbolKey::from("a"), array)];
        for address in 0..4 {
            for xv in [false, true] {
                let env = [
                    (SymbolKey::from("i"), BitVec::wrapping_from_u64(w, address)),
                    (SymbolKey::from("x"), BitVec::from_bool(xv)),
                ];
                let result = cx.eval_with_arrays(&[same], &env[..], &arrays).unwrap();
                assert_eq!(
                    result,
                    [BitVec::from_bool(xv == ((table >> address) & 1 == 1))]
                );
            }
        }
    }
}

#[test]
fn concrete_evaluation_keeps_sibling_versions_and_shared_reads_independent() {
    let mut cx = Context::new();
    let w = Width::W8;
    let zero = cx.zero(w).unwrap();
    let a = cx.array_const(w, zero).unwrap();
    let mut common = a;
    for address in 0..96 {
        let at = cx.constant_u64(w, address).unwrap();
        let value = cx.constant_u64(w, address + 1).unwrap();
        common = cx.array_store(common, at, value).unwrap();
    }
    let at = cx.constant_u64(w, 13).unwrap();
    let other = cx.constant_u64(w, 99).unwrap();
    let left = cx.array_store(common, at, zero).unwrap();
    let right = cx.array_store(common, at, other).unwrap();
    let c = cx.symbol("c", Width::W1).unwrap();
    let i = cx.symbol("i", w).unwrap();
    let picked = cx.array_ite(c, left, right).unwrap();
    let reads = [common, left, right, picked].map(|a| cx.array_select(a, i).unwrap());
    for take_left in [false, true] {
        let env = [
            (SymbolKey::from("c"), BitVec::from_bool(take_left)),
            (SymbolKey::from("i"), BitVec::wrapping_from_u64(w, 13)),
        ];
        let expected = if take_left { 0 } else { 99 };
        assert_eq!(
            cx.eval_with_arrays(&reads, &env[..], &[]).unwrap(),
            [14, 0, 99, expected].map(|v| BitVec::wrapping_from_u64(w, v))
        );
        let whole = cx.eval_array(picked, &env[..], &[]).unwrap();
        for address in 0..=96 {
            let value = match address {
                13 => expected,
                96 => 0,
                _ => address + 1,
            };
            assert_eq!(
                whole.get(&BitVec::wrapping_from_u64(w, address)).to_u64(),
                Some(value)
            );
        }
    }
}

#[test]
fn nested_array_sorts_survive_fork_rollback_and_clear() {
    let mut cx = Context::new();
    let w = Width::new(257).unwrap();
    let a = cx.array_symbol("a", w, Width::W8).unwrap();
    let b = cx.array_symbol("b", w, Width::W8).unwrap();
    let cond = cx.symbol("c", Width::W1).unwrap();
    let shared = cx.array_ite(cond, a, b).unwrap();
    let checkpoint = cx.checkpoint();
    let mut branch = shared;
    for _ in 0..4096 {
        branch = cx.array_ite(cond, branch, a).unwrap();
    }
    assert_eq!(cx.array_sort(branch).unwrap(), (w, Width::W8));
    assert_eq!(cx.fork().array_sort(branch).unwrap(), (w, Width::W8));
    cx.rollback(checkpoint).unwrap();
    assert_eq!(cx.array_sort(shared).unwrap(), (w, Width::W8));
    for _ in 0..2 {
        let a = cx.array_symbol("narrow_a", Width::W1, w).unwrap();
        let b = cx.array_symbol("narrow_b", Width::W1, w).unwrap();
        let c = cx.symbol("narrow_c", Width::W1).unwrap();
        let choice = cx.array_ite(c, a, b).unwrap();
        assert_eq!(cx.array_sort(choice).unwrap(), (Width::W1, w));
        cx.clear();
    }
}
