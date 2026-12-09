//! Division predicates, symbolic mask guards, and native array updates.
use bitwright::engine::Engine;
use bitwright::{BitVec, Context, ParseOptions, SymbolKey, View, Width};

#[test]
fn unsigned_division_predicates_include_the_zero_divisor() {
    for bits in [1, 4, 8, 64, 129, 512] {
        let w = Width::new(bits).unwrap();
        let o = ParseOptions::width(w);
        let mut cx = Context::new();
        for (src, want) in [
            ("urem(0,y)", "0"),
            ("udiv(x,y) == 0", "x <u y"),
            ("0 != udiv(x,y)", "y <=u x"),
            ("urem(x,y) == x", "x <=u x-y"),
            ("x != urem(x,y)", "x-y <u x"),
        ] {
            let expr = cx.parse(src, &o).unwrap();
            assert_eq!(expr, cx.parse(want, &o).unwrap(), "{bits}: {src}");
        }
        for (src, want) in [
            ("(udiv(x,y) == 0) | (urem(x,y) != x)", "y != 0"),
            ("(urem(x,y) == x) & (udiv(x,y) != 0)", "y == 0"),
        ] {
            let compound = cx.parse(src, &o).unwrap();
            let simplified = Engine::deobfuscate()
                .simplify(&mut cx, compound)
                .unwrap()
                .expr;
            let want = cx.parse(want, &o).unwrap();
            assert_eq!(simplified, want, "{bits}: {}", cx.display(simplified));
        }
    }
    let mut cx = Context::new();
    let w = Width::W4;
    let o = ParseOptions::width(w);
    let quotient_zero = cx.parse("udiv(x,y)==0", &o).unwrap();
    let unchanged_remainder = cx.parse("urem(x,y)==x", &o).unwrap();
    for x in 0..16 {
        for y in 0..16 {
            let env = [
                (SymbolKey::from("x"), BitVec::wrapping_from_u64(w, x)),
                (SymbolKey::from("y"), BitVec::wrapping_from_u64(w, y)),
            ];
            let out = cx
                .eval(&[quotient_zero, unchanged_remainder], &env[..])
                .unwrap();
            let q = if y == 0 { 15 } else { x / y };
            let r = if y == 0 { x } else { x % y };
            assert_eq!(out, [BitVec::from_bool(q == 0), BitVec::from_bool(r == x)]);
        }
    }
}

#[test]
fn masks_simplify_only_where_their_relationship_holds() {
    let eng = Engine::deobfuscate();
    for bits in [4, 8, 129, 512] {
        let o = ParseOptions::width(Width::new(bits).unwrap());
        for (src, want) in [
            ("select((x & m) == m, x | m, x)", "x"),
            ("select(x != (x | m), m, x & m)", "m"),
            ("select((x & m) == 0, x + m, x | m)", "x | m"),
            ("select((x & m) != 0, x | m, x ^ m)", "x | m"),
            (
                "select(((x+y) & m) == 0, (x+y) + m, (x+y) | m)",
                "(x+y) | m",
            ),
        ] {
            let mut cx = Context::new();
            let before = cx.parse(src, &o).unwrap();
            let want = cx.parse(want, &o).unwrap();
            let out = eng.simplify(&mut cx, before).unwrap().expr;
            assert_eq!(out, want, "W{bits} {src}: {}", cx.display(out));
        }
    }
    // A nonzero intersection alone implies neither containment nor disjointness.
    let mut cx = Context::new();
    let w = Width::W4;
    let src = "select((x & m) != 0, x + m, x | m)";
    let e = cx.parse(src, &ParseOptions::width(w)).unwrap();
    let out = eng.simplify(&mut cx, e).unwrap().expr;
    for x in 0..16 {
        for m in 0..16 {
            let env = [
                (SymbolKey::from("x"), BitVec::wrapping_from_u64(w, x)),
                (SymbolKey::from("m"), BitVec::wrapping_from_u64(w, m)),
            ];
            let expected = if x & m != 0 { x + m } else { x | m };
            assert_eq!(
                cx.eval(&[out], &env[..]).unwrap()[0],
                BitVec::wrapping_from_u64(w, expected)
            );
        }
    }
}

#[test]
fn array_updates_use_the_common_base_and_modular_offsets() {
    for bits in [1, 4, 64, 129, 512] {
        let w = Width::new(bits).unwrap();
        let mut cx = Context::new();
        let a = cx.array_symbol("A", w, Width::W8).unwrap();
        let b = cx.array_symbol("B", w, Width::W8).unwrap();
        let i = cx.symbol("i", w).unwrap();
        let j = cx.symbol("j", w).unwrap();
        let x = cx.symbol("x", Width::W8).unwrap();
        let y = cx.symbol("y", Width::W8).unwrap();
        let inc = cx.constant(&BitVec::one(w)).unwrap();
        let dec = cx.constant(&BitVec::ones(w)).unwrap();
        let offset = cx.add(i, inc).unwrap();
        let wrapped = cx.add(offset, dec).unwrap();
        let ax = cx.array_store(a, i, x).unwrap();
        let ay = cx.array_store(a, wrapped, y).unwrap();
        let same = cx.array_eq(ax, ay).unwrap();
        assert_eq!(same, cx.eq(x, y).unwrap());
        let next = cx.array_store(ax, offset, y).unwrap();
        assert_eq!(cx.array_select(next, wrapped).unwrap(), x);
        let far = cx.array_store(a, offset, y).unwrap();
        let read = cx.array_select(far, i).unwrap();
        assert_eq!(read, cx.array_select(a, i).unwrap());
        let other = cx.array_store(b, i, y).unwrap();
        let diff_base = cx.array_eq(ax, other).unwrap();
        assert!(matches!(cx.view(diff_base).unwrap(), View::ArrayEq(..)));
        let unknown = cx.array_select(next, j).unwrap();
        assert!(matches!(
            cx.view(unknown).unwrap(),
            View::ArraySelect { .. }
        ));
    }
}

#[test]
fn the_array_offset_cutoff_preserves_unresolved_bases() {
    let mut cx = Context::new();
    let w = Width::W8;
    let a = cx.array_symbol("A", w, w).unwrap();
    let i = cx.symbol("i", w).unwrap();
    let j = cx.symbol("j", w).unwrap();
    let one = cx.constant_u64(w, 1).unwrap();
    let (mut write, mut read) = (i, j);
    for _ in 0..32 {
        write = cx.add(write, one).unwrap();
        read = cx.add(read, one).unwrap();
    }
    let stored = cx.array_store(a, write, one).unwrap();
    let result = cx.array_select(stored, read).unwrap();
    for j in [7, 8] {
        let env = [
            (SymbolKey::from("i"), BitVec::wrapping_from_u64(w, 7)),
            (SymbolKey::from("j"), BitVec::wrapping_from_u64(w, j)),
        ];
        let value = cx.eval_with_arrays(&[result], &env[..], &[]).unwrap()[0];
        assert_eq!(value.to_u64(), Some(u64::from(j == 7)));
    }
}
