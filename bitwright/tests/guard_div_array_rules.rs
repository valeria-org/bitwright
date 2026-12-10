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
fn strict_unsigned_order_specializes_division_and_containment_specializes_subtraction() {
    let eng = Engine::deobfuscate();
    for bits in [1, 4, 65, 512] {
        let w = Width::new(bits).unwrap();
        let options = ParseOptions::width(w);
        for (src, want) in [
            ("select(udiv(x,y)==0, urem(x,y), x)", "x"),
            ("select(x <u y, udiv(x,y), 0)", "0"),
            ("select(y <=u x, x+1, urem(x,y)+1)", "x+1"),
            ("select((x&y)==y, x-y, x^y)", "x^y"),
            ("select(x!=(y|x), x^y, x-y)", "x^y"),
        ] {
            let mut cx = Context::new();
            let expr = cx.parse(src, &options).unwrap();
            let expected = cx.parse(want, &options).unwrap();
            let expected = eng.simplify(&mut cx, expected).unwrap().expr;
            let out = eng.simplify(&mut cx, expr).unwrap().expr;
            if bits == 1 {
                // One-bit subtraction and XOR are equivalent single operations.
                assert!(!matches!(cx.view(out).unwrap(), View::Select { .. }));
                for x in [false, true] {
                    for y in [false, true] {
                        let env = [
                            (SymbolKey::from("x"), BitVec::from_bool(x)),
                            (SymbolKey::from("y"), BitVec::from_bool(y)),
                        ];
                        let values = cx.eval(&[out, expected], &env[..]).unwrap();
                        assert_eq!(values[0], values[1], "{src}: x={x} y={y}");
                    }
                }
            } else {
                assert_eq!(out, expected, "W{bits} {src}: {}", cx.display(out));
            }
        }
    }

    // Include equality, zero divisors, signed-order counterexamples and borrowing
    // in the opposite subtraction direction. Each expected value uses native arithmetic.
    let mut cx = Context::new();
    let w = Width::W4;
    let options = ParseOptions::width(w);
    let mut exprs = Vec::new();
    for src in [
        "select(x <=u y, urem(x,y), x)",
        "select(x <=u y, udiv(x,y), 0)",
        "select(x <s y, udiv(x,y), 0)",
        "select((x & y)==y, y-x, x^y)",
        "select((x & y)!=y, x-y, x^y)",
        "select(x <u y, 0, urem(x,y))",
    ] {
        let e = cx.parse(src, &options).unwrap();
        exprs.push(eng.simplify(&mut cx, e).unwrap().expr);
    }
    for x in 0u64..16 {
        for y in 0u64..16 {
            let env = [
                (SymbolKey::from("x"), BitVec::wrapping_from_u64(w, x)),
                (SymbolKey::from("y"), BitVec::wrapping_from_u64(w, y)),
            ];
            let q = x.checked_div(y).unwrap_or(15);
            let r = x.checked_rem(y).unwrap_or(x);
            let expected = [
                if x <= y { r } else { x },
                if x <= y { q } else { 0 },
                if (x ^ 8) < (y ^ 8) { q } else { 0 },
                if x & y == y { y.wrapping_sub(x) } else { x ^ y },
                if x & y != y { x.wrapping_sub(y) } else { x ^ y },
                if x < y { 0 } else { r },
            ]
            .map(|v| BitVec::wrapping_from_u64(w, v));
            assert_eq!(cx.eval(&exprs, &env[..]).unwrap(), expected, "x={x} y={y}");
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
            ("select(((y&m)==y) & ((m&x)==m), x|y, x)", "x"),
            ("select(((y&m)==y) & ((m&x)==m), x-y, x^y)", "x^y"),
            ("select(((y&m)==y) & ((x&m)==0), x+y, x|y)", "x|y"),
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
fn mask_chains_preserve_the_direction_of_each_edge() {
    let mut cx = Context::new();
    let w = Width::new(3).unwrap();
    let o = ParseOptions::width(w);
    let eng = Engine::deobfuscate();
    let mut results = Vec::new();
    for src in [
        "select(((y&m)==y) & ((m&x)==m), x-y, m)",
        "select(((y&m)==y) & ((x&m)==x), x-y, m)",
        "select(((m&y)==m) & ((m&x)==0), x+y, m)",
        "select(((y&m)==y) & ((m&x)==0), x+y, m)",
    ] {
        let expr = cx.parse(src, &o).unwrap();
        results.push(eng.simplify(&mut cx, expr).unwrap().expr);
    }
    for x in 0u64..8 {
        for y in 0u64..8 {
            for m in 0u64..8 {
                let env = [
                    (SymbolKey::from("x"), BitVec::wrapping_from_u64(w, x)),
                    (SymbolKey::from("y"), BitVec::wrapping_from_u64(w, y)),
                    (SymbolKey::from("m"), BitVec::wrapping_from_u64(w, m)),
                ];
                let expected = [
                    if y & m == y && m & x == m {
                        x.wrapping_sub(y)
                    } else {
                        m
                    },
                    if y & m == y && x & m == x {
                        x.wrapping_sub(y)
                    } else {
                        m
                    },
                    if m & y == m && m & x == 0 { x + y } else { m },
                    if y & m == y && m & x == 0 { x + y } else { m },
                ]
                .map(|v| BitVec::wrapping_from_u64(w, v));
                assert_eq!(
                    cx.eval(&results, &env[..]).unwrap(),
                    expected,
                    "x={x} y={y} m={m}"
                );
            }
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
