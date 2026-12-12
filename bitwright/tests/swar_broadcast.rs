//! SWAR bit copies, population counts and per-lane selection. A malformed
//! mask can turn independent copies into a carry-producing multiplication.

mod common;

use bitwright::engine::{Engine, Phase, Strategy};
use bitwright::{BinOp, BitVec, Context, Expr, UnOp, Width};
use common::{Canonical, Rng};

fn mux(cx: &mut Context, a: Expr, b: Expr, mask: Expr) -> Expr {
    let delta = cx.bin(BinOp::Xor, a, b).unwrap();
    let selected = cx.bin(BinOp::And, delta, mask).unwrap();
    cx.bin(BinOp::Xor, b, selected).unwrap()
}

fn check(bits: u16, stride: u16, scale: u64, overlap: bool) {
    let mut cx = Context::new();
    let w = Width::new(bits).unwrap();
    let bv = |v| BitVec::wrapping_from_u64(w, v);
    let x = cx.symbol("x", w).unwrap();
    let y = cx.symbol("y", w).unwrap();
    let z = cx.symbol("z", w).unwrap();
    let mut limbs = [0u64; 8];
    for lane in 0..bits / stride {
        let i = usize::from(lane * stride);
        limbs[i / 64] |= 1 << (i % 64);
    }
    // Move one marker into its neighbour's lane. The marker count stays
    // unchanged, so checking that count alone cannot identify the overlap.
    let bad = 1u64 << (scale & !1).trailing_zeros();
    if overlap {
        limbs[0] ^= (1u64 << stride) | bad;
    }
    let mask = cx
        .constant(&BitVec::wrapping_from_limbs(w, &limbs))
        .unwrap();
    let k = cx.constant(&bv(scale)).unwrap();
    let expand = |cx: &mut Context, input| {
        let field = cx.bin(BinOp::And, input, mask).unwrap();
        cx.bin(BinOp::Mul, field, k).unwrap()
    };
    let a = expand(&mut cx, x);
    let b = expand(&mut cx, y);
    let selector = expand(&mut cx, z);
    let mut cases = Vec::new();
    for op in [BinOp::And, BinOp::Or, BinOp::Xor] {
        let pair = cx.bin(op, a, b).unwrap();
        let raw = cx.bin(op, x, y).unwrap();
        cases.push((pair, expand(&mut cx, raw)));
    }
    let pop = cx.un(UnOp::Popcnt, a).unwrap();
    let input = cx.bin(BinOp::And, x, mask).unwrap();
    let count = cx.un(UnOp::Popcnt, input).unwrap();
    let copies = cx.constant(&bv(u64::from(scale.count_ones()))).unwrap();
    cases.push((pop, cx.bin(BinOp::Mul, count, copies).unwrap()));
    let raw = mux(&mut cx, x, y, z);
    cases.push((mux(&mut cx, a, b, selector), expand(&mut cx, raw)));
    let engine = Engine::builder()
        .builtin()
        .strategy(Strategy::new("broadcast", vec![Phase::Bitwise]))
        .build()
        .unwrap();
    let mut rng = Rng(0x5a5a_a5a5);
    for (original, factored) in cases {
        let out = engine.simplify(&mut cx, original).unwrap().expr;
        if !overlap && original == pop {
            assert_ne!(out, original, "popcount at width {bits}");
        } else if !overlap {
            assert!(
                cx.tree_size(out).unwrap() < cx.tree_size(original).unwrap(),
                "{}",
                cx.display(out)
            );
        }
        let reference = Canonical::new(&mut cx, &[original, out, factored]);
        let mut disagreed = false;
        for (vx, vy, vz) in [
            (bv(1), bv(bad), bv(1)),
            (bv(1 + bad), bv(0), bv(bad)),
            (BitVec::ones(w), BitVec::zero(w), BitVec::ones(w)),
            (rng.bitvec(w), rng.bitvec(w), rng.bitvec(w)),
        ] {
            let env = [("x".into(), vx), ("y".into(), vy), ("z".into(), vz)];
            let v = reference.eval(&env, &[]);
            assert_eq!(v[0], v[1], "{bits} bits: {}", cx.display(original));
            disagreed |= v[0] != v[2];
        }
        assert_eq!(disagreed, overlap, "{}", cx.display(original));
    }
}

#[test]
fn disjoint_and_overlapping_broadcasts() {
    for (bits, stride, scale) in [
        (16, 8, 255),
        (128, 5, 21),
        (257, 17, 0x1ffff),
        (512, 8, 255),
    ] {
        for overlap in [false, true] {
            check(bits, stride, scale, overlap);
        }
    }
}

#[test]
fn truncated_last_copy_does_not_count_twice() {
    let w = Width::new(129).unwrap();
    let mut cx = Context::new();
    let x = cx.symbol("x", w).unwrap();
    let mask = cx
        .constant(&BitVec::wrapping_from_limbs(w, &[1, 0, 1]))
        .unwrap();
    let field = cx.bin(BinOp::And, x, mask).unwrap();
    let k = cx.constant(&BitVec::wrapping_from_u64(w, 3)).unwrap();
    let packed = cx.bin(BinOp::Mul, field, k).unwrap();
    let pop = cx.un(UnOp::Popcnt, packed).unwrap();
    let out = Engine::standard().simplify(&mut cx, pop).unwrap().expr;
    let reference = Canonical::new(&mut cx, &[pop, out]);
    for (input, total) in [
        (BitVec::smin(w), 1),
        (BitVec::one(w), 2),
        (BitVec::ones(w), 3),
    ] {
        let v = reference.eval(&[("x".into(), input)], &[]);
        assert_eq!(v[0], v[1]);
        assert_eq!(common::from_ref(&v[0]).to_u64(), Some(total));
    }
}
