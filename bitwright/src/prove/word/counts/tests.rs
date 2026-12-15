use super::*;
use crate::engine::Clock;
use crate::prove::{Config, word};
use crate::{FnEnv, SymbolKey};

/// Generate an independent sequence of tested bits in rank order.
fn chain(cx: &mut Context, word: u32, order: &[u16], width: u16, zero: u16) -> u32 {
    let w = Width::new(width).unwrap();
    let mut result = cx
        .mk_const(&BitVec::wrapping_from_u64(w, zero.into()))
        .unwrap();
    for (rank, &bit) in order.iter().enumerate().rev() {
        let c = cx.c_extract(word, bit, 1).unwrap();
        let k = cx
            .mk_const(&BitVec::wrapping_from_u64(w, rank as u64))
            .unwrap();
        result = cx.c_select(c, k, result).unwrap();
    }
    result
}

fn recognize(cx: &Context, id: u32) -> Option<Count> {
    let mut meter = Meter::new(Budget::fuel(2048), None);
    Scan {
        cx,
        meter: &mut meter,
    }
    .count(id)
}

#[test]
fn scans_preserve_rank_width_direction_and_saturation() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W8).unwrap().index();
    for (lo, len) in [(0, 8), (1, 6), (2, 3)] {
        for high in [false, true] {
            let mut order: Vec<_> = (lo..lo + len).collect();
            if high {
                order.reverse();
            }
            for output in [2, 3, 4, 8, 12] {
                for zero in [len, len - 1] {
                    let original = chain(&mut cx, x, &order, output, zero);
                    let count = recognize(&cx, original);
                    if zero < MIN_BITS || zero >= 1 << output {
                        // An unrepresentable full rank must never be
                        // mistaken for a full-width ordinary count.
                        assert!(count.is_none());
                        continue;
                    }
                    let count = count.unwrap();
                    assert_eq!(count.len, zero);
                    assert_eq!(count.lo, if high { lo + len - zero } else { lo });
                    let compact = count.emit(&mut cx, output).unwrap();
                    for x in 0..256 {
                        let env =
                            FnEnv(|_: &SymbolKey, w: Width| Some(BitVec::wrapping_from_u64(w, x)));
                        let v = cx.eval_ids(&[original, compact], &env).unwrap();
                        assert_eq!(v[0], v[1]);
                    }
                }
            }
        }
    }
}

#[test]
fn bad_zero_gaps_and_mixed_sources_are_declined_before_building() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W8).unwrap().index();
    let y = cx.symbol("y", Width::W8).unwrap().index();
    let order: Vec<_> = (0..8).collect();
    let good = chain(&mut cx, x, &order, 8, 8);
    let mut mixed = chain(&mut cx, y, &order, 8, 8);
    let n = cx.node(mixed);
    let wrong = cx.c_extract(x, 0, 1).unwrap();
    mixed = cx.c_select(wrong, n.b, n.c).unwrap();
    for bad in [
        mixed,
        chain(&mut cx, x, &order, 8, 9),
        chain(&mut cx, x, &[0, 1, 3, 4], 8, 4),
        chain(&mut cx, x, &[0, 1, 1, 3], 8, 4),
    ] {
        let claim = cx.c_cmp(CmpOp::Ne, good, bad).unwrap();
        let before = cx.len();
        let mut a = Allowance::new(Budget::default());
        let verdict = word::constant(&mut cx, claim, &Config::default(), &mut a, None).unwrap();
        assert_eq!(verdict, None);
        assert!(a.spent().pass_work > 0);
        assert_eq!(a.spent().new_nodes, 0);
        assert_eq!(cx.len(), before);
    }
}

fn product(cx: &mut Context) -> u32 {
    let x = cx.symbol("x", Width::W64).unwrap().index();
    let y = cx.symbol("y", Width::W64).unwrap().index();
    let xy = cx.c_bin(BinOp::Mul, x, y).unwrap();
    let order: Vec<_> = (0..64).collect();
    let a = chain(cx, x, &order, 64, 64);
    let b = chain(cx, y, &order, 64, 64);
    let p = chain(cx, xy, &order, 64, 64);
    let sum = cx.c_bin(BinOp::Add, a, b).unwrap();
    let max = cx.mk_const_u64(64, 64).unwrap();
    let below = cx.c_cmp(CmpOp::Ule, max, sum).unwrap();
    let bounded = cx.c_select(below, max, sum).unwrap();
    cx.c_cmp(CmpOp::Ne, p, bounded).unwrap()
}

#[test]
fn harvested_product_respects_the_shared_trial_allowance() {
    let mut cx = Context::new();
    let query = product(&mut cx);
    let cfg = Config::default();
    assert!(cx.meta[query as usize].tree > 1024);
    let initial = cx.len();
    let fuel = Budget::fuel(2048 * 16);
    for limit in [
        fuel.with_pass_work(2048),
        fuel.with_candidates(0),
        fuel.with_rewrites(0),
        fuel.with_new_nodes(0),
        fuel.with_node_visits(0),
    ] {
        let mut a = Allowance::new(limit);
        assert_eq!(
            word::constant(&mut cx, query, &cfg, &mut a, None).unwrap(),
            None
        );
        assert_eq!(a.spent().min(&limit), a.spent());
        assert_eq!(cx.len(), initial);
    }
    for disabled in [cfg.with_simplify(false), cfg.with_certificate(true)] {
        let mut a = Allowance::new(fuel);
        assert_eq!(
            word::constant(&mut cx, query, &disabled, &mut a, None).unwrap(),
            None
        );
        assert_eq!(a.spent(), Budget::ZERO);
    }
    let mut a = Allowance::new(fuel);
    assert_eq!(
        word::constant(&mut cx, query, &cfg, &mut a, None).unwrap(),
        Some(false)
    );
    let used = a.spent();
    assert!(used.pass_work > 0 && used.new_nodes > 0);
    assert_eq!(used.min(&Budget::fuel(2048)), used);
}

#[test]
fn a_deadline_during_recognition_does_not_consume_the_original_assertion() {
    struct Ticks(core::cell::Cell<u64>);
    impl Clock for Ticks {
        fn now_ticks(&self) -> u64 {
            let now = self.0.get();
            self.0.set(now + 1);
            now
        }
    }
    let mut cx = Context::new();
    let query = product(&mut cx);
    let before = cx.len();
    let clock = Ticks(core::cell::Cell::new(0));
    let deadline = Deadline::new(&clock, 50).with_check_every(1);
    let mut a = Allowance::new(Budget::default());
    let cfg = Config::default();
    let roots = [cx.handle(query)];
    assert!(
        word::early_core(&mut cx, &roots, &cfg, &mut a, Some(deadline))
            .unwrap()
            .is_none()
    );
    assert!(a.spent().pass_work > 0);
    assert_eq!(cx.len(), before);
    assert_eq!(
        word::early_core(&mut cx, &roots, &cfg, &mut a, None).unwrap(),
        Some(vec![0])
    );
}

/// A balanced network of masked, inverted tests over bits [61,68).
/// Prefix tests revisit earlier bits established zero by the path.
fn balanced(cx: &mut Context, x: u32, a: u16, b: u16, high: bool, prefix: bool) -> u32 {
    if b == a + 1 {
        return cx.mk_const_u64(3, a.into()).unwrap();
    }
    let cut = (a + b) / 2;
    let hit = balanced(cx, x, a, cut, high, prefix);
    let miss = balanced(cx, x, cut, b, high, prefix);
    let start = if prefix { 0 } else { a };
    let lo = if high { 68 - cut } else { 61 + start };
    let bits = ((1u128 << (cut - start)) - 1) << lo;
    let mask = cx.constant_u128(Width::W128, bits).unwrap().index();
    let masked = cx.c_bin(BinOp::And, x, mask).unwrap();
    let zero = cx.zero(Width::W128).unwrap().index();
    let empty = cx.c_cmp(CmpOp::Eq, masked, zero).unwrap();
    cx.c_select(empty, miss, hit).unwrap()
}

#[test]
fn masked_trees_cross_limb_boundaries_and_require_any_set_bit() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W128).unwrap().index();
    for high in [false, true] {
        for prefix in [false, true] {
            let tree = balanced(&mut cx, x, 0, 8, high, prefix);
            let count = recognize(&cx, tree).unwrap();
            assert_eq!((count.word, count.lo, count.len), (x, 61, 7));
            let compact = count.emit(&mut cx, 3).unwrap();
            for bits in 0..128 {
                let env = FnEnv(|_: &SymbolKey, w: Width| {
                    Some(BitVec::wrapping_from_u128(w, bits << 61))
                });
                let values = cx.eval_ids(&[tree, compact], &env).unwrap();
                assert_eq!(values[0], values[1]);
            }
            let branch = cx.node(tree);
            let comparison = cx.node(branch.a);
            let mask = cx.node(comparison.a).b;
            let all = cx.c_cmp(CmpOp::Eq, comparison.a, mask).unwrap();
            let changed = cx.c_select(all, branch.c, branch.b).unwrap();
            assert!(recognize(&cx, changed).is_none());
        }
    }
}

#[test]
fn sign_tests_and_shift_fill_are_distinct_from_nonzero() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W8).unwrap().index();
    let zero = cx.mk_const_u64(8, 0).unwrap();
    let positive = cx.c_cmp(CmpOp::Slt, zero, x).unwrap();
    let shift = cx.mk_const_u64(8, 5).unwrap();
    let shifted = cx.c_bin(BinOp::AShr, x, shift).unwrap();
    let fill = cx.c_extract(shifted, 3, 1).unwrap();
    let mut meter = Meter::new(Budget::default(), None);
    let mut scan = Scan {
        cx: &cx,
        meter: &mut meter,
    };
    assert!(scan.test(positive).is_none());
    assert!(scan.test(fill).is_none());
    // An interval that includes the real sign bit can ignore its copies.
    let covered = scan.project(shifted, 1, 7, true).unwrap();
    assert_eq!((covered.word, covered.lo, covered.hi), (x, 6, 8));
    let mut result = cx.mk_const_u64(8, 8).unwrap();
    for i in (0..8).rev() {
        let amount = cx.mk_const_u64(8, 7 - i).unwrap();
        let top = cx.c_bin(BinOp::Shl, x, amount).unwrap();
        let clear = cx.c_cmp(CmpOp::Sle, zero, top).unwrap();
        let rank = cx.mk_const_u64(8, i).unwrap();
        result = cx.c_select(clear, result, rank).unwrap();
    }
    let found = recognize(&cx, result).unwrap();
    assert_eq!(
        (found.op, found.word, found.lo, found.len),
        (UnOp::Ctz, x, 0, 8)
    );
}

#[test]
fn clipping_alone_is_not_a_lowered_count() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W64).unwrap().index();
    let y = cx.symbol("y", Width::W64).unwrap().index();
    let xy = cx.c_bin(BinOp::Mul, x, y).unwrap();
    let p = cx.c_un(UnOp::Ctz, xy).unwrap();
    let a = cx.c_un(UnOp::Ctz, x).unwrap();
    let b = cx.c_un(UnOp::Ctz, y).unwrap();
    let max = cx.mk_const_u64(64, 64).unwrap();
    let order: Vec<_> = (0..64).collect();
    let lowered = chain(&mut cx, x, &order, 64, 64);
    for one in [a, lowered] {
        let sum = cx.c_bin(BinOp::Add, one, b).unwrap();
        let cond = cx.c_cmp(CmpOp::Ult, sum, max).unwrap();
        let lhs = cx.c_select(cond, sum, max).unwrap();
        let eq = cx.c_cmp(CmpOp::Eq, lhs, p).unwrap();
        assert_eq!(
            candidate(&cx, cx.node(eq), cx.meta[eq as usize].tree),
            one == lowered
        );
        let mut a = Allowance::new(Budget::default());
        let verdict = word::constant(&mut cx, eq, &Config::default(), &mut a, None).unwrap();
        assert_eq!(verdict, Some(true));
        assert_eq!(a.spent().candidates, u64::from(one == lowered));
    }
}

#[test]
fn nested_selectors_below_native_counts_do_not_spend_trial_work() {
    let mut cx = Context::new();
    let opts = crate::ParseOptions::width(Width::W64);
    let shift = cx
        .parse("let f=umin(z,64); ctz(x<<f)==umin(ctz(x)+f,64)", &opts)
        .unwrap()
        .index();
    assert!(!candidate(
        &cx,
        cx.node(shift),
        cx.meta[shift as usize].tree
    ));
    for payload in [
        "select(s==0,x,z)",
        "select(s==0,x,select(t==0,v,z))",
        "umax(x,z)",
    ] {
        let goal = format!("let f={payload}; ctz(f*y)==umin(ctz(f)+ctz(y),64)");
        let id = cx.parse(&goal, &opts).unwrap().index();
        assert!(!candidate(&cx, cx.node(id), cx.meta[id as usize].tree));
    }
}

#[test]
fn product_counts_require_whole_words_and_an_exact_sum() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W8).unwrap().index();
    let y = cx.symbol("y", Width::W8).unwrap().index();
    let wide = cx.symbol("wide", Width::new(9).unwrap()).unwrap().index();
    let order: Vec<_> = (0..8).collect();
    let a = chain(&mut cx, x, &order, 8, 8);
    let b = chain(&mut cx, y, &order, 8, 8);
    let native = cx.c_un(UnOp::Ctz, x).unwrap();
    for left in [native, a] {
        let sum = cx.c_bin(BinOp::Add, left, b).unwrap();
        assert!(trailing_sum(&cx, sum));
        let mut meter = Meter::new(Budget::fuel(2048), None);
        let pair = trailing_pair(&cx, sum, &mut meter).unwrap();
        assert!(pair == (x, y) || pair == (y, x));
        let work = meter.spent.pass_work;
        assert_eq!(meter.spent, Budget::ZERO.with_pass_work(work));
        let mut short = Meter::new(Budget::ZERO.with_pass_work(work - 1), None);
        assert!(trailing_pair(&cx, sum, &mut short).is_none());
    }
    // A clipped zero sentinel or a truncated source can be valid in a
    // word comparison but cannot justify using the unmodified factor.
    for bad in [
        chain(&mut cx, x, &order, 8, 7),
        chain(&mut cx, x, &order, 8, 9),
        chain(&mut cx, wide, &order, 8, 8),
        chain(&mut cx, wide, &(1..=8).collect::<Vec<_>>(), 8, 8),
        chain(&mut cx, x, &(0..8).rev().collect::<Vec<_>>(), 8, 8),
    ] {
        let sum = cx.c_bin(BinOp::Add, bad, b).unwrap();
        assert!(trailing_sum(&cx, sum));
        let mut meter = Meter::new(Budget::UNLIMITED, None);
        assert!(trailing_pair(&cx, sum, &mut meter).is_none());
    }
    let narrow = Width::new(2).unwrap();
    let x = cx.symbol("u", narrow).unwrap().index();
    let y = cx.symbol("v", narrow).unwrap().index();
    let a = cx.c_un(UnOp::Ctz, x).unwrap();
    let b = cx.c_un(UnOp::Ctz, y).unwrap();
    let sum = cx.c_bin(BinOp::Add, a, b).unwrap();
    assert!(!trailing_sum(&cx, sum));
    let mut meter = Meter::new(Budget::UNLIMITED, None);
    assert!(trailing_pair(&cx, sum, &mut meter).is_none());
}
