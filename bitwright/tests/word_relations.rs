//! Cross-pass regression tests for certified equality on observed bits.
use bitwright::engine::{Engine, Phase, Rewrite, Run, Scratch, Site, Strategy};
use bitwright::{Assumptions, BinOp, BitVec, Context, Expr, ParseOptions, SymbolKey, View, Width};
use std::sync::Arc;

fn only(phase: Phase) -> Engine {
    Engine::builder()
        .builtin()
        .strategy(Strategy::new("one", vec![phase]))
        .build()
        .unwrap()
}

fn parse(cx: &mut Context, text: &str) -> Expr {
    cx.parse(text, &ParseOptions::width(Width::W16)).unwrap()
}

#[test]
fn separate_paths_cover_only_the_requested_bits() {
    let mut cx = Context::new();
    let mut a = Assumptions::new();
    let [unused, lo, first, second] = [
        "p == 7",
        "trunc<4>(x) == trunc<4>(z)",
        "extract<4,6>(x) == extract<4,6>(y)",
        "extract<4,4>(y) == extract<4,4>(z)",
    ]
    .map(|s| {
        let q = parse(&mut cx, s);
        a.assume_true(&mut cx, q).unwrap()
    });
    let mut scratch = Scratch::default();
    for (phase, text, expected) in [
        (Phase::Casts, "trunc<8>(x - z)", 0),
        (Phase::Demanded, "(x ^ z) & 255", 0),
        (Phase::Demanded, "(z - x) << 8", 0),
        (Phase::Compares, "trunc<8>(x) == trunc<8>(z)", 1),
        (Phase::Compares, "(z & 255) != (x & 255)", 0),
    ] {
        let engine = only(phase);
        let q = parse(&mut cx, text);
        let out = engine
            .run_with_scratch(
                &mut cx,
                &[q],
                Run::default().with_assumptions(&a),
                &mut scratch,
            )
            .unwrap()
            .roots[0];
        assert_eq!(
            cx.as_const(out.expr).unwrap().and_then(|v| v.to_u64()),
            Some(expected),
            "{text} -> {}",
            cx.display(out.expr)
        );
        assert!(!out.relies_on.may_use(unused));
        for id in [lo, first, second] {
            assert!(out.relies_on.may_use(id), "{text}");
        }
        let plain = engine
            .run_with_scratch(&mut cx, &[q], Run::default(), &mut scratch)
            .unwrap()
            .roots[0];
        assert!(cx.as_const(plain.expr).unwrap().is_none(), "{text}");
        assert!(plain.relies_on.is_none());
    }
    let engine = Engine::standard();
    for text in ["trunc<9>(x - z)", "(x ^ z) & 511", "x == z"] {
        let q = parse(&mut cx, text);
        let out = engine
            .run(&mut cx, &[q], Run::default().with_assumptions(&a))
            .unwrap()
            .roots[0];
        assert!(
            cx.as_const(out.expr).unwrap().is_none(),
            "{text} -> {}",
            cx.display(out.expr)
        );
    }
}

#[test]
fn full_coverage_can_fold_a_whole_word() {
    let mut cx = Context::new();
    let mut a = Assumptions::new();
    let [low, high] = [
        "trunc<8>(x) == trunc<8>(y)",
        "extract<8,8>(x) == extract<8,8>(~y)",
    ]
    .map(|s| {
        let q = parse(&mut cx, s);
        a.assume_true(&mut cx, q).unwrap()
    });
    let q = parse(&mut cx, "x ^ y");
    let out = only(Phase::FactFold)
        .run(&mut cx, &[q], Run::default().with_assumptions(&a))
        .unwrap()
        .roots[0];
    assert_eq!(
        cx.as_const(out.expr).unwrap().and_then(|v| v.to_u64()),
        Some(0xff00)
    );
    assert!(out.relies_on.may_use(low) && out.relies_on.may_use(high));
}

#[test]
fn each_result_holds_under_just_the_guards_it_reports() {
    let mut cx = Context::new();
    let w = Width::new(3).unwrap();
    let o = ParseOptions::width(w);
    let mut a = Assumptions::new();
    let guards = [
        "((x ^ y) & 3) == 1",
        "((y ^ z) & 5) == 4",
        "((x ^ z) & 6) == 2",
    ]
    .map(|s| cx.parse(s, &o).unwrap());
    let ids = guards.map(|g| a.assume_true(&mut cx, g).unwrap());
    assert!(!a.is_infeasible());
    let roots = [
        "x ^ z",
        "(x ^ z) & 1",
        "trunc<2>(x - z)",
        "(x & 6) == (z & 6)",
        "x == y",
    ]
    .map(|s| cx.parse(s, &o).unwrap());
    let out = Engine::standard()
        .run(&mut cx, &roots, Run::default().with_assumptions(&a))
        .unwrap();
    assert_eq!(
        cx.as_const(out.roots[0].expr)
            .unwrap()
            .and_then(|v| v.to_u64()),
        Some(3)
    );
    let mut all = guards.to_vec();
    for (q, r) in roots.into_iter().zip(&out.roots) {
        all.extend([q, r.expr]);
    }
    for i in 0..512u64 {
        let env = [("x", i), ("y", i >> 3), ("z", i >> 6)]
            .map(|(k, v)| (SymbolKey::from(k), BitVec::wrapping_from_u64(w, v)));
        let values = cx.eval(&all, &env[..]).unwrap();
        let (truths, pairs) = values.split_at(guards.len());
        for (r, [before, after]) in out.roots.iter().zip(pairs.as_chunks::<2>().0) {
            if ids
                .iter()
                .zip(truths)
                .all(|(&id, v)| !r.relies_on.may_use(id) || !v.is_zero())
            {
                assert_eq!(before, after, "{env:?} -> {}", cx.display(r.expr));
            }
        }
    }
}

#[test]
fn a_stopped_relation_search_can_retry_with_more_work() {
    use bitwright::engine::{Budget, End, Exhausted};
    let mut cx = Context::new();
    let mut a = Assumptions::new();
    for i in 0..12 {
        let q = parse(&mut cx, &format!("trunc<8>(v{i}) == trunc<8>(v{})", i + 1));
        a.assume_true(&mut cx, q).unwrap();
    }
    let q = parse(&mut cx, "(v0 ^ v12) & 255");
    let engine = only(Phase::Demanded);
    let run = || Run::default().with_assumptions(&a);
    let cap = Budget::UNLIMITED.with_pass_work(10);
    let first = engine.run(&mut cx, &[q], run().with_per_call(cap)).unwrap();
    assert_eq!(
        first.roots[0].end,
        End::BudgetTerminated(Exhausted::PassWork)
    );
    assert!(first.stats.pass_work <= cap.pass_work);
    assert_eq!(first.roots[0].expr, q);
    let again = engine.run(&mut cx, &[q], run()).unwrap().roots[0];
    assert_eq!(again.end, End::Completed);
    assert_eq!(
        cx.as_const(again.expr).unwrap(),
        Some(BitVec::zero(Width::W16))
    );
    assert!(
        a.constraints()
            .all(|(id, _, _)| again.relies_on.may_use(id))
    );
}

#[test]
fn sparse_xor_and_borrow_have_different_demands() {
    let mut cx = Context::new();
    let mut a = Assumptions::new();
    let guard = parse(&mut cx, "extract<4,4>(x) == extract<4,4>(y)");
    let id = a.assume_true(&mut cx, guard).unwrap();
    let roots = ["extract<4,4>(x ^ y)", "extract<4,4>(x - y)"].map(|s| parse(&mut cx, s));
    let out = only(Phase::Casts)
        .run(&mut cx, &roots, Run::default().with_assumptions(&a))
        .unwrap();
    assert!(cx.as_const(out.roots[0].expr).unwrap().unwrap().is_zero());
    assert!(out.roots[0].relies_on.may_use(id));
    // 0 - 1 borrows into the observed nibble despite the matching inputs there.
    let env = [
        (SymbolKey::from("x"), BitVec::zero(Width::W16)),
        (SymbolKey::from("y"), BitVec::one(Width::W16)),
    ];
    assert!(cx.eval(&[out.roots[1].expr], &env[..]).unwrap()[0].is_ones());
}

#[test]
fn masked_xor_constants_compose_and_offsets_preserve_low_bits() {
    let mut cx = Context::new();
    let mut a = Assumptions::new();
    let [ab, bc, offset] = [
        "((a ^ b) & 255) == 90",
        "((b ^ c) & 255) == 51",
        "q == p + 256",
    ]
    .map(|s| {
        let g = parse(&mut cx, s);
        a.assume_true(&mut cx, g).unwrap()
    });
    let inputs = ["(c ^ a) & 255", "(q ^ p) & 255", "(q ^ p) & 511"].map(|s| parse(&mut cx, s));
    let out = only(Phase::Demanded)
        .run(&mut cx, &inputs, Run::default().with_assumptions(&a))
        .unwrap();
    for (i, expected) in [(0, 90 ^ 51), (1, 0)] {
        let result = out.roots[i];
        assert_eq!(
            cx.as_const(result.expr).unwrap().and_then(|v| v.to_u64()),
            Some(expected),
            "{}",
            cx.display(result.expr)
        );
        assert_eq!(result.relies_on.may_use(offset), i == 1);
        assert_eq!(result.relies_on.may_use(ab), i == 0);
        assert_eq!(result.relies_on.may_use(bc), i == 0);
    }
    assert_ne!(
        cx.as_const(out.roots[2].expr).unwrap(),
        Some(BitVec::zero(Width::W16))
    );
}

#[test]
fn rotations_and_shifts_agree_only_on_the_aligned_slice() {
    let engine = only(Phase::Demanded);
    let mut cx = Context::new();
    for f in ["rotl(x, 5)", "rotr(x, 11)", "x << 5", "rotl(x, 21)"] {
        for cast in ["zext", "sext"] {
            let term = format!("{cast}<16>(extract<5,11>({f}))");
            let input = parse(&mut cx, &format!("({term}) * 96"));
            let want = parse(&mut cx, "x * 96");
            let out = engine.simplify(&mut cx, input).unwrap().expr;
            assert_eq!(out, want, "{} -> {}", cx.display(input), cx.display(out));
            let wider = parse(&mut cx, &format!("({term}) * 48"));
            let actual = engine.simplify(&mut cx, wider).unwrap().expr;
            let env = [(
                SymbolKey::from("x"),
                BitVec::wrapping_from_u64(Width::W16, 1 << 11),
            )];
            let values = cx.eval(&[wider, actual], &env[..]).unwrap();
            assert_eq!(values[0], values[1]);
        }
    }
}

struct MaskedXor;
impl Rewrite for MaskedXor {
    fn name(&self) -> &str {
        "test.masked_xor"
    }
    fn group(&self) -> &str {
        "custom"
    }
    fn rewrite(&self, site: &mut Site<'_>, e: Expr) -> Option<Expr> {
        let View::Bin(BinOp::And, word, k) = site.view(e)? else {
            return None;
        };
        let View::Bin(BinOp::Xor, x, y) = site.view(word)? else {
            return None;
        };
        let mask = site.as_const(k)?;
        assert!(!site.prove_eq_on(x, y, &BitVec::one(Width::W1)));
        let v = site.xor_on(x, y, &mask)?;
        assert_eq!(site.prove_eq_on(y, x, &mask), v.is_zero());
        site.constant(&v)
    }
}

#[test]
fn host_queries_work_across_limb_boundaries() {
    let engine = Engine::builder()
        .rewrite(Arc::new(MaskedXor))
        .allow_unproven(true)
        .strategy(Strategy::new(
            "host",
            vec![Phase::Local {
                groups: vec!["custom".into()],
            }],
        ))
        .build()
        .unwrap();
    for (width, lo, len) in [(8, 0, 1), (65, 60, 5), (129, 63, 66), (512, 127, 385)] {
        let mut cx = Context::new();
        let w = Width::new(width).unwrap();
        let part = Width::new(len).unwrap();
        let x = cx.symbol("x", w).unwrap();
        let y = cx.symbol("y", w).unwrap();
        let xl = cx.extract(x, lo, part).unwrap();
        let yl = cx.extract(y, lo, part).unwrap();
        let g = cx.eq(xl, yl).unwrap();
        let mut a = Assumptions::new();
        let id = a.assume_true(&mut cx, g).unwrap();
        let low = BitVec::ones(part).zext(w).unwrap();
        let bits =
            BitVec::apply_bin(BinOp::Shl, &low, &BitVec::wrapping_from_u64(w, lo.into())).unwrap();
        let mask = cx.constant(&bits).unwrap();
        let word = cx.bin(BinOp::Xor, x, y).unwrap();
        let q = cx.bin(BinOp::And, word, mask).unwrap();
        let out = engine
            .run(&mut cx, &[q], Run::default().with_assumptions(&a))
            .unwrap()
            .roots[0];
        assert_eq!(
            cx.as_const(out.expr).unwrap(),
            Some(BitVec::zero(w)),
            "{}",
            cx.display(out.expr)
        );
        assert!(out.relies_on.may_use(id));
        assert_eq!(engine.simplify(&mut cx, q).unwrap().expr, q);
    }
}

#[test]
fn matching_casts_transport_sign_demand_without_promoting_a_partial_proof() {
    let mut cx = Context::new();
    let mut a = Assumptions::new();
    let guard = parse(&mut cx, "((x:8 ^ y:8) & 128:8) == 128:8");
    let id = a.assume_true(&mut cx, guard).unwrap();
    let inputs = [
        "(sext<16>(x) ^ sext<16>(y)) & 0xff00",
        "(zext<16>(x) ^ zext<16>(y)) & 0xff00",
        "(sext<16>(x) ^ zext<16>(y)) & 0xff00",
        "(sext<16>(x) ^ sext<16>(y)) & 0xff01",
    ]
    .map(|s| parse(&mut cx, s));
    let out = only(Phase::Demanded)
        .run(&mut cx, &inputs, Run::default().with_assumptions(&a))
        .unwrap();
    let value = |i: usize| {
        cx.as_const(out.roots[i].expr)
            .unwrap()
            .and_then(|v| v.to_u64())
    };
    assert_eq!(value(0), Some(0xff00));
    assert!(out.roots[0].relies_on.may_use(id));
    assert_eq!(value(1), Some(0));
    assert!(out.roots[1].relies_on.is_none());
    assert_eq!(value(2), None);
    assert_eq!(value(3), None);
}

#[test]
fn live_lookup_ignores_arena_padding_and_subtraction_direction_matters() {
    let engine = only(Phase::Casts);
    for padding in [0, 5000] {
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W32);
        let live = cx.parse("(x + 0x12340055) ^ z", &o).unwrap();
        let need = cx.parse("trunc<8>(x) + 85", &o).unwrap();
        let wrong = cx.parse("(x - 0x12340055) ^ z", &o).unwrap();
        let sub = cx.parse("85 - trunc<8>(x)", &o).unwrap();
        let want = cx.parse("trunc<8>(x + 0x12340055)", &o).unwrap();
        for i in 0..padding {
            cx.constant_u64(Width::W64, 0x100000 + i).unwrap();
        }
        let out = engine
            .run(&mut cx, &[live, need, wrong, sub], Run::default())
            .unwrap();
        assert_eq!(out.roots[1].expr, want);
        assert_eq!(out.roots[3].expr, sub);
    }
}

#[test]
fn unsuccessful_live_probes_do_not_allocate_constants_or_walk_all_roots_per_query() {
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W32).unwrap();
    let low = cx.trunc(x, Width::W16).unwrap();
    let roots: Vec<_> = (0..1024)
        .map(|i| {
            let k = cx.constant_u64(Width::W16, 0x8001 + i).unwrap();
            cx.add(low, k).unwrap()
        })
        .collect();
    let before = cx.len();
    let out = only(Phase::Casts)
        .run(&mut cx, &roots, Run::default())
        .unwrap();
    assert!(out.roots.iter().all(|o| !o.changed));
    assert_eq!(cx.len(), before);
    assert!(
        out.stats.pass_work < 16 * roots.len() as u64,
        "{}",
        out.stats.pass_work
    );
}
