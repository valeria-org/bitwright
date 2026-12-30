//! Products and divisions as unknown bits: the answers are those of the complete circuit, for
//! every operation, however the search is stopped, continued, shared or handed over.

use super::super::lazy::{Floor, Records};
use super::*;
use crate::ContextConfig;
use crate::ext::{ExtOp, ExtSig, Registry};
use crate::fp::{FpFormat, FpOp, RoundingMode};

/// Every operation is a record, however small.
const ALL: Floor = Floor {
    cells: 1,
    constants: true,
};

const OPS: [&str; 7] = [
    "{x} * {y}",
    "udiv({x}, {y})",
    "urem({x}, {y})",
    "sdiv({x}, {y})",
    "srem({x}, {y})",
    "umulhi({x}, {y})",
    "smulhi({x}, {y})",
];

/// The search alone, over records from `ALL` on.
fn bare() -> Config {
    Config::default()
        .with_simplify(false)
        .with_samples(0)
        .with_algebra_work(0)
        .with_enumeration_work(0)
        .with_escalation(false)
        .with_sweeping(false)
}

fn asked(cx: &mut Context, p: Expr, cfg: &Config) -> Question {
    let env = Env {
        lazy: Some(ALL),
        ..Env::process()
    };
    Question::build(cx, p, None, &[], cfg, env).unwrap()
}

/// A random predicate over `x`, `y` and `z` with two or three operations, one inside another.
fn predicate(rng: &mut Rng, w: u16) -> String {
    let mut terms: Vec<String> = ["x", "y", "z"].map(String::from).to_vec();
    for _ in 0..2 + rng.below(2) {
        let mut pick = || match rng.below(6) {
            0 => format!("{}", rng.below(1 << w)),
            _ => terms[terms.len() - 1 - rng.below(terms.len() as u64) as usize].clone(),
        };
        let (x, y) = (pick(), pick());
        let op = OPS[rng.below(OPS.len() as u64) as usize];
        let made = op.replace("{x}", &x).replace("{y}", &y);
        terms.push(format!("({made})"));
    }
    let (a, b) = (&terms[terms.len() - 1], &terms[terms.len() - 2]);
    let k = rng.below(1 << w);
    match rng.below(5) {
        0 => format!("{a} == {b}"),
        1 => format!("{a} <u {b}"),
        2 => format!("({a} ^ z) == {k}"),
        3 => format!("{a} + {b} <s x"),
        _ => format!("{a} <=u {k}"),
    }
}

/// Whether `ps` hold together somewhere, by evaluation everywhere.
fn holds_somewhere(cx: &mut Context, ps: &[Expr], w: u16) -> bool {
    let width = Width::new(w).unwrap();
    (0..1u64 << (3 * w)).any(|v| {
        let env = ["x", "y", "z"]
            .iter()
            .enumerate()
            .map(|(k, name)| {
                let value = BitVec::wrapping_from_u64(width, v >> (k as u16 * w));
                (SymbolKey::from(*name), value)
            })
            .collect::<Vec<_>>();
        cx.eval(ps, &env[..]).unwrap().iter().all(|v| !v.is_zero())
    })
}

#[test]
fn questions_over_records_agree_with_evaluation() {
    let mut rng = Rng(0x58_0001);
    let (mut proved, mut refuted) = (0, 0);
    for case in 0..400 {
        let w = 2 + rng.below(3) as u16;
        let mut cx = Context::new();
        let text = predicate(&mut rng, w);
        let p = cx
            .parse(&text, &ParseOptions::width(Width::new(w).unwrap()))
            .unwrap();
        let np = cx.not(p).unwrap();
        let fails = holds_somewhere(&mut cx, &[np], w);
        // Each stage that reads the circuit on, by turns: none may take an output for free.
        let cfg = match case % 4 {
            0 => bare(),
            1 => bare().with_samples(256),
            2 => bare().with_algebra_work(1 << 14),
            _ => bare().with_sweeping(true),
        };
        let mut q = asked(&mut cx, p, &cfg);
        match q.solve(&mut cx, cfg.limits()).unwrap() {
            Outcome::Proved(None) => {
                assert!(!fails, "{text} at {w} bits is false somewhere");
                proved += 1;
            }
            Outcome::Refuted(m) => {
                assert!(cx.eval(&[p], &m[..]).unwrap()[0].is_zero(), "{text}");
                refuted += 1;
            }
            other => panic!("{text}: {other:?}"),
        }
    }
    assert!(proved > 20 && refuted > 200, "{proved} {refuted}");
}

/// Steps of any size come to the answer of one search, and a stop between a wrong candidate
/// and the search after it loses nothing.
#[test]
fn a_search_over_records_goes_on_from_any_limit() {
    let mut rng = Rng(0x58_0002);
    for (bits, text) in [
        (24, "(y == 0) | (urem(x, y) <u y)"),
        (
            24,
            "(x >u 0xfff) | (y >u 0xfff) | (udiv(x * y, 1 << 12) <=u x)",
        ),
        (20, "x * y != 0x1234"),
        (4, "(x * y) * z == x * (y * z)"),
    ] {
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::new(bits).unwrap());
        let p = cx.parse(text, &o).unwrap();
        let cfg = bare();
        let whole = asked(&mut cx, p, &cfg)
            .solve(&mut cx, Limits::conflicts(200_000))
            .unwrap();
        let mut q = asked(&mut cx, p, &cfg);
        let mut calls = 0;
        let stepped = loop {
            let step = Limits {
                conflicts: 1 + rng.below(1 + calls),
                propagations: 1 + rng.below(1 + 1_000 * calls),
            };
            match q.solve(&mut cx, step).unwrap() {
                Outcome::Unknown(why) => assert!(why.is_budget(), "{text}: {why:?}"),
                o => break o,
            }
            calls += 1;
            assert!(calls < 100_000, "{text}");
        };
        assert!(calls > 1, "{text} was not stopped");
        assert_eq!(
            matches!(whole, Outcome::Proved(_)),
            matches!(stepped, Outcome::Proved(_)),
            "{text}"
        );
        if let Outcome::Refuted(m) = stepped {
            assert!(cx.eval(&[p], &m[..]).unwrap()[0].is_zero(), "{text}");
        }
    }
}

/// A circuit that may not grow is a refusal, not an answer.
#[test]
fn facts_past_the_size_of_the_circuit_leave_the_question_open() {
    let mut cx = Context::new();
    let o = ParseOptions::width(Width::W32);
    let p = cx.parse("(x * y) * z == x * (y * z)", &o).unwrap();
    let small = bare().with_max_nodes(1_000);
    let mut q = asked(&mut cx, p, &small);
    let out = q.solve(&mut cx, small.limits()).unwrap();
    assert!(
        matches!(out, Outcome::Unknown(Unknown::TooLarge { .. })),
        "{out:?}"
    );
}

#[test]
fn a_certificate_is_of_the_complete_circuit() {
    let mut cx = Context::new();
    let o = ParseOptions::width(Width::W4);
    let p = cx.parse("(y == 0) | (urem(x, y) <u y)", &o).unwrap();
    let cfg = bare().with_certificate(true);
    let mut q = asked(&mut cx, p, &cfg);
    let Outcome::Proved(Some(proof)) = q.solve(&mut cx, cfg.limits()).unwrap() else {
        panic!("a remainder is less than the divisor");
    };
    proof.check().unwrap();
    assert!(!q.abstracted());
}

/// One circuit for many questions: any subset in any order, cores, and expressions forgotten
/// and made again, with what a record was told staying true in all of them.
#[test]
fn a_kept_circuit_with_records_answers_every_subset() {
    let mut rng = Rng(0x58_0003);
    let (mut sat, mut unsat) = (0, 0);
    for round in 0..60 {
        let w = 2 + rng.below(3) as u16;
        let o = ParseOptions::width(Width::new(w).unwrap());
        let mut cx = Context::new();
        let mut inc = Incremental::new(1 << 20).with_records(Some(ALL));
        let mut kept: Vec<Expr> = Vec::new();
        for step in 0..6 {
            let at = cx.checkpoint();
            let mut now = kept.clone();
            for _ in 0..2 {
                now.push(cx.parse(&predicate(&mut rng, w), &o).unwrap());
            }
            for from in [0, now.len() / 2] {
                let subset = &now[from..];
                let truth = holds_somewhere(&mut cx, subset, w);
                match inc
                    .solve(&mut cx, subset, Limits::conflicts(100_000))
                    .unwrap()
                {
                    IncrementalAnswer::Sat(m) => {
                        let values = cx.eval(subset, &m[..]).unwrap();
                        assert!(values.iter().all(|v| !v.is_zero()), "round {round}");
                        assert!(truth);
                        sat += 1;
                    }
                    IncrementalAnswer::Unsat(core) => {
                        assert!(!truth, "round {round}");
                        let core: Vec<Expr> = core.iter().map(|&k| subset[k]).collect();
                        assert!(!holds_somewhere(&mut cx, &core, w), "round {round}");
                        unsat += 1;
                    }
                    other => panic!("round {round}: {other:?}"),
                }
            }
            if step % 2 == 0 {
                kept = now;
            } else {
                inc.forget_since(at);
                cx.rollback(at).unwrap();
            }
        }
    }
    assert!(sat > 100 && unsat > 100, "{sat} {unsat}");
}

/// Declared bits are assumed for a check, so what a record is told may not rest on them.
#[test]
fn records_outlive_a_declaration() {
    let mut cx = Context::new();
    let o = ParseOptions::width(Width::W16);
    let big = cx.parse("x * y >u 0xff", &o).unwrap();
    let small = cx.parse("(x <u 256) & (y <u 256)", &o).unwrap();
    let x = cx.parse("x", &o).unwrap();
    let mut inc = Incremental::new(1 << 20).with_records(Some(ALL));
    let limits = Limits::conflicts(100_000);
    let one = KnownBits::constant(&BitVec::one(Width::W16));
    cx.declare_known(x, one).unwrap();
    assert!(matches!(
        inc.solve(&mut cx, &[big, small], limits).unwrap(),
        IncrementalAnswer::Unsat(_)
    ));
    cx.declare_known(x, KnownBits::unknown(Width::W16)).unwrap();
    assert!(matches!(
        inc.solve(&mut cx, &[big, small], limits).unwrap(),
        IncrementalAnswer::Sat(_)
    ));
}

/// The circuit's value in each lane is what the complete circuit makes of the same inputs,
/// whatever parts of a product were asked for first.
#[test]
fn simulation_does_the_operations_of_records() {
    let mut rng = Rng(0x58_0004);
    for _ in 0..40 {
        let w = 6;
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::new(w).unwrap());
        let mut roots = vec![
            cx.parse("trunc<3>(x * y) == trunc<3>(z)", &o).unwrap(),
            cx.parse("trunc<4>(umulhi(x, y)) == trunc<4>(x * y)", &o)
                .unwrap(),
        ];
        for _ in 0..3 {
            roots.push(cx.parse(&predicate(&mut rng, w), &o).unwrap());
        }
        let [a, b, c] = ["a", "b", "c"].map(|name| cx.symbol(name, Width::W16).unwrap());
        let rm = RoundingMode::Rne;
        for (op, args) in [
            (FpOp::Mul(rm), &[a, b][..]),
            (FpOp::Div(rm), &[a, b]),
            (FpOp::Fma(rm), &[a, b, c]),
        ] {
            roots.push(cx.fp(op, FpFormat::F16, args).unwrap());
        }
        let ids = cx.ids(&roots).unwrap();
        let mut lanes: Option<Vec<u64>> = None;
        let mut values: IdMap<u32, Vec<u64>> = IdMap::default();
        for records in [None, Some(Records::new(ALL))] {
            let mut blaster = Blaster::new(&mut cx, usize::MAX);
            blaster.records = records;
            let bits: Vec<Bits> = ids.iter().map(|&i| blaster.blast(i).unwrap()).collect();
            // (The outputs of records are inputs too, given ones only to show they are not read.)
            let mut given: IdMap<u32, u64> = IdMap::default();
            for (node, bits) in &blaster.symbols {
                let words = (values.entry(*node))
                    .or_insert_with(|| bits.iter().map(|_| rng.next()).collect());
                given.extend(bits.iter().map(|&l| l >> 1).zip(words.iter().copied()));
            }
            let g = &blaster.g;
            let inputs: Vec<u64> = (0..g.len())
                .filter(|&n| g.is_input(n))
                .map(|n| given.get(&(n as u32)).copied().unwrap_or(u64::MAX))
                .collect();
            let input = |k: u32| inputs[k as usize];
            let vals = match &blaster.records {
                Some(records) => {
                    assert!(records.len() >= 4);
                    records.simulate(g, input)
                }
                None => g.eval_words(input),
            };
            let out: Vec<u64> = (bits.iter().flatten())
                .map(|&l| Aig::word(&vals, l))
                .collect();
            assert_eq!(*lanes.get_or_insert_with(|| out.clone()), out);
        }
    }
}

/// Products and quotients of significands, against evaluation of every pair of operands.
#[test]
fn floating_point_over_records_agrees_with_evaluation() {
    let f = FpFormat::F8_E4M3_IEEE;
    let mut rng = Rng(0x58_0005);
    let modes = [
        RoundingMode::Rne,
        RoundingMode::Rna,
        RoundingMode::Rtp,
        RoundingMode::Rtn,
        RoundingMode::Rtz,
    ];
    let (mut proved, mut refuted) = (0, 0);
    for case in 0..30 {
        let mut cx = Context::new();
        let [x, y] = ["x", "y"].map(|name| cx.symbol(name, Width::W8).unwrap());
        let z = cx.constant_u64(Width::W8, rng.below(256)).unwrap();
        let rm = modes[rng.below(5) as usize];
        let ops = [
            (FpOp::Mul(rm), vec![x, y]),
            (FpOp::Div(rm), vec![x, y]),
            (FpOp::Fma(rm), vec![x, y, z]),
            (FpOp::Div(rm), vec![x, z]),
            (FpOp::Mul(rm), vec![z, y]),
        ];
        let (op, args) = &ops[case % 5];
        let r = cx.fp(*op, f, args).unwrap();
        // A bound the result may or may not have, and one it always has.
        let p = if rng.below(3) == 0 {
            let again: Vec<Expr> = match op {
                FpOp::Div(_) => args.clone(),
                _ => [args[1], args[0]]
                    .iter()
                    .chain(&args[2..])
                    .copied()
                    .collect(),
            };
            let s = cx.fp(*op, f, &again).unwrap();
            let one = cx.constant_u64(Width::W8, 1).unwrap();
            let next = cx.add(s, one).unwrap();
            cx.ne(r, next).unwrap()
        } else {
            let k = cx.constant_u64(Width::W8, rng.below(256)).unwrap();
            cx.ne(r, k).unwrap()
        };
        let fails = (0..1u64 << 16).any(|v| {
            let env = [
                (
                    SymbolKey::from("x"),
                    BitVec::wrapping_from_u64(Width::W8, v),
                ),
                (
                    SymbolKey::from("y"),
                    BitVec::wrapping_from_u64(Width::W8, v >> 8),
                ),
            ];
            cx.eval(&[p], &env[..]).unwrap()[0].is_zero()
        });
        let cfg = bare();
        match asked(&mut cx, p, &cfg)
            .solve(&mut cx, cfg.limits())
            .unwrap()
        {
            Outcome::Proved(None) => {
                assert!(!fails, "case {case}");
                proved += 1;
            }
            Outcome::Refuted(m) => {
                assert!(cx.eval(&[p], &m[..]).unwrap()[0].is_zero(), "case {case}");
                refuted += 1;
            }
            other => panic!("case {case}: {other:?}"),
        }
    }
    assert!(proved > 5 && refuted > 5, "{proved} {refuted}");
}

/// `x + 1`, whose definition nobody is told.
struct Next;

impl ExtOp for Next {
    fn name(&self) -> &str {
        "lazy.next"
    }
    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        match args {
            [w] => Ok(ExtSig::new(&[("next", *w)])),
            _ => Err("one word".into()),
        }
    }
    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        out[0] = BitVec::apply_bin(BinOp::Add, &args[0], &BitVec::one(args[0].width())).unwrap();
    }
}

/// Arrays and extension calls are refined from the same candidates as records. The answers
/// are those of the complete circuit, kept or not.
#[test]
fn records_arrays_and_extension_calls_are_refined_together() {
    let registry = Registry::builder().register(Next).unwrap().build();
    let next = registry.id("lazy.next").unwrap();
    let registry = std::sync::Arc::new(registry);
    let mut rng = Rng(0x58_0006);
    let w = Width::new(3).unwrap();
    let (mut proved, mut refuted) = (0, 0);
    for case in 0..150 {
        let mut cx = Context::with_registry(ContextConfig::default(), registry.clone());
        let mut words: Vec<Expr> = (0..3u64).map(|k| cx.symbol(k, w).unwrap()).collect();
        let mut arrays = vec![
            cx.array_symbol(100u64, w, w).unwrap(),
            cx.array_symbol(101u64, w, w).unwrap(),
        ];
        // By turns: arrays, calls, both.
        let (use_arrays, use_calls) = (case % 3 != 1, case % 3 != 0);
        let mut facts = Vec::new();
        for _ in 0..9 {
            let mut pick = |n: usize| rng.below(n as u64) as usize;
            let (a, b) = (words[pick(words.len())], words[pick(words.len())]);
            let (m, n) = (arrays[pick(arrays.len())], pick(8));
            match n {
                0 if use_arrays => arrays.push(cx.array_store(m, a, b).unwrap()),
                1 if use_arrays => words.push(cx.array_select(m, a).unwrap()),
                2 if use_calls => words.push(cx.ext_output(next, 0, &[a]).unwrap()),
                3 => words.push(cx.bin(BinOp::UDiv, a, b).unwrap()),
                4 => words.push(cx.bin(BinOp::URem, a, b).unwrap()),
                5 => facts.push(cx.cmp(crate::CmpOp::Ult, a, b).unwrap()),
                6 => facts.push(cx.ne(a, b).unwrap()),
                _ => words.push(cx.mul(a, b).unwrap()),
            }
        }
        let last = words[words.len() - 1];
        facts.push(cx.cmp(crate::CmpOp::Ult, last, words[0]).unwrap());
        let mut all = facts[0];
        for &f in &facts[1..] {
            all = cx.and(all, f).unwrap();
        }
        let p = cx.not(all).unwrap();
        let cfg = bare();
        let exact = valid(&mut cx, p, &cfg).unwrap();
        let mut q = asked(&mut cx, p, &cfg);
        let lazy = q.solve(&mut cx, cfg.limits()).unwrap();
        let mut inc = Incremental::new(1 << 20).with_records(Some(ALL));
        let kept = inc.solve(&mut cx, &facts, cfg.limits()).unwrap();
        match (&exact, &lazy, &kept) {
            (Outcome::Proved(_), Outcome::Proved(_), IncrementalAnswer::Unsat(_)) => proved += 1,
            (Outcome::Refuted(_), Outcome::Refuted(m), IncrementalAnswer::Sat(k)) => {
                let model = q.array_model().cloned().unwrap_or_default();
                let v = cx.eval_with_arrays(&[p], &m[..], &model).unwrap();
                assert!(v[0].is_zero(), "case {case}");
                let model = inc.array_model().cloned().unwrap_or_default();
                let v = cx.eval_with_arrays(&facts, &k[..], &model).unwrap();
                assert!(v.iter().all(|v| !v.is_zero()), "case {case}");
                refuted += 1;
            }
            other => panic!("case {case}: {other:?}"),
        }
    }
    assert!(proved > 20 && refuted > 20, "{proved} {refuted}");
}

/// A record only an index or an argument reads is told what it is all the same.
#[test]
fn records_inside_theory_terms_are_refined() {
    let registry = Registry::builder().register(Next).unwrap().build();
    let next = registry.id("lazy.next").unwrap();
    let mut cx = Context::with_registry(ContextConfig::default(), std::sync::Arc::new(registry));
    let w = Width::W32;
    let [x, y] = ["x", "y"].map(|name| cx.symbol(name, w).unwrap());
    let word = |cx: &mut Context, v| cx.constant_u64(w, v).unwrap();
    let [one, two, three, six, seven] = [1, 2, 3, 6, 7].map(|v| word(&mut cx, v));
    let product = cx.mul(x, y).unwrap();
    let array = cx.array_symbol("m", w, w).unwrap();
    let stored = cx.array_store(array, product, two).unwrap();
    let read = |cx: &mut Context, a, i, v| {
        let r = cx.array_select(a, i).unwrap();
        cx.eq(r, v).unwrap()
    };
    let at_product = read(&mut cx, array, product, one);
    let at_six = read(&mut cx, array, six, two);
    let after_store = read(&mut cx, stored, six, one);
    let called = cx.ext_output(next, 0, &[product]).unwrap();
    let called = cx.ne(called, seven).unwrap();
    let factors = [cx.eq(x, two).unwrap(), cx.eq(y, three).unwrap()];
    let mut inc = Incremental::new(1 << 20).with_records(Some(ALL));
    for wrong in [&[at_product, at_six][..], &[after_store], &[called]] {
        let limits = Limits::conflicts(100_000);
        let all: Vec<Expr> = factors.iter().chain(wrong).copied().collect();
        let out = inc.solve(&mut cx, &all, limits).unwrap();
        assert!(matches!(out, IncrementalAnswer::Unsat(_)), "{out:?}");
        let out = inc.solve(&mut cx, &all[1..], limits).unwrap();
        assert!(matches!(out, IncrementalAnswer::Sat(_)), "{out:?}");
        let mut p = all[0];
        for &e in &all[1..] {
            p = cx.and(p, e).unwrap();
        }
        let p = cx.not(p).unwrap();
        let out = asked(&mut cx, p, &bare()).solve(&mut cx, limits).unwrap();
        assert!(matches!(out, Outcome::Proved(_)), "{out:?}");
    }
}

/// The same in a circuit no other question has made complete.
#[test]
fn a_record_only_an_argument_reads_is_refined() {
    let registry = Registry::builder().register(Next).unwrap().build();
    let next = registry.id("lazy.next").unwrap();
    let mut cx = Context::with_registry(ContextConfig::default(), std::sync::Arc::new(registry));
    let w = Width::W32;
    let [x, y] = ["x", "y"].map(|name| cx.symbol(name, w).unwrap());
    let product = cx.mul(x, y).unwrap();
    let called = cx.ext_output(next, 0, &[product]).unwrap();
    let (a, b) = (1_234_567u32, 7_654_321u32);
    let after = u64::from(a.wrapping_mul(b).wrapping_add(1));
    let [a, b, after] = [a.into(), b.into(), after].map(|v| cx.constant_u64(w, v).unwrap());
    let asked = [
        cx.eq(x, a).unwrap(),
        cx.eq(y, b).unwrap(),
        cx.ne(called, after).unwrap(),
    ];
    let mut inc = Incremental::new(1 << 20).with_records(Some(ALL));
    let out = inc
        .solve(&mut cx, &asked, Limits::conflicts(100_000))
        .unwrap();
    assert!(matches!(out, IncrementalAnswer::Unsat(_)), "{out:?}");
}

/// A kept circuit starts again with another context, whose bits have the numbers the outputs
/// of the old one's records had.
#[test]
fn records_of_another_context_are_gone() {
    let o = ParseOptions::width(Width::W8);
    let limits = Limits::conflicts(100_000);
    let mut inc = Incremental::new(1 << 20).with_records(Some(ALL));
    let mut old = Context::new();
    for text in ["x * y == 35", "udiv(x, y) == 3"] {
        let p = old.parse(text, &o).unwrap();
        let out = inc.solve(&mut old, &[p], limits).unwrap();
        assert!(matches!(out, IncrementalAnswer::Sat(_)), "{text}: {out:?}");
    }
    let mut cx = Context::new();
    for (text, holds) in [
        ("x * y == 21", true),
        ("(x * y != z) & (x == 3) & (y == 5) & (z == 15)", false),
        (
            "(x * y == z) & (udiv(x, y) != w) & (x <u 9) & (z >u 20)",
            true,
        ),
    ] {
        let p = cx.parse(text, &o).unwrap();
        match inc.solve(&mut cx, &[p], limits).unwrap() {
            IncrementalAnswer::Sat(m) => {
                assert!(holds, "{text}");
                assert!(!cx.eval(&[p], &m[..]).unwrap()[0].is_zero(), "{text}");
            }
            IncrementalAnswer::Unsat(_) => assert!(!holds, "{text}"),
            other => panic!("{text}: {other:?}"),
        }
    }
}

/// A deadline that has passed ends each call with facts told and not yet searched with.
#[test]
fn a_search_goes_on_between_a_candidate_and_its_facts() {
    struct Late;
    impl crate::engine::Clock for Late {
        fn now_ticks(&self) -> u64 {
            1
        }
    }
    let late = Some(crate::engine::Deadline::new(&Late, 0));
    let limits = Limits::conflicts(100_000);
    let o = ParseOptions::width(Width::W32);
    for (text, holds) in [
        ("(y == 0) | (urem(x, y) <u y)", true),
        ("(x >u 0xfff) | (y >u 0xfff) | (x * y != 0x89543f)", false),
    ] {
        let mut cx = Context::new();
        let p = cx.parse(text, &o).unwrap();
        let mut q = asked(&mut cx, p, &bare());
        let mut stops = 0;
        let out = loop {
            match q.solve_until(&mut cx, limits, late).unwrap() {
                Outcome::Unknown(Unknown::Deadline) => stops += 1,
                o => break o,
            }
            assert!(stops < 10_000, "{text}");
        };
        assert!(stops > 0, "{text}");
        match out {
            Outcome::Proved(_) => assert!(holds, "{text}"),
            Outcome::Refuted(m) => {
                assert!(!holds && cx.eval(&[p], &m[..]).unwrap()[0].is_zero());
            }
            o => panic!("{text}: {o:?}"),
        }
        let np = cx.not(p).unwrap();
        let mut inc = Incremental::new(1 << 20).with_records(Some(ALL));
        let mut stops = 0;
        let out = loop {
            match inc.solve_until(&mut cx, &[np], limits, late).unwrap() {
                IncrementalAnswer::Unknown(Unknown::Deadline) => stops += 1,
                o => break o,
            }
            assert!(stops < 10_000, "{text}");
        };
        assert!(stops > 0, "{text}");
        assert_eq!(matches!(out, IncrementalAnswer::Unsat(_)), holds, "{text}");
    }
}

/// Whatever a record counts as said is in the clauses, though a later record had no room.
#[test]
fn facts_told_before_a_refusal_are_kept() {
    use super::super::lazy::product;
    let mut refused = 0;
    for room in 0..400 {
        let mut g = Aig::new();
        let mut records = Records::new(ALL);
        let word = |g: &mut Aig, n| (0..n).map(|_| g.input()).collect::<Bits>();
        let factors: Vec<Bits> = (0..4).map(|k| word(&mut g, 3 + k / 2)).collect();
        let exact = |_: &mut Aig, _: &[L], _: &[L]| panic!("every product is a record");
        let small = product(Some(&mut records), &mut g, &factors[0], &factors[1], exact);
        let large = product(Some(&mut records), &mut g, &factors[2], &factors[3], exact);
        let inputs: Vec<L> = factors
            .iter()
            .flatten()
            .chain(&small)
            .chain(&large)
            .copied()
            .collect();
        let mut solver = Solver::new();
        let mut cnf = Cnf::encode(&g, &inputs, &mut solver, false);
        // One times one is zero, both times.
        let mut model = vec![false; solver.num_vars() as usize];
        for f in &factors {
            model[cnf.lit(f[0]).var() as usize] = true;
        }
        let wrong: Vec<Lit> = (factors[0].iter().chain(&factors[1]).chain(&small))
            .map(|&l| Lit::new(cnf.lit(l).var(), model[cnf.lit(l).var() as usize]))
            .collect();
        let most = g.len() + room;
        let told = records.refine(&mut g, &mut cnf, &mut solver, &model, &[0, 1], most);
        if told.is_err() && !records.any_open(&[0]) {
            refused += 1;
            let left = Solver::solve_assuming(&mut solver, &wrong, Limits::conflicts(1_000));
            assert_eq!(left, Answer::Unsat, "with room for {room} gates");
        }
    }
    assert!(refused > 0, "no size has room for the first alone");
}

/// Questions a complete circuit settles at once, and records alone would not.
#[test]
fn operations_written_twice_are_recognized() {
    let o = ParseOptions::width(Width::W32);
    let divided = "let a = zext<32>(trunc<31>(x)); let b = zext<32>(trunc<31>(y)); ";
    // Long division by hand, one bit of the quotient at a time.
    let mut long = String::from("let d = zext<33>(y); let r32 = 0:33; ");
    for k in (0..32).rev() {
        long += &format!(
            "let s{k} = concat(trunc<32>(r{n}), trunc<1>(x >>u {k})); \
             let r{k} = select(d <=u s{k}, s{k} - d, s{k}); ",
            n = k + 1
        );
    }
    let texts = [
        format!("{divided}(b == 0) | (sdiv(a, b) == udiv(a, b))"),
        format!("{divided}srem(a, b) == urem(a, b)"),
        "(x * y <=u z) | (trunc<24>(x * y) == trunc<24>(x) * trunc<24>(y))".into(),
        format!("{long}trunc<32>(r0) == urem(x, y)"),
    ];
    let limits = Limits::conflicts(2_000);
    for text in &texts {
        let mut cx = Context::new();
        let p = cx.parse(text, &o).unwrap();
        let env = Env {
            lazy: Some(Floor::SEARCH),
            ..Env::process()
        };
        let mut q = Question::build(&mut cx, p, None, &[], &bare(), env).unwrap();
        let out = q.solve(&mut cx, limits).unwrap();
        assert!(matches!(out, Outcome::Proved(_)), "{text}: {out:?}");
        let np = cx.not(p).unwrap();
        let mut inc = Incremental::new(1 << 20).with_records(Some(Floor::SEARCH));
        for _ in 0..2 {
            let out = inc.solve(&mut cx, &[np], limits).unwrap();
            assert_eq!(out, IncrementalAnswer::Unsat(vec![0]), "{text}");
        }
    }
    // `x / x` is a NaN or one.
    let mut cx = Context::new();
    let f = FpFormat::F64;
    let x = cx.symbol("x", Width::W64).unwrap();
    let r = cx.fp(FpOp::Div(RoundingMode::Rne), f, &[x, x]).unwrap();
    let one = cx.constant_u64(Width::W64, 1f64.to_bits()).unwrap();
    let is_one = cx.eq(r, one).unwrap();
    let nan = cx.fp_test(f, crate::fp::FpTest::Nan, r).unwrap();
    let p = cx.or(is_one, nan).unwrap();
    let env = Env {
        lazy: Some(Floor::SEARCH),
        ..Env::process()
    };
    let mut q = Question::build(&mut cx, p, None, &[], &bare(), env).unwrap();
    let out = q.solve(&mut cx, Limits::conflicts(5_000)).unwrap();
    assert!(matches!(out, Outcome::Proved(_)), "{out:?}");
}

/// Predicates whose complete circuits are constant, beside others and under declared bits: a
/// model has every symbol of the question, and a core the predicate that never holds.
#[test]
fn constant_circuits_leave_models_and_cores_whole() {
    let o = ParseOptions::width(Width::W32);
    let mut cx = Context::new();
    let always = "let a = zext<32>(trunc<31>(x)); let b = zext<32>(trunc<31>(y)); \
                  srem(a, b) == urem(a, b)";
    let always = cx.parse(always, &o).unwrap();
    let never = cx.not(always).unwrap();
    let other = cx.parse("z * z == 49", &o).unwrap();
    let limits = Limits::conflicts(100_000);
    let mut inc = Incremental::new(1 << 20).with_records(Some(Floor::SEARCH));
    for declared in [false, true] {
        if declared {
            let x = cx.parse("x", &o).unwrap();
            let one = KnownBits::constant(&BitVec::one(Width::W32));
            cx.declare_known(x, one).unwrap();
        }
        for _ in 0..2 {
            let out = inc.solve(&mut cx, &[other, never], limits).unwrap();
            assert_eq!(out, IncrementalAnswer::Unsat(vec![1]));
            match inc.solve(&mut cx, &[other, always], limits).unwrap() {
                IncrementalAnswer::Sat(m) => {
                    let values = cx.eval(&[other, always], &m[..]).unwrap();
                    assert!(values.iter().all(|v| !v.is_zero()));
                }
                out => panic!("{out:?}"),
            }
        }
    }
}

/// Assumed bits are pinned on the inputs of their symbols, past those of a record.
#[test]
fn pins_skip_the_outputs_of_records() {
    let mut cx = Context::new();
    let o = ParseOptions::width(Width::W8);
    let p = cx.parse("(x * y == 1) | (z == 0)", &o).unwrap().index();
    let small = cx.parse("z <u 16", &o).unwrap();
    let mut scope = Assumptions::new();
    scope.assume_true(&mut cx, small).unwrap();
    let mut b = Blaster::new(&mut cx, usize::MAX);
    b.records = Some(Records::new(ALL));
    b.blast(p).unwrap();
    let pinned = super::super::pins(&mut b, &scope);
    let z = b.cx.find_symbol(&"z".into()).unwrap().index();
    let (_, bits) = b.symbols.iter().find(|(node, _)| *node == z).unwrap();
    assert!(
        b.symbols
            .iter()
            .any(|(node, bits)| *node != z && !bits.is_empty())
    );
    let inputs = (0..b.g.len()).filter(|&n| b.g.is_input(n));
    for (n, pin) in inputs.zip(pinned) {
        let high = bits[4..].contains(&((n as u32) << 1));
        assert_eq!(pin, high.then_some(false), "input {n}");
    }
}

/// The question asked again keeps its unknown operations, and says so.
#[test]
fn an_escalation_answers_over_records() {
    let mut cx = Context::new();
    let o = ParseOptions::width(Width::W64);
    let p = cx
        .parse("(y == 0) | (urem(x * z, y) <u y) | (x == z)", &o)
        .unwrap();
    let cfg = bare().with_escalation(true);
    let env = Env {
        lazy: Some(Floor::SEARCH),
        ..Env::process()
    };
    let mut q = Question::build(&mut cx, p, None, &[], &cfg, env).unwrap();
    q.escalation = Some(Box::new(Escalation {
        p,
        assumptions: None,
        cfg,
        engine: Simplifiers::new().engine_of(false, false, true).clone(),
        residual: None,
        selected_form: None,
        threshold: Limits::conflicts(0),
        lazy: Some(Floor::SEARCH),
        threads: Threads::All,
    }));
    let limits = Limits::conflicts(20_000);
    let out = q.escalate(&mut cx, limits, None, None).unwrap();
    assert!(matches!(out, Some(Outcome::Proved(_))), "{out:?}");
    assert!(q.abstracted());
}

/// The trial over the complete circuit goes on from any limit too, and answers as the search it
/// interrupts does.
#[test]
fn the_trial_over_the_complete_circuit_agrees() {
    let mut rng = Rng(0x58_0007);
    let (mut proved, mut refuted, mut stops) = (0, 0, 0);
    for _ in 0..120 {
        let w = 3 + rng.below(2) as u16;
        let o = ParseOptions::width(Width::new(w).unwrap());
        let mut cx = Context::new();
        let given = cx.parse(&predicate(&mut rng, w), &o).unwrap();
        let text = predicate(&mut rng, w);
        let p = cx.parse(&text, &o).unwrap();
        let mut scope = Assumptions::new();
        scope.assume_true(&mut cx, given).unwrap();
        let env = Env {
            lazy: Some(ALL),
            ..Env::process()
        };
        let mut q = Question::build(&mut cx, p, Some(&scope), &[], &bare(), env).unwrap();
        let np = cx.not(p).unwrap();
        let fails = holds_somewhere(&mut cx, &[given, np], w);
        let mut calls = 0;
        while q.complete.is_some() {
            calls += 1;
            let mut limits = Limits {
                conflicts: 1 + rng.below(3),
                propagations: 1 + rng.below(100 * calls),
            };
            match q.complete_step(&mut cx, &mut limits, None).unwrap() {
                None => stops += 1,
                Some(Outcome::Proved(_)) => {
                    assert!(!fails, "{text}");
                    proved += 1;
                }
                Some(Outcome::Refuted(m)) => {
                    let v = cx.eval(&[given, p], &m[..]).unwrap();
                    assert!(!v[0].is_zero() && v[1].is_zero(), "{text}");
                    refuted += 1;
                }
                Some(other) => panic!("{text}: {other:?}"),
            }
        }
    }
    assert!(
        proved > 5 && refuted > 20 && stops > 20,
        "{proved} {refuted} {stops}"
    );
}

/// Products of the same factors but for powers of two are tied to each other, at any widths,
/// by a statement that holds for all operands.
#[test]
fn records_with_related_operands_are_told_so() {
    let mut cx = Context::new();
    let o = ParseOptions::width(Width::W64);
    let cfg = bare();
    // The same significands, one placed higher by a shift the circuit does not know.
    for text in [
        "(s >u 8) | (x >>u 24 != 0) | (y >>u 24 != 0) | ((x << s) * y == (x * y) << s)",
        "udiv(x, y) == udiv((x ^ z) ^ z, (z ^ y) ^ z)",
    ] {
        let p = cx.parse(text, &o).unwrap();
        let env = Env {
            lazy: Some(Floor::SEARCH),
            ..Env::process()
        };
        let mut q = Question::build(&mut cx, p, None, &[], &cfg, env).unwrap();
        let out = q.solve(&mut cx, Limits::conflicts(20_000)).unwrap();
        assert!(matches!(out, Outcome::Proved(_)), "{text}: {out:?}");
        assert!(q.abstracted(), "{text}");
    }
}

/// Answers `p` in the kept circuit with a model, which is checked.
fn holds_in(inc: &mut Incremental, cx: &mut Context, p: Expr) {
    match inc.solve(cx, &[p], Limits::conflicts(100_000)).unwrap() {
        IncrementalAnswer::Sat(m) => assert!(!cx.eval(&[p], &m[..]).unwrap()[0].is_zero()),
        out => panic!("{out:?}"),
    }
}

/// By zero, the quotients of the same words at two widths differ.
#[test]
fn divisions_by_zero_at_two_widths_differ() {
    let o = ParseOptions::width(Width::W16);
    let mut cx = Context::new();
    let p = "(a == zext<16>(trunc<8>(x))) & (b == zext<16>(trunc<8>(y))) & \
             (udiv(a, b) == 0xffff) & (udiv(trunc<8>(x), trunc<8>(y)) == 0xff) & (urem(a, b) == 7)";
    let p = cx.parse(p, &o).unwrap();
    let mut inc = Incremental::new(1 << 20).with_records(Some(ALL));
    holds_in(&mut inc, &mut cx, p);
}

/// A longer product has a built one's bits only if it is of the same factors.
#[test]
fn a_built_product_is_of_its_own_factors() {
    let o = ParseOptions::width(Width::W32);
    let mut cx = Context::new();
    let mut inc = Incremental::new(1 << 20).with_records(Some(Floor::SEARCH));
    for p in [
        "trunc<16>(x) * trunc<16>(y) == 15",
        "(trunc<16>(x) * trunc<16>(y) == 15) & (x * (y ^ (z << 1)) == 21) & (x == 3)",
    ] {
        let p = cx.parse(p, &o).unwrap();
        holds_in(&mut inc, &mut cx, p);
    }
}

/// A multiplier the circuit had no room for is not one to share later.
#[test]
fn a_refused_product_is_not_remembered() {
    let o = ParseOptions::width(Width::W32);
    let mut refused = 0;
    for room in (60..2_000).step_by(43) {
        let mut cx = Context::new();
        let small = cx
            .parse("trunc<16>(x) * trunc<16>(y) == 0x7fff", &o)
            .unwrap();
        let large = cx.parse("(x * y == 0x12345679) & (x == 1)", &o).unwrap();
        let mut inc = Incremental::new(1 << 20)
            .with_records(Some(Floor::SEARCH))
            .with_question_nodes(room);
        let first = inc.solve(&mut cx, &[small], Limits::conflicts(1_000));
        let too_large = |a: &IncrementalAnswer| {
            matches!(a, IncrementalAnswer::Unknown(Unknown::TooLarge { .. }))
        };
        refused += usize::from(too_large(&first.unwrap()));
        // (Facts told before a refusal are kept, so asking again goes on.)
        for _ in 0..200 {
            let out = inc.solve(&mut cx, &[large], Limits::conflicts(100_000));
            let out = out.unwrap();
            assert!(!matches!(out, IncrementalAnswer::Unsat(_)), "room {room}");
            if !too_large(&out) {
                break;
            }
        }
    }
    assert!(refused > 3, "{refused}");
}

/// A predicate that never holds under a declaration may hold once it is withdrawn.
#[test]
fn a_withdrawn_declaration_refutes_nothing() {
    let o = ParseOptions::width(Width::W32);
    let mut cx = Context::new();
    let p = cx.parse("x * y != y", &o).unwrap();
    let x = cx.parse("x", &o).unwrap();
    let mut inc = Incremental::new(1 << 20).with_records(Some(Floor::SEARCH));
    let one = KnownBits::constant(&BitVec::one(Width::W32));
    cx.declare_known(x, one).unwrap();
    let out = inc.solve(&mut cx, &[p], Limits::conflicts(100_000));
    assert_eq!(out.unwrap(), IncrementalAnswer::Unsat(vec![0]));
    cx.declare_known(x, KnownBits::unknown(Width::W32)).unwrap();
    holds_in(&mut inc, &mut cx, p);
}

/// A predicate refuted in one context says nothing of the one in its place in another.
#[test]
fn predicates_refuted_in_another_context_are_gone() {
    let o = ParseOptions::width(Width::W32);
    let mut inc = Incremental::new(1 << 20).with_records(Some(Floor::SEARCH));
    let mut cx = Context::new();
    let never = "trunc<24>(x * y) != trunc<24>(x) * trunc<24>(y)";
    let never = cx.parse(never, &o).unwrap();
    let out = inc.solve(&mut cx, &[never], Limits::conflicts(100));
    assert_eq!(out.unwrap(), IncrementalAnswer::Unsat(vec![0]));
    // (Symbols made before it move a predicate to that place.)
    let (mut other, p) = (0..64)
        .find_map(|n| {
            let mut other = Context::new();
            for k in 0..n {
                other.symbol(k, Width::W8).unwrap();
            }
            let p = other.parse("x * y != 5", &o).unwrap();
            (p.index() == never.index()).then_some((other, p))
        })
        .unwrap();
    holds_in(&mut inc, &mut other, p);
}

/// A constraint that always holds proves nothing.
#[test]
fn a_constraint_that_always_holds_proves_nothing() {
    let o = ParseOptions::width(Width::W32);
    let mut cx = Context::new();
    let always = "trunc<24>(x * y) == trunc<24>(x) * trunc<24>(y)";
    let always = cx.parse(always, &o).unwrap();
    let p = cx.parse("x * y != 77", &o).unwrap();
    let mut scope = Assumptions::new();
    scope.assume_true(&mut cx, always).unwrap();
    let env = Env {
        lazy: Some(Floor::SEARCH),
        ..Env::process()
    };
    let mut q = Question::build(&mut cx, p, Some(&scope), &[], &bare(), env).unwrap();
    let out = q.solve(&mut cx, Limits::conflicts(100_000)).unwrap();
    assert!(matches!(out, Outcome::Refuted(_)), "{out:?}");
}

/// The second search answers from within the first: with a value for every symbol and array of
/// the question, and its work counted.
#[test]
fn the_search_of_the_complete_circuit_answers_the_question() {
    let w = Width::W16;
    let o = ParseOptions::width(w);
    for (text, proved) in [
        ("(x >u 0xff) | (y >u 0xff) | (x * y != 0xfb0b)", true),
        ("(x * y != 0x3039) | (x <u 2) | (y <u 2)", false),
    ] {
        let mut cx = Context::new();
        let arithmetic = cx.parse(text, &o).unwrap();
        // An array read at a product, and a symbol the simplifier drops.
        let m = cx.array_symbol("m", w, w).unwrap();
        let product = cx.parse("x * y", &o).unwrap();
        let (at_product, at_x) = (
            cx.array_select(m, product).unwrap(),
            cx.parse("x", &o).unwrap(),
        );
        let same = cx.eq(at_product, at_x).unwrap();
        let differs = cx.not(same).unwrap();
        let dropped = cx.parse("(z | t) - (z & t) != (z ^ t)", &o).unwrap();
        let p = cx.or(arithmetic, differs).unwrap();
        let p = cx.or(p, dropped).unwrap();
        let env = Env {
            lazy: Some(ALL),
            ..Env::process()
        };
        let cfg = bare().with_simplify(true);
        let mut q = Question::build(&mut cx, p, None, &[], &cfg, env).unwrap();
        let Some(Complete::Waiting(.., after)) = &mut q.complete else {
            panic!("no second search");
        };
        *after = Limits {
            conflicts: 0,
            propagations: 0,
        };
        let before = q.stats();
        let out = q.solve(&mut cx, Limits::conflicts(100_000)).unwrap();
        match out {
            Outcome::Proved(_) => assert!(proved),
            Outcome::Refuted(model) => {
                assert!(!proved);
                let arrays = q.array_model().cloned().unwrap();
                let v = cx.eval_with_arrays(&[p], &model[..], &arrays).unwrap();
                assert!(v[0].is_zero());
            }
            out => panic!("{out:?}"),
        }
        assert!(!q.abstracted());
        let stats = q.stats();
        assert_eq!(stats.searches, before.searches + 1);
        assert!(stats.propagations > before.propagations);
        assert_eq!(
            stats.last_propagations,
            stats.propagations - before.propagations
        );
        assert_eq!(stats.last_conflicts, stats.conflicts - before.conflicts);
    }
}
