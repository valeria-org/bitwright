//! Checker and compiler tests: sound rules pass, unsound rules are refuted with a
//! counterexample, malformed rules are rejected with the right diagnostic.

use super::*;
use crate::rules::{CompileError, RuleProgram};

fn program(body: &str) -> RuleProgram {
    let src = format!("bitwright 1;\ngroup t {{\n{body}\n}}\n");
    RuleProgram::compile(&src).unwrap_or_else(|e| panic!("{}", e.render("t.bwr", &src)))
}

fn compile_err(body: &str) -> CompileError {
    let src = format!("bitwright 1;\ngroup t {{\n{body}\n}}\n");
    match RuleProgram::compile(&src) {
        Ok(_) => panic!("expected a compile error for:\n{body}"),
        Err(e) => e,
    }
}

fn codes(e: &CompileError) -> Vec<&'static str> {
    e.diagnostics
        .iter()
        .filter(|d| d.level == crate::rules::Level::Error)
        .map(|d| d.code)
        .collect()
}

fn check_one(body: &str) -> RuleCheck {
    let p = program(body);
    assert_eq!(p.rules().len(), 1);
    check_rule(&p.rules()[0], &CheckConfig::default())
}

#[test]
fn sound_rules_pass() {
    for body in [
        "identity add_and_or<W>(x: W, y: W) { (x & y) + (x | y) <=> x + y }",
        "identity xor_and<W>(x: W, y: W) { (x ^ y) + 2 * (x & y) <=> x + y }",
        "rule and_absorb<W>(x: W, y: W) { x & (x | y) => x }",
        "rule neg_not<W>(x: W) { -(~x) => x + 1 }",
        "rule not_neg<W>(x: W) { ~(-x) => x - 1 }",
        "rule mul_pow2<W>(x: W, c: const W) { x * c => x << k if is_pow2(c) let k: W = ctz(c) }",
        "rule mask_redundant<W>(x: W, c: const W) { x & c => x if zero_bits(x, ~c) }",
        "rule add_disjoint<W>(x: W, y: W) { x + y => x | y if disjoint(x, y) }",
        "rule eq_eq_distinct<W>(a: W, b: W, c: W) { (a == b) & (a == c) => false if proves(b != c) }",
        "rule sext_from_sign_word<W, U>(a: W) where W < U, U <= 2 * W { \
            zext<U>(a) | (zext<U>(a >>s (W - 1)) << W) => sext<U>(a) }",
        "rule divmod<W>(x: W, y: W) { sdiv(x, y) * y + srem(x, y) => x }",
        "rule zext_trunc<W, N>(x: W) where N < W { zext<W>(trunc<N>(x)) => x & lowmask(N) }",
        "rule ult_zero<W>(x: W) { x <u 1 => x == 0 }",
    ] {
        let c = check_one(body);
        assert!(c.is_sound(), "{body}\n{:?}\n{}", c.verdict, c.evidence);
        assert!(
            c.evidence.exhaustive_cases > 0 && c.evidence.guard_true_cases() > 0,
            "{body}"
        );
    }
}

#[test]
fn unsound_rules_are_refuted() {
    for (body, why) in [
        (
            "rule sext_unbounded<W, U>(a: W) where W < U { \
                zext<U>(a) | (zext<U>(a >>s (W - 1)) << W) => sext<U>(a) }",
            "missing U <= 2W",
        ),
        (
            "rule eq_eq_adjacent<W>(a: W, b: const W, c: const W) { \
                (a == b) & (a == c) => false if b <=s c - 1 }",
            "c - 1 wraps at the signed minimum",
        ),
        (
            "rule inc_below<W>(x: W) { (x + 1) <u x => false }",
            "wraps at all ones",
        ),
        (
            "rule shl_lshr<W>(x: W, c: const W) { (x << c) >>u c => x }",
            "loses high bits",
        ),
        (
            "rule udiv_self<W>(x: W) { udiv(x, x) => 1 }",
            "udiv(0, 0) = ones",
        ),
        (
            "rule rotl_rotl<W>(x: W, a: const W, b: const W) { rotl(rotl(x, a), b) => rotl(x, a + b) }",
            "a + b wraps mod 2^W, not mod W",
        ),
        (
            "rule mask_wrong<W>(x: W, c: const W) { x & c => x if zero_bits(x, c) }",
            "wrong mask",
        ),
        (
            "identity sub_comm<W>(x: W, y: W) { x - y <=> y - x }",
            "not commutative",
        ),
    ] {
        let c = check_one(body);
        match &c.verdict {
            Verdict::Unsound(cex) => {
                // The counterexample really is one.
                assert_ne!(cex.lhs, cex.rhs, "{body}");
            }
            v => panic!("{why}: expected a counterexample for\n{body}\ngot {v:?}"),
        }
    }
}

#[test]
fn counterexamples_are_small_and_readable() {
    let c = check_one("rule udiv_self<W>(x: W) { udiv(x, x) => 1 }");
    let Verdict::Unsound(cex) = c.verdict else {
        panic!()
    };
    // At W = 1, udiv(0, 0) = ones = 1: the first counterexample is at W = 2.
    assert_eq!(cex.widths, vec![("W".to_string(), 2)]);
    assert_eq!(cex.params[0].1.to_u64(), Some(0));
    assert_eq!(
        cex.to_string(),
        "W = 2; x = 0x0:2: lhs = 0x3:2, rhs = 0x1:2"
    );
}

/// `one_use` is about sharing, not values: the checker takes it as true, so a rule is as sound
/// with it as without; it names a parameter or a subterm of the pattern.
#[test]
fn one_use_is_true_for_the_checker() {
    let c = check_one(
        "rule hoist<W>(x: W, k: const W, m: const W) {
             (x << k) & m => (x & c) << k if one_use(x << k) let c: W = m >>u k
         }",
    );
    assert!(c.is_sound(), "{:?}", c.verdict);
    assert!(c.evidence.guard_true_cases() > 0);
    let p = program("rule by_param<W>(x: W, y: W) { (x + y) & y => x if one_use(y) }");
    assert_eq!(p.rules().len(), 1);
}

#[test]
fn malformed_rules_are_rejected() {
    let cases: &[(&str, &str)] = &[
        (
            "rule neg_fact<W>(x: W, c: const W) { x & c => x if !zero_bits(x, c) }",
            "BW0106",
        ),
        (
            "rule impure<W>(x: W, y: W) { x & y => x if x == y }",
            "BW0105",
        ),
        (
            "identity guarded<W>(x: W) { x + 0 <=> x if true }",
            "BW0304",
        ),
        (
            "identity kinds<W>(x: W, c: const W) { x + c <=> c + x }",
            "BW0304",
        ),
        (
            "identity one_side<W>(x: W, y: W) { x & (x | y) <=> x }",
            "BW0304",
        ),
        (
            "rule grows<W>(x: W) where W > 1 { x << 1 => x * 2 }",
            "BW0302",
        ),
        // Termination is not a lint: it cannot be allowed away.
        (
            "#[allow(BW0302)] rule grows<W>(x: W) where W > 1 { x << 1 => x * 2 }",
            "BW0002",
        ),
        (
            "rule disjoint_expr<W>(x: W, y: W) { x + y => x | y if disjoint(x, y + 1) }",
            "BW0104",
        ),
        ("rule dup<W>(x: W) { x + x => x * x * x }", "BW0302"),
        // Smaller, but duplicates x: violates the variable condition (could loop).
        (
            "rule dup_small<W>(x: W, y: W) { x & (y & (y & y)) => x * x }",
            "BW0302",
        ),
        ("rule typed<W>(x: W) { x | x => x ^ lowmask(8) }", "BW0107"),
        ("rule unbound<W>(x: W, y: W) { x => y }", "BW0103"),
        ("rule widths<W, U>(x: W, y: U) { x + y => x }", "BW0101"),
        (
            "rule bad_proves<W>(x: W, y: W) { x & y => x if proves(x & y) }",
            "BW0104",
        ),
        (
            "rule proves_compound<W>(x: W, y: W) { x & y => x if proves(x + 1 == y) }",
            "BW0104",
        ),
        (
            "rule let_in_pattern<W>(x: W, c: const W) { x + k => x let k: W = c }",
            "BW0103",
        ),
        ("rule mystery<W>(x: W) { x => nope }", "BW0103"),
        // `one_use` names a node of the pattern, and cannot be negated.
        (
            "rule not_there<W>(x: W, c: const W) { (x << 1) & c => x if one_use(x << 2) }",
            "BW0104",
        ),
        (
            "rule neg_use<W>(x: W, c: const W) { (x << 1) & c => x if !one_use(x << 1) }",
            "BW0106",
        ),
        ("rule lowercase<w>(x: w) { x => x }", "BW0102"),
    ];
    for (body, code) in cases {
        let e = compile_err(body);
        assert!(
            codes(&e).contains(code),
            "{body}: expected {code}, got {:?}",
            e.diagnostics
        );
    }
}

#[test]
fn termination_order_orients_canonical_forms() {
    let p = program(
        "rule a<W>(x: W, c: const W) { x * c => x << k if is_pow2(c) let k: W = ctz(c) }
         rule b<W>(x: W, y: W) { x + y => x | y if disjoint(x, y) }
         identity c<W>(x: W, y: W, z: W) { x * (y + z) <=> x * y + x * z }",
    );
    assert!(p.rules()[0].is_directed());
    assert!(p.rules()[1].is_directed());
    assert!(
        !p.rules()[2].is_directed(),
        "distribution grows: search only"
    );
    assert!(p.diagnostics().iter().any(|d| d.code == "BW0409"));
}

#[test]
fn rule_ids_ignore_names_and_formatting() {
    let a = program("rule a<W>(x: W, y: W) { x & (x | y) => x }");
    let b = program("rule other_name<V>(p: V, q: V) {\n  p & (p | q)\n  => p\n}");
    let c = program("rule a<W>(x: W, y: W) { x | (x & y) => x }");
    assert_eq!(a.rules()[0].id, b.rules()[0].id);
    assert_ne!(a.rules()[0].id, c.rules()[0].id);
}

#[test]
fn ledger_round_trips_and_detects_drift() {
    let p = program(
        "identity add_and_or<W>(x: W, y: W) { (x & y) + (x | y) <=> x + y }
         rule and_absorb<W>(x: W, y: W) { x & (x | y) => x }
         rule udiv_self<W>(x: W) { udiv(x, x) => 1 }",
    );
    let checks = check_program(&p, &CheckConfig::default());
    let ledger = Ledger::from_checks(&checks);
    let text = ledger.render();
    assert_eq!(Ledger::parse(&text).unwrap(), ledger);
    assert!(ledger.vouches_for("t::and_absorb", p.rules()[1].id));
    assert!(
        !ledger.vouches_for("t::udiv_self", p.rules()[2].id),
        "unsound rules are not entered"
    );
    let edited = text.replace("and_absorb", "and_absorbed");
    assert!(!ledger.diff(&Ledger::parse(&edited).unwrap()).is_empty());
}

#[test]
fn diagnostics_render_with_positions() {
    let src = "bitwright 1;\ngroup t {\n  rule impure<W>(x: W, y: W) { x & y => x if x == y }\n}\n";
    let e = RuleProgram::compile(src).unwrap_err();
    let text = e.render("rules.bwr", src);
    assert!(text.contains("error[BW0105]"), "{text}");
    assert!(text.contains("rules.bwr:3:"), "{text}");
    assert!(text.contains('^'), "{text}");
}

#[test]
fn unreachable_patterns_are_flagged() {
    let flagged = |body: &str| {
        program(body)
            .diagnostics()
            .iter()
            .any(|d| d.code == "BW0402")
    };
    for body in [
        "rule sub_const<W>(x: W, c: const W) { (x - c) + c => x }",
        "rule add_zero<W>(x: W) { x + 0 => x }",
        "rule not_not<W>(x: W) { ~~x => x }",
        "rule xor_self<W>(x: W, y: W) where W > 1 { (x ^ x) + y => y }",
    ] {
        assert!(flagged(body), "{body}");
    }
    for body in [
        "rule and_absorb<W>(x: W, y: W) { x & (x | y) => x }",
        "rule mul_pow2<W>(x: W, c: const W) { x * c => x << k if is_pow2(c) let k: W = ctz(c) }",
        "rule ugt_form<W>(x: W, y: W) { (x >u y) & (x == y) => false }",
        "rule const_left<W>(x: W, c: const W) { (c + x) + c => x + (c + c) }",
        "rule sext_from_sign_word<W, U>(a: W) where W < U, U <= 2 * W { \
            zext<U>(a) | (zext<U>(a >>s (W - 1)) << W) => sext<U>(a) }",
    ] {
        assert!(!flagged(body), "{body}");
    }
}

// ----- the built-in corpus ----------------------------------------------------------------------

const CORE: &str = crate::rules::corpus::CORE;
const CORE_LEDGER: &str = crate::rules::corpus::CORE_LEDGER;

fn core() -> RuleProgram {
    RuleProgram::compile(CORE).unwrap_or_else(|e| panic!("{}", e.render("core.bwr", CORE)))
}

#[test]
fn corpus_compiles_cleanly() {
    let p = core();
    let loud: Vec<_> = p
        .diagnostics()
        .iter()
        .filter(|d| d.level >= crate::rules::Level::Warning || d.code == "BW0407")
        .map(|d| d.render("core.bwr", CORE))
        .collect();
    assert!(loud.is_empty(), "{}", loud.join("\n"));
}

/// The engine compiles the corpora without repeating these checks: the same rules.
#[test]
fn trusted_compiles_are_the_same_programs() {
    for src in [CORE, crate::rules::corpus::EQSAT] {
        let full = RuleProgram::compile(src).unwrap();
        let fast = RuleProgram::compile_trusted(src).unwrap();
        assert_eq!(full.rules().len(), fast.rules().len());
        for (a, b) in full.rules().iter().zip(fast.rules()) {
            assert_eq!((a.id, &a.name, a.decreasing), (b.id, &b.name, b.decreasing));
            assert_eq!(a.admitted_widths, b.admitted_widths, "{}", a.name);
        }
        let groups = |p: &RuleProgram| {
            p.groups()
                .iter()
                .map(|g| (g.name.clone(), g.rules.clone()))
                .collect::<Vec<_>>()
        };
        assert_eq!(groups(&full), groups(&fast));
    }
}

/// The checker's pass over the core corpus, once: `corpus_is_sound` and
/// `corpus_ledger_is_fresh` read the same checks.
fn corpus_checks() -> &'static Vec<RuleCheck> {
    static CHECKS: std::sync::OnceLock<Vec<RuleCheck>> = std::sync::OnceLock::new();
    CHECKS.get_or_init(|| check_program(&core(), &CheckConfig::default()))
}

#[test]
fn corpus_is_sound() {
    for c in corpus_checks() {
        assert!(c.is_sound(), "{}: {:?} ({})", c.name, c.verdict, c.evidence);
        assert!(
            c.evidence.guard_true_cases() > 0,
            "{}: the guard never held",
            c.name
        );
    }
}

#[test]
fn corpus_examples_fire() {
    let p = core();
    for rule in p.rules() {
        for (input, output) in &rule.examples {
            let mut cx = crate::Context::new();
            let o = crate::ParseOptions::width(crate::Width::W8);
            let e = cx
                .parse(input, &o)
                .unwrap_or_else(|err| panic!("{}: {input}: {err}", rule.name));
            let root = cx.id(e).unwrap();
            let got = crate::rules::apply::try_apply(&mut cx, rule, root)
                .unwrap_or_else(|| panic!("{}: does not fire on `{input}`", rule.name));
            let want = cx
                .parse(output, &o)
                .unwrap_or_else(|err| panic!("{}: {output}: {err}", rule.name));
            assert_eq!(
                cx.handle(got),
                want,
                "{}: `{input}` gave `{}`, expected `{output}`",
                rule.name,
                cx.display(cx.handle(got))
            );
        }
    }
}

/// Every pattern is written in the form the standard engine keeps: no rule or pass rewrites a
/// part of an instance first and loses what the rule gives there.
#[test]
fn corpus_rules_are_not_preempted() {
    let found = preempted(&crate::engine::Engine::standard(), &core());
    let found: Vec<String> = found.iter().map(ToString::to_string).collect();
    assert!(
        found.is_empty(),
        "patterns the engine rewrites before they match; write them in the form it keeps:
{}",
        found.join(
            "
"
        )
    );
}

/// A rule written against `(x << 1) & m` is preempted by the canonical `(x & (m >>u 1)) << 1`;
/// the same rule written in that form is not. (The engine runs only the canonicalization, so
/// that nothing else joins the two.)
#[test]
fn preempted_finds_patterns_in_a_spelling_the_engine_drops() {
    use crate::engine::{Engine, Phase, Strategy};
    let with = |p: &RuleProgram| {
        Engine::builder()
            .builtin()
            .unproven_program(p.clone())
            .allow_unproven(true)
            .strategy(Strategy::new(
                "t",
                vec![Phase::Local {
                    groups: vec!["core.shift_canonical".into(), "t".into()],
                }],
            ))
            .build()
            .unwrap()
    };
    let masked_shift = program(
        "rule sum<W>(x: W, c: const W, m: const W) {
             (x ^ c) + ((x << 1) & m) => x + c if m == c << 1
         }",
    );
    let found = preempted_rule(&with(&masked_shift), &masked_shift.rules()[0]).expect("preempted");
    let (by, ..) = found.first.clone().unwrap();
    assert_eq!(by, "core.shift_canonical::and_shl_const", "{found}");
    let shifted_and = program("rule sum<W>(x: W, y: W) { (x ^ y) + ((x & y) << 1) => x + y }");
    assert_eq!(
        preempted_rule(&with(&shifted_and), &shifted_and.rules()[0]),
        None
    );
}

/// A rule another rule always gets to first, with the same result, is shadowed; one that
/// fires on some instances is not.
#[test]
fn preempted_finds_rules_that_never_fire() {
    use crate::engine::{Engine, Strategy};
    let p = program(
        "rule dup<W>(x: W) { x & ~x => 0 }
         rule split_c<W>(x: W, c: const W, m: const W, n: const W) {
             (x & m) + ((x & n) | c) => (x & k) + c if (m & n) == 0 && (c & n) == 0 let k: W = m | n
         }",
    );
    let engine = Engine::builder()
        .builtin()
        .unproven_program(p.clone())
        .allow_unproven(true)
        .strategy(Strategy::standard().with_rule_groups(&["t"]))
        .build()
        .unwrap();
    let found = preempted_rule(&engine, &p.rules()[0]).expect("shadowed");
    assert_eq!(found.kind, PreemptionKind::Shadowed, "{found}");
    assert_eq!(found.first.unwrap().0, "core.bitwise::and_not_self");
    assert_eq!(preempted_rule(&engine, &p.rules()[1]), None);
}

#[test]
fn corpus_ledger_is_fresh() {
    let ledger = Ledger::from_checks(corpus_checks());
    let checked_in = Ledger::parse(CORE_LEDGER).unwrap();
    let diff = ledger.diff(&checked_in);
    assert!(
        diff.is_empty(),
        "the proof ledger is stale; run `cargo test -p bitwright -- --ignored write_corpus_ledger`:\n{}",
        diff.join("\n")
    );
}

/// Regenerates `core.bwr.proof` (run explicitly with `--ignored`).
#[test]
#[ignore = "writes the checked-in ledger"]
fn write_corpus_ledger() {
    let p = core();
    let ledger = Ledger::from_checks(&check_program(&p, &CheckConfig::default()));
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/src/rules/corpus/core.bwr.proof"
    );
    std::fs::write(path, ledger.render()).unwrap();
    let e = eqsat_corpus();
    let ledger = Ledger::from_checks(&check_program(&e, &CheckConfig::default()));
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/src/rules/corpus/eqsat.bwr.proof"
    );
    std::fs::write(path, ledger.render()).unwrap();
}

/// End-to-end soundness of rule application (matcher, fact guards, instantiation): instances
/// of every corpus pattern, with parameters replaced by random subexpressions, are rewritten
/// with `try_apply` and the result is compared with the input exhaustively over its symbols.
/// The checker proves each rule's semantics; this proves the engine-side reading of it.
#[test]
fn corpus_application_is_sound() {
    application_is_sound(&core(), 200, 6000);
}

/// [`corpus_application_is_sound`] with three times the instances per rule.
#[test]
#[ignore = "heavy: run with --release -- --ignored"]
fn corpus_application_is_sound_heavy() {
    application_is_sound(&core(), 600, 6000);
}

/// Sound rules that exercise the guard and template features the corpus does not: `nonzero`,
/// a `proves` whose two operands can be one node, a swapped comparison, `select`, `sext`,
/// `zext` and `extract` in templates, and width literals.
const APPLY_FIXTURE: &str = r#"
bitwright 1;
group fixture {
    rule udiv_self_nz<W>(x: W) { udiv(x, x) => 1 if nonzero(x) }
    rule urem_lt<W>(a: W, b: W, c: W) { urem(a, b) <u c => true if proves(a <u c) }
    rule uge_spelled<W>(a: W, b: W) { (b <u a) | (a == b) => a >=u b }
    rule and_sext_bool<W>(c: 1, x: W) where 1 < W { x & sext<W>(c) => select(c, x, 0) }
    rule sext_masked<W, U>(a: W) where W < U { sext<U>(a) & lowmask(W) => zext<U>(a) }
    rule trunc_high<W, N>(x: W) where N < W { trunc<N>(x >>s (W - N)) => extract<W - N, N>(x) }
}
"#;

#[test]
fn fixture_application_is_sound() {
    let p = RuleProgram::compile(APPLY_FIXTURE)
        .unwrap_or_else(|e| panic!("{}", e.render("fixture.bwr", APPLY_FIXTURE)));
    let loud: Vec<_> = p
        .diagnostics()
        .iter()
        .filter(|d| d.level >= crate::rules::Level::Warning)
        .collect();
    assert!(loud.is_empty(), "{loud:?}");
    for c in check_program(&p, &CheckConfig::default()) {
        assert!(c.is_sound(), "{}: {:?} ({})", c.name, c.verdict, c.evidence);
    }
    application_is_sound(&p, 600, 6000);
}

/// `rounds` instances per rule, and up to `more` for a rule that has not fired yet (a guard
/// on facts random operands rarely prove).
fn application_is_sound(p: &RuleProgram, rounds: usize, more: usize) {
    use crate::expr::FnEnv;
    use crate::rules::ParamKind;
    use crate::testutil::{Gen, Rng};

    let mut g = Gen {
        rng: Rng(0xa991_7e5d),
        max_w: 5,
        vars: Vec::new(),
    };
    for rule in p.rules() {
        // A stream per rule, so adding or changing a rule changes no other rule's instances.
        g.rng = Rng(rule.name.bytes().fold(0xa991_7e5d, |h: u64, b| {
            (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
        }));
        let mut fired = 0u32;
        let assignments: Vec<Vec<u16>> = crate::rules::width_assignments(rule)
            .into_iter()
            .filter(|ws| ws.iter().all(|&w| w <= 5))
            .filter(|ws| crate::rules::eval::well_formed(rule, rule.lhs, ws, true).is_ok())
            .collect();
        for round in 0..more {
            if round >= rounds && fired > 0 {
                break;
            }
            let ws = &assignments[round % assignments.len()];
            let mut cx = crate::Context::new();
            let pw: Vec<u16> = rule
                .params
                .iter()
                .map(|q| q.width.eval(ws) as u16)
                .collect();
            // Powers of two, low masks, values below the width (shift amounts), random values,
            // and the complement of the previous constant of the same width (guards pairing
            // complementary masks).
            let mut consts: Vec<BitVec> = Vec::new();
            for &w in &pw {
                let w16 = Width::new(w).unwrap();
                let prev = consts.iter().rev().find(|c| c.width() == w16).copied();
                let c = match (g.rng.below(6), prev) {
                    (0, _) => {
                        let k = BitVec::wrapping_from_u64(w16, g.rng.below(u64::from(w)));
                        BitVec::apply_bin(crate::BinOp::Shl, &BitVec::one(w16), &k).unwrap()
                    }
                    (1, _) => {
                        BitVec::wrapping_from_u64(w16, (1u64 << g.rng.below(u64::from(w) + 1)) - 1)
                    }
                    (2, _) => BitVec::wrapping_from_u64(w16, g.rng.below(u64::from(w))),
                    (5, Some(p)) => BitVec::apply_un(crate::UnOp::Not, &p).unwrap(),
                    _ => g.constant(w),
                };
                consts.push(c);
            }
            let Some(root) = crate::rules::matcher::build_pattern(&mut cx, rule, ws, &consts)
            else {
                continue;
            };
            // Replace the non-constant parameters' symbols by random subexpressions.
            let mut map = Vec::new();
            for (q, &w) in rule.params.iter().zip(&pw) {
                if q.kind == ParamKind::Const {
                    continue;
                }
                let from = cx
                    .symbol(format!("${}", q.name).as_str(), Width::new(w).unwrap())
                    .unwrap();
                let depth = g.rng.below(3) as u32;
                let (to, _) = g.expr(&mut cx, w, depth);
                map.push((from, to));
            }
            let input = cx.handle(root);
            let input = cx.substitute(&[input], &map).unwrap()[0];
            let input_id = cx.id(input).unwrap();
            let Some(out) = crate::rules::apply::try_apply(&mut cx, rule, input_id) else {
                continue;
            };
            fired += 1;
            // Every real application decreases the ground order (termination, including
            // the effect of construction canonicalization on the template).
            if rule.decreasing {
                assert!(
                    crate::rules::order::ground_greater(&cx, input_id, out) == Some(true),
                    "{}: `{}` rewrote to `{}`, which is not smaller",
                    rule.name,
                    cx.display(input),
                    cx.display(cx.handle(out))
                );
            }
            let out = cx.handle(out);
            let syms = cx.symbols_in(&[input, out]).unwrap();
            let bits: u32 = syms
                .iter()
                .map(|&s| u32::from(cx.symbol_width(s).unwrap().bits()))
                .sum();
            let cases: u64 = if bits <= 12 { 1 << bits } else { 4096 };
            for case in 0..cases {
                let mut vals = Vec::new();
                let mut rest = case;
                for &s in &syms {
                    let w = cx.symbol_width(s).unwrap();
                    let v = if bits <= 12 {
                        let v = rest & ((1u64 << w.bits()) - 1);
                        rest >>= w.bits();
                        v
                    } else {
                        g.rng.next()
                    };
                    vals.push((
                        cx.symbol_key(s).unwrap().clone(),
                        BitVec::wrapping_from_u64(w, v),
                    ));
                }
                let env = FnEnv(|k: &crate::SymbolKey, _| {
                    vals.iter().find(|(kk, _)| kk == k).map(|(_, v)| *v)
                });
                let r = cx.eval(&[input, out], &env).unwrap();
                // A `#[float_values]` rule may turn a NaN into another.
                let nan = |v: &BitVec| {
                    rule.values_format(ws)
                        .is_some_and(|f| f.test(crate::fp::FpTest::Nan, v) == Ok(true))
                };
                if rule.float_values && nan(&r[0]) && nan(&r[1]) {
                    continue;
                }
                assert_eq!(
                    r[0],
                    r[1],
                    "{}: `{}` rewrote to `{}`, which differs at {vals:?}",
                    rule.name,
                    cx.display(input),
                    cx.display(out)
                );
            }
        }
        assert!(fired > 0, "{}: never fired on a random instance", rule.name);
    }
}

// ----- regressions from the M3 review ----------------------------------------------------------

/// Parses `src` with 4-bit default symbols and applies `rule` of `program` at the root.
fn apply_to(
    program: &RuleProgram,
    rule: &str,
    src: &str,
    w: u16,
) -> (crate::Context, Expr, Option<Expr>) {
    let rule = program
        .rules()
        .iter()
        .find(|r| r.name.ends_with(rule))
        .unwrap();
    let mut cx = crate::Context::new();
    let e = cx
        .parse(src, &crate::ParseOptions::width(Width::new(w).unwrap()))
        .unwrap();
    let id = cx.id(e).unwrap();
    let out = crate::rules::apply::try_apply(&mut cx, rule, id).map(|o| cx.handle(o));
    (cx, e, out)
}

use crate::Expr;

#[test]
fn where_constraints_hold_at_application() {
    // U = 16 > 2W: the corpus rule does not apply (it would be wrong there).
    let (_, _, out) = apply_to(
        &core(),
        "sext_from_sign_word",
        "zext<16>(p) | (zext<16>(p >>s 3) << 4)",
        4,
    );
    assert_eq!(out, None);
    // U = 8 = 2W: it does.
    let (mut cx, _, out) = apply_to(
        &core(),
        "sext_from_sign_word",
        "zext<8>(p) | (zext<8>(p >>s 3) << 4)",
        4,
    );
    let want = cx
        .parse(
            "sext<8>(p)",
            &crate::ParseOptions::width(Width::new(4).unwrap()),
        )
        .unwrap();
    assert_eq!(out, Some(want));
}

#[test]
fn closed_subterms_only_match_where_checked() {
    // `k` is 1 for W > 4 and 0 at W = 4, where `zext<4>(1:4)` is not a node the builder makes,
    // so the checker skips W = 4; the matcher must skip it too.
    let p = program(
        "rule z<W>(x: W, y: W) where W >= 4 { (x & zext<W>(1:4)) ^ (y & zext<W>(1:4)) => (x ^ y) & k \
         let k: W = zext<W>(W:16 != 4:16) }",
    );
    let c = check_rule(&p.rules()[0], &CheckConfig::default());
    assert!(c.is_sound(), "{:?}", c.verdict);
    let (_, _, out) = apply_to(&p, "z", "(p & 1) ^ (q & 1)", 4);
    assert_eq!(out, None, "rewrote at an unchecked width");
    let (mut cx, _, out) = apply_to(&p, "z", "(p & 1) ^ (q & 1)", 8);
    let want = cx
        .parse(
            "(p ^ q) & 1",
            &crate::ParseOptions::width(Width::new(8).unwrap()),
        )
        .unwrap();
    assert_eq!(out, Some(want));
}

#[test]
fn sound_needs_the_guard_to_hold_in_both_tiers() {
    // The guard never holds at the exhaustive widths: not Sound.
    let c = check_one(
        "rule bad<W>(x: W, y: W) where W >= 3 { x ^ y => x if (W:16 >=u 20:16) && proves(y == k) let k: W = (ones >>u 3) - W }",
    );
    assert!(!c.is_sound(), "{:?} {}", c.verdict, c.evidence);
    // A rule true at small widths and false at a wide one whose guard needs a specific value:
    // steered sampling finds the counterexample.
    // (`k` is 0 up to W = 16, then an unremarkable value no unsteered sample hits.)
    let c = check_one(
        "rule bad2<W>(x: W, y: W) where W >= 6 { x ^ y => x if proves(y == k) let k: W = ((ones >>u 16) * 37) << 1 }",
    );
    assert!(
        matches!(c.verdict, Verdict::Unsound(_)),
        "{:?} {}",
        c.verdict,
        c.evidence
    );
    // Sound everywhere, but the guard only holds above the exhaustive widths: inconclusive.
    let c = check_one("rule wide<W>(x: W) { x & x => x if W:16 >=u 20:16 }");
    assert_eq!(
        c.verdict,
        Verdict::Inconclusive("the guard never held in the exhaustive tier")
    );
    // ... and the converse: a guard that only holds at small widths says nothing wide.
    let c = check_one("rule narrow<W>(x: W) { x & x => x if W:16 <=u 3:16 }");
    assert_eq!(
        c.verdict,
        Verdict::Inconclusive("the guard never held in the sampled tier")
    );
    // A guarded rule whose admitted widths are all small is complete without sampling.
    let c = check_one("rule small<W>(x: W) where W <= 4 { x & x => x }");
    assert!(
        c.is_sound() && c.evidence.complete,
        "{:?} {}",
        c.verdict,
        c.evidence
    );
}

#[test]
fn ledger_vouches_only_for_sound_rules() {
    let p = program(
        "rule bad<W>(x: W, y: W) where W >= 20 { x ^ y => x if proves(y == k) let k: W = (ones >>u 3) - W }",
    );
    let checks = check_program(&p, &CheckConfig::default());
    assert!(!checks[0].is_sound());
    let l = Ledger::from_checks(&checks);
    assert!(!l.vouches_for(&checks[0].name, checks[0].id));
    assert!(Ledger::parse("# bitwright proof ledger v1. Generated; do not edit.\n").is_err());
    let stale = l.render().replacen("ledger v3", "ledger v2", 1);
    assert!(Ledger::parse(&stale).unwrap_err().contains("Regenerate"));
}

#[test]
fn rule_ids_see_leaf_widths() {
    let a = program("rule r<W>(x: W, y: W) { x & y => x if proves(y == 0) || (200:16 <s 0:16) }");
    let b = program("rule r<W>(x: W, y: W) { x & y => x if proves(y == 0) || (200:8 <s 0:8) }");
    assert_ne!(a.rules()[0].id, b.rules()[0].id);
    // A width variable the pattern cannot bind is an error, not a rule that never fires.
    assert_eq!(
        codes(&compile_err(
            "rule and_absorb_or<W, U>(x: W, y: W) { x & (x | y) => x }"
        )),
        ["BW0102"]
    );
}

#[test]
fn looping_rules_are_rejected() {
    for body in [
        // A closed subterm is one constant, not three nodes.
        "rule a<W>(x: W) { x ^ (1 + 1 - 1) => ~(~x ^ 1) }",
        // Extract offsets are compared structurally, never as strings.
        "rule b<W>(x: W) where W == 16 { extract<8, 1>(rotl(x, 6:W)) => extract<20 - W, 1>(rotl(x, 2:W)) }",
        "rule c<W>(x: W) where W == 16 { extract<4, 1>(rotl(x, 2:W)) => extract<24 - W, 1>(rotl(x, 6:W)) }",
        // Commutative operands are a multiset: reordering is not a decrease.
        "rule d<W>(x: W, y: W) { (x ^ y) & (x | y) => (x | y) & (x ^ y) }",
        // A comparison is compared in its stored form.
        "rule e<W>(x: W, y: W) { y >u x => x <u y }",
    ] {
        assert!(codes(&compile_err(body)).contains(&"BW0302"), "{body}");
    }
}

#[test]
fn hostile_rule_text_is_rejected_not_crashed() {
    let deep_unary = format!("rule r<W>(x: W) {{ {}x => x }}", "~".repeat(100_000));
    assert!(codes(&compile_err(&deep_unary)).contains(&"BW0100"));
    let deep_width = format!(
        "rule r<W>(x: W) where W < {}W{} {{ x & x => x }}",
        "(".repeat(200_000),
        ")".repeat(200_000)
    );
    assert!(codes(&compile_err(&deep_width)).contains(&"BW0100"));
    let huge = "rule r<W>(x: W) where W < 1048576 * 1048576 * 1048576 * 1048576 { x & x => x }";
    assert!(codes(&compile_err(huge)).contains(&"BW0102"));
    // Junk yields a bounded number of diagnostics.
    let junk = format!("bitwright 1;\n{}", "junk ".repeat(100_000));
    let e = RuleProgram::compile(&junk).unwrap_err();
    assert!(e.diagnostics.len() <= 2, "{}", e.diagnostics.len());
    let many = format!(
        "bitwright 1;\ngroup g {{\n{}}}\n",
        "rule r<W>(x: W) { x => }\n".repeat(1000)
    );
    let e = RuleProgram::compile(&many).unwrap_err();
    assert!(e.diagnostics.len() <= 102, "{}", e.diagnostics.len());
    // Attributes before a group are an error, not silently dropped.
    let e = RuleProgram::compile("bitwright 1;\n#[allow(BW0302)]\ngroup g {}\n").unwrap_err();
    assert!(codes(&e).contains(&"BW0002"));
}

#[test]
fn validation_work_is_bounded() {
    let src = "bitwright 1;\ngroup g {\nrule r<W, U>(x: W, y: U) { concat(x ^ x, y) => concat(0, y) }\n}\n";
    let mut opts = crate::rules::CompileOptions::default();
    opts.limits.max_work = 1000;
    let e = RuleProgram::compile_with(src, &opts).unwrap_err();
    assert!(codes(&e).contains(&"BW0100"));
}

#[test]
fn guards_cannot_hide_facts_or_loop_lets() {
    for (body, code) in [
        (
            "rule r<W>(x: W, c: const W) { x & c => x if nonzero(c) != is_pow2(1:W) }",
            "BW0101",
        ),
        (
            "rule r<W>(x: W, c: const W) { x & c => x & k let k: W = k }",
            "BW0105",
        ),
        (
            "rule r<W>(x: W, c: const W) { x & c => x & a let a: W = b let b: W = a }",
            "BW0105",
        ),
    ] {
        assert!(codes(&compile_err(body)).contains(&code), "{body}");
    }
}

#[test]
fn widths_determined_only_by_a_sum_still_match() {
    let p = program(
        "rule cc<W, U>(x: W, y: U, z: W, t: U) { concat(x ^ z, y ^ t) => concat(x, y) ^ concat(z, t) }",
    );
    assert!(
        !p.diagnostics().iter().any(|d| d.code == "BW0402"),
        "{:?}",
        p.diagnostics()
    );
    let (_, _, out) = apply_to(&p, "cc", "concat(p ^ q, r:3 ^ s:3)", 4);
    assert!(out.is_some());
}

#[test]
fn the_matcher_is_bounded() {
    // `a0 & (a1 & ... (a59 & c))` against an And DAG with two viable operand orders per level
    // and no constant at the bottom: exponential without the step budget.
    let d = 60;
    let params: Vec<String> = (0..d).map(|i| format!("a{i}: W")).collect();
    let mut pat = String::from("c");
    for i in (0..d).rev() {
        pat = format!("a{i} & ({pat})");
    }
    let body = format!(
        "rule deep<W>({}, c: const W) {{ {pat} => 0 if zero_bits(a0, ones) }}",
        params.join(", ")
    );
    let p = RuleProgram::compile(&format!(
        "bitwright 1;\ngroup t {{\n#[allow(BW0402)]\n{body}\n}}\n"
    ))
    .unwrap();
    let rule = &p.rules()[0];
    let mut cx = crate::Context::new();
    let w = Width::new(8).unwrap();
    let mut level: Vec<u32> = (0..3)
        .map(|i| {
            let e = cx.symbol(format!("s{i}").as_str(), w).unwrap();
            cx.id(e).unwrap()
        })
        .collect();
    for _ in 0..d {
        let pairs = [(0, 1), (1, 2), (2, 0)];
        level = pairs
            .iter()
            .map(|&(i, j)| {
                let (a, b) = (cx.handle(level[i]), cx.handle(level[j]));
                let e = cx.bin(crate::BinOp::And, a, b).unwrap();
                cx.id(e).unwrap()
            })
            .collect();
    }
    let start = std::time::Instant::now();
    assert!(crate::rules::matcher::match_rule(&cx, rule, level[0]).is_none());
    assert!(start.elapsed() < std::time::Duration::from_secs(5));
}

#[test]
fn wide_exhaustive_configs_do_not_panic() {
    let p = program("rule r<W>(x: W, y: W) { x & (x | y) => x }");
    let cfg = CheckConfig {
        max_exhaustive_bits: 64,
        max_exhaustive_width: 3,
        ..CheckConfig::default()
    };
    assert!(check_rule(&p.rules()[0], &cfg).is_sound());
}

// ----- the equality-saturation identities -------------------------------------------------------

fn eqsat_corpus() -> RuleProgram {
    let src = crate::rules::corpus::EQSAT;
    RuleProgram::compile(src).unwrap_or_else(|e| panic!("{}", e.render("eqsat.bwr", src)))
}

#[test]
fn eqsat_corpus_is_sound_clean_and_recorded() {
    let p = eqsat_corpus();
    let loud: Vec<_> = p
        .diagnostics()
        .iter()
        .filter(|d| d.level >= crate::rules::Level::Warning || d.code == "BW0407")
        .map(|d| d.render("eqsat.bwr", crate::rules::corpus::EQSAT))
        .collect();
    assert!(loud.is_empty(), "{}", loud.join("\n"));
    let checks = check_program(&p, &CheckConfig::default());
    for c in &checks {
        assert!(c.is_sound(), "{}: {:?} ({})", c.name, c.verdict, c.evidence);
    }
    let ledger = Ledger::from_checks(&checks);
    let checked_in = Ledger::parse(crate::rules::corpus::EQSAT_LEDGER).unwrap();
    let diff = ledger.diff(&checked_in);
    assert!(
        diff.is_empty(),
        "stale; run `cargo test -p bitwright -- --ignored write_corpus_ledger`:\n{}",
        diff.join("\n")
    );
    // The examples hold (the authored direction, through rule application).
    for rule in p.rules() {
        for (input, output) in &rule.examples {
            let mut cx = crate::Context::new();
            let o = crate::ParseOptions::width(crate::Width::W8);
            let e = cx.parse(input, &o).unwrap();
            let want = cx.parse(output, &o).unwrap();
            let root = cx.id(e).unwrap();
            let got = crate::rules::apply::try_apply(&mut cx, rule, root)
                .unwrap_or_else(|| panic!("{}: does not fire on `{input}`", rule.name));
            assert_eq!(cx.handle(got), want, "{}: `{input}`", rule.name);
        }
    }
}

#[test]
fn examples_are_checked() {
    let src = "bitwright 1;
group g {
    #[example(\"p & (p | q)\" => \"p\")]
    rule absorb<W>(x: W, y: W) { x & (x | y) => x }

    #[example(\"p & (q | r)\" => \"p\")]
    #[example(\"p & (p | q)\" => \"q\")]
    #[example(\"p &\" => \"p\")]
    #[example(\"p:16 & (p | q)\" => \"p:16\")]
    rule absorb2<W>(x: W, y: W) { x & (x | y) => x }

    #[example(\"q & 0xf0\" => \"q\")]
    rule mask<W>(x: W, c: const W) { x & c => x if zero_bits(x, ~c) }
}";
    let p = RuleProgram::compile(src).unwrap();
    let checks = check_program(&p, &CheckConfig::default());
    assert!(checks[0].examples.is_empty(), "{:?}", checks[0].examples);
    let f = &checks[1].examples;
    assert_eq!(f.len(), 3, "{f:?}");
    assert!(matches!(&f[0], ExampleFailure::DoesNotFire { input } if input == "p & (q | r)"));
    assert!(matches!(&f[1], ExampleFailure::Differs { got, .. } if got == "p"));
    assert!(matches!(&f[2], ExampleFailure::Parse { text, .. } if text == "p &"));
    // A guard the example's input cannot prove: the rule does not fire.
    assert!(matches!(
        &checks[2].examples[..],
        [ExampleFailure::DoesNotFire { .. }]
    ));
    // Every built-in example holds.
    for r in core().rules().iter().chain(eqsat_corpus().rules()) {
        assert!(
            check_examples(r).is_empty(),
            "{}: {:?}",
            r.name,
            check_examples(r)
        );
    }
}

// ----- floating point ---------------------------------------------------------------------------

/// A lighter check for floating-point rules, which sample formats up to 512 bits wide.
fn check_fp(body: &str) -> RuleCheck {
    let p = program(body);
    assert_eq!(p.rules().len(), 1);
    let cfg = CheckConfig::default()
        .with_samples(3)
        .with_sample_widths(vec![7, 8, 11, 16, 24, 32, 53]);
    check_rule(&p.rules()[0], &cfg)
}

#[test]
fn floating_point_rules_are_checked() {
    for body in [
        // Rounding to an integral value first changes nothing a conversion to an integer
        // does, whatever the two modes, where every value that large is an integer (S <= E
        // implies emax >= S - 1).
        "rule to_int_of_round<E, S, W>(x: E + S, r: rm, q: rm) where S <= E { \
            fp.to_sbv.q<E, S, W>(fp.round.r<E, S>(x)) => fp.to_sbv.r<E, S, W>(x) }",
        // A square is never negative, a NaN included (the canonical one has sign 0).
        "rule abs_square<E, S>(x: E + S, r: rm) { \
            fp.abs<E, S>(fp.mul.r<E, S>(x, x)) => fp.mul.r<E, S>(x, x) }",
        // Only the root of -0 is negative.
        "rule sqrt_neg<E, S>(x: E + S, r: rm) { \
            fp.isneg<E, S>(fp.sqrt.r<E, S>(x)) => x == smin_lit }",
        "rule iszero_eq(x: 16) { fp.iszero.f16(x) => fp.eq.f16(x, fp.zero.f16) }",
        "identity isnan_ne(x: 16) { fp.isnan.f16(x) <=> ~fp.eq.f16(x, x) }",
        "identity double(x: 16) { fp.mul.rne.f16(x, fp.two.f16) <=> fp.add.rne.f16(x, x) }",
    ] {
        let c = check_fp(body);
        assert!(c.is_sound(), "{body}\n{:?}\n{}", c.verdict, c.evidence);
        assert!(c.evidence.exhaustive_cases > 0, "{body}");
    }
    // Identities on values only: a NaN operand's payload, or -0 toward -inf, breaks them;
    // and without its constraint the first rule above fails where rounding to an integral
    // value overflows (in (2, 3), 3.5 rounds to 4, which is past the largest value).
    for (body, why) in [
        (
            "rule to_int_of_round<E, S, W>(x: E + S, r: rm, q: rm) { \
                fp.to_sbv.q<E, S, W>(fp.round.r<E, S>(x)) => fp.to_sbv.r<E, S, W>(x) }",
            "rounding to an integral value can overflow",
        ),
        (
            "rule mul_one<E, S>(x: E + S, r: rm) { fp.mul.r<E, S>(x, fp.one<E, S>) => x }",
            "a NaN with a payload",
        ),
        (
            "rule add_nzero<E, S>(x: E + S) { fp.add.rtn<E, S>(x, fp.nzero<E, S>) => x }",
            "+0 + -0 is -0 toward -inf",
        ),
        (
            "rule neg_sub<E, S>(x: E + S, y: E + S, r: rm) { \
                fp.neg<E, S>(fp.sub.r<E, S>(x, y)) => fp.sub.r<E, S>(y, x) }",
            "the sign of a zero difference, and the direction of rounding",
        ),
    ] {
        let c = check_fp(body);
        match &c.verdict {
            Verdict::Unsound(cex) => assert_ne!(cex.lhs, cex.rhs, "{body}"),
            v => panic!("{why}: expected a counterexample for\n{body}\ngot {v:?}"),
        }
    }
    // The counterexample names the rounding mode.
    let c = check_fp(
        "rule add_nzero<E, S>(x: E + S, r: rm) { fp.add.r<E, S>(x, fp.nzero<E, S>) => x }",
    );
    let Verdict::Unsound(cex) = c.verdict else {
        panic!()
    };
    assert_eq!(cex.modes.len(), 1);
    assert!(cex.to_string().contains("r = "), "{cex}");
}

#[test]
fn floating_point_patterns_match_the_builder() {
    use crate::fp::{FpCmpOp, FpFormat, FpTest, RoundingMode};
    // Each operation the builder makes from other operators, written in a rule, matches the
    // builder's own nodes in every format.
    type Build = fn(&mut crate::Context, FpFormat, Expr, Expr) -> Expr;
    let cases: [(&str, Build); 15] = [
        ("fp.neg<E, S>(x)", |cx, f, x, _| cx.fp_neg(f, x).unwrap()),
        ("fp.abs<E, S>(x)", |cx, f, x, _| cx.fp_abs(f, x).unwrap()),
        ("fp.copysign<E, S>(x, y)", |cx, f, x, y| {
            cx.fp_copysign(f, x, y).unwrap()
        }),
        ("fp.sub.rtz<E, S>(x, y)", |cx, f, x, y| {
            cx.fp_sub(f, RoundingMode::Rtz, x, y).unwrap()
        }),
        ("fp.gt<E, S>(x, y)", |cx, f, x, y| {
            cx.fp_cmp(f, FpCmpOp::Gt, x, y).unwrap()
        }),
        ("fp.ge<E, S>(x, y)", |cx, f, x, y| {
            cx.fp_cmp(f, FpCmpOp::Ge, x, y).unwrap()
        }),
        ("fp.lt<E, S>(x, y)", |cx, f, x, y| {
            cx.fp_cmp(f, FpCmpOp::Lt, x, y).unwrap()
        }),
        ("fp.isnan<E, S>(x)", |cx, f, x, _| {
            cx.fp_test(f, FpTest::Nan, x).unwrap()
        }),
        ("fp.isinf<E, S>(x)", |cx, f, x, _| {
            cx.fp_test(f, FpTest::Infinite, x).unwrap()
        }),
        ("fp.iszero<E, S>(x)", |cx, f, x, _| {
            cx.fp_test(f, FpTest::Zero, x).unwrap()
        }),
        ("fp.isnormal<E, S>(x)", |cx, f, x, _| {
            cx.fp_test(f, FpTest::Normal, x).unwrap()
        }),
        ("fp.issubnormal<E, S>(x)", |cx, f, x, _| {
            cx.fp_test(f, FpTest::Subnormal, x).unwrap()
        }),
        ("fp.isneg<E, S>(x)", |cx, f, x, _| {
            cx.fp_test(f, FpTest::Negative, x).unwrap()
        }),
        ("fp.ispos<E, S>(x)", |cx, f, x, _| {
            cx.fp_test(f, FpTest::Positive, x).unwrap()
        }),
        ("fp.fma.rtp<E, S>(x, y, x)", |cx, f, x, y| {
            cx.fp(crate::fp::FpOp::Fma(RoundingMode::Rtp), f, &[x, y, x])
                .unwrap()
        }),
    ];
    for (text, build) in cases {
        let binary = text.contains('y');
        // At concrete formats: an operation built from other operators binds no exponent
        // width of its own.
        for (eb, sb) in [(2u32, 3u32), (3, 4), (5, 11), (8, 24), (11, 53)] {
            let w = eb + sb;
            let params = if binary {
                format!("x: {w}, y: {w}")
            } else {
                format!("x: {w}")
            };
            let text = text.replace("<E, S>", &format!("<{eb}, {sb}>"));
            let p = program(&format!("identity t({params}) {{ {text} <=> {text} }}"));
            let rule = &p.rules()[0];
            let f = FpFormat::new(eb, sb).unwrap();
            let mut cx = crate::Context::new();
            let x = cx.symbol("x", f.width()).unwrap();
            let y = cx.symbol("y", f.width()).unwrap();
            let e = build(&mut cx, f, x, y);
            let id = cx.id(e).unwrap();
            assert!(
                crate::rules::matcher::match_rule(&cx, rule, id).is_some(),
                "{text} does not match {}",
                cx.display(e)
            );
        }
    }
}

#[test]
fn floating_point_rules_apply() {
    let p = program(
        "/// A square is never negative.
        #[example(\"fp.abs.f64(fp.mul.rtz.f64(x:64, x:64))\" => \"fp.mul.rtz.f64(x:64, x:64)\")]
        rule abs_square<E, S>(x: E + S, r: rm) {
            fp.abs<E, S>(fp.mul.r<E, S>(x, x)) => fp.mul.r<E, S>(x, x)
        }
        rule to_int_of_round<E, S, W>(x: E + S, r: rm, q: rm) where S <= E {
            fp.to_sbv.q<E, S, W>(fp.round.r<E, S>(x)) => fp.to_sbv.r<E, S, W>(x)
        }",
    );
    let rule = &p.rules()[0];
    assert!(rule.is_directed());
    assert_eq!(rule.modes, vec!["r".to_string()]);
    assert!(
        check_examples(rule).is_empty(),
        "{:?}",
        check_examples(rule)
    );
    // The pattern binds the format and the rounding mode from the node.
    let (cx, _, out) = apply_to(&p, "abs_square", "fp.abs<3, 4>(fp.mul.rna<3, 4>(x, x))", 7);
    assert_eq!(
        cx.display(out.unwrap()).to_string(),
        "fp.mul.rna<3, 4>(x, x)"
    );
    let (_, _, out) = apply_to(&p, "abs_square", "fp.abs.f32(fp.mul.rne.f32(x, y))", 32);
    assert!(out.is_none());
    let (cx, _, out) = apply_to(
        &p,
        "to_int_of_round",
        "fp.to_sbv.rtz<4, 4, 5>(fp.round.rna<4, 4>(x))",
        8,
    );
    assert_eq!(
        cx.display(out.unwrap()).to_string(),
        "fp.to_sbv.rna<4, 4, 5>(x)"
    );
    // Not where the constraint fails (binary64: S > E), nor on another operation.
    let (_, _, out) = apply_to(
        &p,
        "to_int_of_round",
        "fp.to_sbv.rtz.f64<32>(fp.round.rne.f64(x))",
        64,
    );
    assert!(out.is_none());
    let (_, _, out) = apply_to(
        &p,
        "to_int_of_round",
        "fp.to_sbv.rtz<4, 4, 5>(fp.sqrt.rna<4, 4>(x))",
        8,
    );
    assert!(out.is_none());
}

#[test]
fn floating_point_rules_are_validated() {
    for (body, code) in [
        (
            "rule t<E, S>(x: E + S) { fp.add.r<E, S>(x, x) => x }",
            "BW0001",
        ),
        (
            "rule t<E, S>(x: E + S, r: rm) { fp.add.rne<E, S>(x, x) => fp.add.r<E, S>(x, x) }",
            "BW0102",
        ),
        ("rule t(x: 80) { fp.x87_load(x) => x }", "BW0001"),
        (
            "rule t<E, S>(x: E + S, r: rm) { fp.add.r<E, S>(x, r) => x }",
            "BW0101",
        ),
        ("rule t<E, S>(x: E + S) { fp.frob<E, S>(x) => x }", "BW0001"),
    ] {
        let e = compile_err(body);
        assert!(codes(&e).contains(&code), "{body}: {:?}", codes(&e));
    }
}

#[test]
fn floating_point_guards_are_checked_and_answered_by_facts() {
    // The value identities hold where the guard says the operand is an ordinary number.
    for body in [
        "rule mul_one<E, S>(x: E + S, r: rm) { \
            fp.mul.r<E, S>(x, fp.one<E, S>) => x if fp.not_nan<E, S>(x) }",
        "rule add_nzero<E, S>(x: E + S) { \
            fp.add.rne<E, S>(x, fp.nzero<E, S>) => x if fp.not_nan<E, S>(x) }",
        "rule add_nzero_any<E, S>(x: E + S, r: rm) { \
            fp.add.r<E, S>(x, fp.nzero<E, S>) => x if fp.not_nan<E, S>(x) && fp.nonzero<E, S>(x) }",
        "rule div_self<E, S>(x: E + S, r: rm) { \
            fp.div.r<E, S>(x, x) => fp.one<E, S> if fp.finite<E, S>(x) && fp.nonzero<E, S>(x) }",
        "rule eq_self<E, S>(x: E + S) { fp.eq<E, S>(x, x) => true if fp.not_nan<E, S>(x) }",
    ] {
        let c = check_fp(body);
        assert!(c.is_sound(), "{body}\n{:?}\n{}", c.verdict, c.evidence);
    }
    for (body, why) in [
        (
            "rule mul_one<E, S>(x: E + S, r: rm) { \
                fp.mul.r<E, S>(x, fp.one<E, S>) => x if fp.nonzero<E, S>(x) }",
            "a NaN is not a zero",
        ),
        (
            "rule add_nzero<E, S>(x: E + S, r: rm) { \
                fp.add.r<E, S>(x, fp.nzero<E, S>) => x if fp.not_nan<E, S>(x) }",
            "+0 + -0 is -0 toward -inf",
        ),
        (
            "rule div_self<E, S>(x: E + S, r: rm) { \
                fp.div.r<E, S>(x, x) => fp.one<E, S> if fp.finite<E, S>(x) }",
            "0 / 0 is a NaN",
        ),
    ] {
        match check_fp(body).verdict {
            Verdict::Unsound(_) => {}
            v => panic!("{why}: expected a counterexample for\n{body}\ngot {v:?}"),
        }
    }
    // A fact predicate cannot be negated.
    let e = compile_err(
        "rule t<E, S>(x: E + S, r: rm) { \
            fp.mul.r<E, S>(x, fp.one<E, S>) => x if !fp.not_nan<E, S>(x) }",
    );
    assert!(codes(&e).contains(&"BW0106"), "{:?}", codes(&e));
    // Applied only where the facts prove the guard: an integer converted to a float is never
    // a NaN, a free float may be one.
    let p = program(
        "#[allow(BW0407)]
        rule mul_one<E, S>(x: E + S, r: rm) {
            fp.mul.r<E, S>(x, fp.one<E, S>) => x if fp.not_nan<E, S>(x)
        }",
    );
    let (cx, _, out) = apply_to(
        &p,
        "mul_one",
        "fp.mul.rtz.f64(fp.from_sbv.rne.f64(i:32), 0x3ff0000000000000)",
        64,
    );
    assert_eq!(
        cx.display(out.unwrap()).to_string(),
        "fp.from_sbv.rne.f64(i)"
    );
    let (_, _, out) = apply_to(&p, "mul_one", "fp.mul.rne.f64(x, 0x3ff0000000000000)", 64);
    assert!(out.is_none());
}

/// `#[float_values]`: sound when the sides are equal as floats (every NaN one value), the
/// same rule without it unsound, and only on a pattern with a float result.
#[test]
fn float_values_rules_are_checked_as_floats() {
    use crate::rules::RuleProgram;
    let src = "bitwright 1;
group g {
    #[float_values]
    #[allow(BW0407)]
    rule values<E, S>(x: E + S, r: rm) { fp.mul.r<E, S>(x, fp.one<E, S>) => x }
    #[allow(BW0407)]
    rule bits<E, S>(x: E + S, r: rm) { fp.mul.r<E, S>(x, fp.one<E, S>) => x }
}";
    let p = RuleProgram::compile(src).unwrap();
    let checks = check_program(&p, &CheckConfig::default());
    assert!(checks[0].is_sound(), "{:?}", checks[0].verdict);
    assert!(matches!(checks[1].verdict, Verdict::Unsound(_)));
    // Different ids: a ledger for one does not vouch for the other.
    assert_ne!(p.rules()[0].id, p.rules()[1].id);
    let bad = "bitwright 1;
group g {
    #[float_values]
    #[allow(BW0407)]
    rule r<E, S>(x: E + S) { fp.lt<E, S>(x, x) => false }
}";
    let err = RuleProgram::compile(bad).unwrap_err();
    assert!(err.render("g.bwr", bad).contains("BW0310"));
}

#[test]
fn native_proofs_settle_rules_too_wide_to_enumerate() {
    // At a fixed 64 bits there is nothing to enumerate: sampling alone is inconclusive, and a
    // proof makes the rule sound.
    let p = program("rule mba(x: 64, y: 64) { (x ^ y) + 2 * (x & y) => x + y }");
    let r = &p.rules()[0];
    let plain = check_rule(r, &CheckConfig::default());
    assert!(
        matches!(plain.verdict, Verdict::Inconclusive(_)),
        "{:?}",
        plain.verdict
    );
    let c = check_rule(r, &CheckConfig::default().with_proofs(3));
    assert!(c.is_sound(), "{:?} {}", c.verdict, c.evidence);
    assert_eq!(c.evidence.proved_instances, 1);
    assert!(c.evidence.to_string().contains("proved(inst=1,open=0)"));
    // A rule wrong at one value in 2^64, which sampling misses, is refuted.
    let p = program("rule rare(x: 64) { select(x == 0x123456789abcdef0, 1:64, 0:64) => 0 }");
    let r = &p.rules()[0];
    let c = check_rule(r, &CheckConfig::default().with_proofs(3));
    match &c.verdict {
        Verdict::Unsound(cx) => {
            assert_eq!(
                cx.params[0].1,
                BitVec::from_u64(Width::W64, 0x1234_5678_9abc_def0).unwrap()
            );
        }
        v => panic!("expected a counterexample, got {v:?}"),
    }
    // A width-generic rule is proved at 8, 32 and 64 bits besides its exhaustive tier.
    let p = program("rule mba<W>(x: W, y: W) { (x ^ y) + 2 * (x & y) => x + y }");
    let c = check_rule(&p.rules()[0], &CheckConfig::default().with_proofs(3));
    assert!(c.is_sound());
    assert_eq!(
        (c.evidence.proved_instances, c.evidence.unproved_instances),
        (3, 0)
    );
    // Proofs required: the same rule passes, and so does one its exhaustive tier covers whole.
    let strict = CheckConfig::default()
        .with_proofs(3)
        .with_require_proofs(true);
    assert!(check_rule(&p.rules()[0], &strict).is_sound());
    let fixed = program("rule tiny(x: 4) { x ^ x => 0 }");
    assert!(check_rule(&fixed.rules()[0], &strict).is_sound());
    // A rule the prover cannot decide within its budget is sound by sampling, as before, and
    // inconclusive when proofs are required; so is any rule when none was asked for.
    let p = program("rule hard<W>(x: W, y: W, z: W) { (x * y) + (x * z) => x * (y + z) }");
    let starved = CheckConfig::default()
        .with_proofs(3)
        .with_proof_conflicts(1);
    let c = check_rule(&p.rules()[0], &starved);
    assert!(c.is_sound(), "{:?}", c.verdict);
    assert!(c.evidence.unproved_instances > 0, "{}", c.evidence);
    let c = check_rule(&p.rules()[0], &starved.with_require_proofs(true));
    assert!(
        matches!(c.verdict, Verdict::Inconclusive(_)),
        "{:?}",
        c.verdict
    );
    let c = check_rule(
        &p.rules()[0],
        &CheckConfig::default().with_require_proofs(true),
    );
    assert!(
        matches!(c.verdict, Verdict::Inconclusive(_)),
        "{:?}",
        c.verdict
    );
}

/// A ledger vouches for a rule by what the rule is: checked under one name, it is vouched
/// for under any, and a rule that differs is not.
#[test]
fn a_ledger_vouches_by_content() {
    let checked = RuleProgram::compile(
        "bitwright 1;\n\ngroup a {\n    rule absorb<W>(x: W, y: W) { x & (x | y) => x }\n}\n",
    )
    .unwrap();
    let checks = check_program(&checked, &CheckConfig::default());
    let ledger = Ledger::from_checks(&checks);
    // The same rule in another group, under another name and other parameter names.
    let renamed = RuleProgram::compile(
        "bitwright 1;\n\ngroup b {\n    /// Elsewhere.\n    rule other<W>(p: W, q: W) { p & (p | q) => p }\n}\n",
    )
    .unwrap();
    let rule = &renamed.rules()[0];
    assert_ne!(rule.name, checked.rules()[0].name);
    assert!(ledger.vouches_for(&rule.name, rule.id) && ledger.vouches_for_content(rule.id));
    // So an engine takes it on that ledger.
    crate::engine::Engine::builder()
        .program(renamed, &ledger)
        .build()
        .unwrap();
    // A different rule under the checked rule's name is not vouched for.
    let different = RuleProgram::compile(
        "bitwright 1;\n\ngroup a {\n    rule absorb<W>(x: W, y: W) { x & (x | y) => y }\n}\n",
    )
    .unwrap();
    let rule = &different.rules()[0];
    assert!(!ledger.vouches_for(&rule.name, rule.id));
    assert!(
        crate::engine::Engine::builder()
            .program(different, &ledger)
            .build()
            .is_err()
    );
    // Two ledgers as one.
    let mut both = Ledger::default();
    both.merge(&ledger);
    assert!(both.vouches_for_content(checked.rules()[0].id));
}

// Width coverage controls.

#[test]
fn sparse_widths_cannot_masquerade_as_exhaustive() {
    // At U=2 the low bit of x+2 is x. At U=66 the high bit is zero.
    let body = "rule hidden<W,U>(x: W) where W == 1, U % 64 == 2, U <= 66 {
        extract<U - 2, W>(zext<U>(x) + 2:U) => x
    }";
    let p = program(body);
    let r = &p.rules()[0];
    assert!(r.admits(&[1, 2]) && r.admits(&[1, 66]));
    let quiet = CheckConfig::default()
        .with_sample_widths(vec![])
        .with_samples(0);
    for cfg in [
        CheckConfig::default(),
        quiet.clone().with_proofs(1).with_require_proofs(true),
        quiet.clone().with_max_exhaustive_width(66),
    ] {
        let c = check_rule(r, &cfg);
        let Verdict::Unsound(ref cx) = c.verdict else {
            panic!("expected a counterexample, got {c:?}");
        };
        assert_eq!(cx.widths[1].1, 66);
        assert_eq!(cx.params[0].1.to_u64(), Some(1));
        assert!(!c.evidence.complete);
        assert!(!Ledger::from_checks(&[c]).vouches_for(&r.name, r.id));
    }
    let c = check_rule(r, &quiet);
    assert!(matches!(c.verdict, Verdict::Inconclusive(_)));
    assert!(!c.evidence.complete);

    let good = program(&body.replace("U - 2, W", "0, W"));
    let c = check_rule(&good.rules()[0], &CheckConfig::default());
    assert!(c.is_sound() && !c.evidence.complete);
    assert_eq!(c.evidence.sampled_instances, 1);
    let c = check_rule(&good.rules()[0], &quiet.with_max_exhaustive_width(66));
    assert!(c.is_sound() && c.evidence.complete);
    assert_eq!(c.evidence.exhaustive_cases, 4);
}

#[test]
fn omitted_widths_get_every_mode() {
    let p = program(
        "rule widen<E,S,F,T>(x: E + S, r: rm, q: rm)
        where E == 2, S == 3, F == 3, T % 5 == 4, T <= 9 {
            fp.convert.r<F,T,E,S>(fp.convert.q<E,S,F,T>(x)) => x if fp.not_nan<E,S>(x)
        }",
    );
    let r = &p.rules()[0];
    let cfg = CheckConfig::default().with_samples(1);
    let c = check_rule(r, &cfg);
    assert!(!c.evidence.complete);
    assert_eq!(c.evidence.exhaustive_instances, 25);
    assert_eq!(c.evidence.sampled_instances, 25);
    let c = check_rule(r, &cfg.with_max_exhaustive_width(9).with_samples(0));
    assert!(c.is_sound() && c.evidence.complete);
    assert_eq!(c.evidence.exhaustive_instances, 50);
    assert_eq!(c.evidence.exhaustive_cases, 50 * 32);
}

#[test]
fn supplemental_case_limit_is_inconclusive() {
    // U=46 needs two cases. U=66 needs more than the supplementary allowance.
    let p = program(
        "rule limited<W,U>(x: U - 45)
        where W == 64, U >= 46, U <= 66, U % 20 == 6 {
            extract<0,U - 45>(zext<W>(x)) => x
        }",
    );
    let cfg = CheckConfig::default()
        .with_max_exhaustive_width(66)
        .with_max_exhaustive_bits(21);
    let c = check_rule(&p.rules()[0], &cfg);
    assert_eq!(
        c.verdict,
        Verdict::Inconclusive("width coverage search limit")
    );
    assert!(!c.evidence.complete);
    assert_eq!(c.evidence.exhaustive_cases, 2);
}

#[test]
fn interrupted_enumeration_is_incomplete() {
    let bad = program("rule bad(x: 2) { x + 1 => x }");
    let c = check_rule(&bad.rules()[0], &CheckConfig::default());
    assert!(matches!(c.verdict, Verdict::Unsound(_)));
    assert_eq!(c.evidence.exhaustive_cases, 1);
    assert!(!c.evidence.complete);

    // Simulate an unavailable evaluation after the first guard arm has succeeded.
    let p = program("rule guarded(x: 2) { x & x => x if proves(x == 0) || proves(x == 1) }");
    let mut r = p.rules()[0].clone();
    let RNode::Or(_, b) = r.nodes[r.guard.unwrap() as usize] else {
        panic!()
    };
    r.nodes[b as usize] = RNode::Let(u16::MAX);
    let c = check_rule(&r, &CheckConfig::default());
    assert!(matches!(c.verdict, Verdict::Inconclusive(_)));
    assert_eq!(c.evidence.exhaustive_cases, 1);
    assert_eq!(c.evidence.exhaustive_fired, 1);
    assert!(!c.evidence.complete);
    r.nodes[r.rhs as usize] = RNode::Let(u16::MAX);
    let c = check_rule(&r, &CheckConfig::default().with_max_exhaustive_bits(0));
    assert!(matches!(c.verdict, Verdict::Inconclusive(_)));
    assert_eq!(c.evidence.sampled_cases, 0);
    assert!(!c.evidence.complete);
}

#[test]
fn proof_limits_count_widths_and_keep_mode_order() {
    let source = "bitwright 1;
        group choose {
            rule pair<E,S>(x: E + S, r: rm, q: rm) where E <= 11, S <= 53 {
                fp.mul.r<E,S>(fp.mul.q<E,S>(x,fp.one<E,S>),fp.one<E,S>) => x if fp.not_nan<E,S>(x)
            }
            rule back<E,S,F,T>(x: E + S, r: rm, q: rm)
                where E == 2, F == 3, S >= 11, T >= 11, S <= T {
                fp.convert.r<F,T,E,S>(fp.convert.q<E,S,F,T>(x)) => x if fp.not_nan<E,S>(x)
            }
        }";
    let p = RuleProgram::compile(source).unwrap();
    let cfg = CheckConfig::default().with_proofs(2);
    for (r, wanted) in p.rules().iter().zip([
        vec![vec![5, 11], vec![8, 24]],
        vec![vec![2, 11, 3, 11], vec![2, 11, 3, 15]],
    ]) {
        let modes = mode_suffixes(r);
        let rows = admitted_groups(r, modes.len());
        let select =
            |cfg: &CheckConfig| proof_assignments(r, &rows, &modes, cfg).collect::<Vec<_>>();
        let mut expected = Vec::new();
        for prefix in wanted {
            for q in 0..5 {
                for rm in 0..5 {
                    let mut row = prefix.clone();
                    row.extend([rm, q]);
                    expected.push(row);
                }
            }
        }
        assert_eq!(select(&cfg), expected);
        let all_narrow = cfg.clone().with_max_exhaustive_width(512);
        assert!(select(&all_narrow).is_empty());
    }
}

#[test]
fn supplemental_budgets_retain_partial_mode_groups() {
    let source = "bitwright 1;
        group choose {
            rule cases<E,S,F,T>(x: E + S, r: rm, q: rm)
                where E == 8, S == 9, F == 11, T % 13 == 11, T >= 24, T <= 37 {
                fp.convert.r<F,T,E,S>(fp.convert.q<E,S,F,T>(x)) => x if fp.not_nan<E,S>(x)
            }
            rule rows<E,S,F,T>(x: E + S, r: rm, q: rm) {
                fp.convert.r<F,T,E,S>(fp.convert.q<E,S,F,T>(x)) => x if fp.not_nan<E,S>(x)
            }
        }";
    let p = RuleProgram::compile(source).unwrap();
    // Seventeen input bits leave space for eight of the 25 rounding pairs.
    // With no exhaustive budget the independent row limit leaves eleven.
    for (r, (bits, limit, count)) in p.rules().iter().zip([(17, 37, 8), (0, 13, 11)]) {
        let cfg = CheckConfig::default()
            .with_max_exhaustive_bits(bits)
            .with_max_exhaustive_width(limit);
        let modes = mode_suffixes(r);
        assert_eq!(modes.len(), 25);
        let mut rows = admitted_groups(r, modes.len());
        let before = rows.len();
        assert!(!supplement_widths(r, &cfg, modes.len(), &mut rows));
        assert_eq!(rows.last().unwrap().count, count);
        let added: usize = rows[before..].iter().map(|g| g.count).sum();
        assert_eq!(added, if bits == 0 { 1 << 16 } else { 8 });
    }
}
