//! Regression cases from anonymized mixed Boolean-arithmetic questions.
//! Historical answers and timeouts are not correctness oracles.
mod common;

use bitwright::engine::{Budget, Engine, Run};
use bitwright::{Assumptions, BitVec, ConstraintId, Context, Expr, ParseOptions, Width};
use common::{Canonical, Rng, from_ref};
use std::path::Path;

const FIXTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/questions/obfuscated");

const VALID: &[&str] = &[
    "predicate_composed_rotations",
    "predicate_extended_borrow",
    "predicate_guarded_carries",
    "predicate_guarded_popcount",
    "predicate_masked_sum",
    "predicate_masked_terms",
    "predicate_selected_bits",
    "predicate_selected_sum",
    "predicate_shifted_sum",
    "predicate_variable_rotation",
    "predicate_wide_quotient",
    "predicate_xor_products",
    "predicate_zero_product",
];

#[cfg(all(feature = "prove", feature = "mba"))]
const REFUTABLE: &[&str] = &[
    "predicate_high_product",
    "predicate_many_selects",
    "predicate_packed_shift",
    "predicate_rotated_flags",
    "predicate_rotated_product",
];

// The default test thread can run out of stack in recursive passes on
// deep imported expressions, especially in unoptimized builds.
fn on_corpus_stack(f: fn()) {
    let worker = std::thread::Builder::new()
        .stack_size(16 << 20)
        .spawn(f)
        .unwrap();
    if let Err(panic) = worker.join() {
        std::panic::resume_unwind(panic);
    }
}

fn parse(cx: &mut Context, text: &str, name: &str) -> (Expr, Vec<Expr>) {
    let opts = ParseOptions::width(Width::W64);
    let parse = |cx: &mut Context, src: &str| {
        cx.parse(src.trim(), &opts)
            .unwrap_or_else(|e| panic!("{name}: {e}"))
    };
    let mut parts = text.split("## assume == ");
    let body = parts
        .next()
        .unwrap()
        .strip_prefix("## root 0")
        .expect("root");
    let root = parse(cx, body);
    if name.starts_with("predicate_") {
        assert_eq!(cx.width(root).unwrap(), Width::W1, "{name}");
    }
    let mut guards = Vec::new();
    for block in parts {
        let (value, expr) = block.split_once('\n').expect("guard");
        let p = parse(cx, expr);
        assert_eq!(cx.width(p).unwrap(), Width::W1, "{name}");
        guards.push(match value.trim() {
            "0x0" => cx.not(p).unwrap(),
            "0x1" => p,
            _ => panic!("{name}: non-Boolean assumption"),
        });
    }
    (root, guards)
}

fn assume(cx: &mut Context, guards: &[Expr]) -> (Assumptions, Vec<ConstraintId>) {
    let mut facts = Assumptions::new();
    let ids = guards
        .iter()
        .map(|&p| facts.assume_true(cx, p).unwrap())
        .collect();
    (facts, ids)
}

fn check(engine: &Engine, name: &str, text: &str, samples: usize) -> (usize, usize) {
    let mut cx = Context::new();
    let (root, guards) = parse(&mut cx, text, name);
    let (facts, ids) = assume(&mut cx, &guards);
    let run = Run::default()
        .with_per_call(Budget::fuel(1 << 14))
        .with_assumptions(&facts);
    let result = engine.run(&mut cx, &[root], run).unwrap();
    let after = result.roots[0].expr;
    let active: Vec<_> = ids
        .iter()
        .map(|&id| result.roots[0].relies_on.may_use(id))
        .collect();
    verify(&mut cx, name, [root, after], &guards, &active, samples)
}

fn verify(
    cx: &mut Context,
    name: &str,
    [root, after]: [Expr; 2],
    guards: &[Expr],
    active: &[bool],
    samples: usize,
) -> (usize, usize) {
    let width = cx.width(root).unwrap();
    assert_eq!(width, cx.width(after).unwrap(), "{name}");

    let mut roots = vec![root];
    roots.extend_from_slice(guards);
    let symbols: Vec<_> = cx
        .symbols_in(&roots)
        .unwrap()
        .into_iter()
        .map(|s| {
            (
                cx.symbol_key(s).unwrap().clone(),
                cx.symbol_width(s).unwrap(),
            )
        })
        .collect();
    // Generate bindings from the question alone so a rewrite cannot introduce
    // an extra unconstrained input and have the test supply it silently.
    roots.insert(1, after);
    let reference = Canonical::new(cx, &roots);
    let mut rng = Rng(0xcd37_5451_d821_ee03);
    let mut checked = 0;
    for i in 0..samples * 16 {
        let env: Vec<_> = symbols
            .iter()
            .map(|(key, w)| {
                let value = match i {
                    0 => BitVec::zero(*w),
                    1 => BitVec::one(*w),
                    2 => BitVec::ones(*w),
                    3 => BitVec::smin(*w),
                    4 => BitVec::smax(*w),
                    _ => rng.biased(*w),
                };
                (key.clone(), value)
            })
            .collect();
        let values = reference.eval(&env, &[]);
        let native = cx.eval(&roots, &env[..]).unwrap();
        for (v, expected) in native.iter().zip(&values) {
            assert_eq!(v, &from_ref(expected), "{name}, input {i}");
        }
        // A rewrite that dropped a guard must also hold when that guard fails.
        if values[2..]
            .iter()
            .zip(active)
            .all(|(v, &used)| v.bit(0) || !used)
        {
            assert_eq!(values[0], values[1], "{name}, input {i}");
        }
        if values[2..].iter().all(|v| v.bit(0)) {
            if VALID.contains(&name) {
                assert!(values[0].bit(0), "{name}: false on input {i}");
            }
            checked += 1;
            if checked == samples {
                break;
            }
        }
    }
    assert_eq!(
        checked, samples,
        "{name}: too few inputs satisfied the guards"
    );
    if matches!(
        name,
        "predicate_zero_product" | "predicate_wide_quotient" | "predicate_shifted_sum"
    ) {
        assert_eq!(
            after,
            cx.one(Width::W1).unwrap(),
            "{name}: expected a complete fold"
        );
    }
    let old = cx.post_order(&[root]).unwrap().len();
    let new = cx.post_order(&[after]).unwrap().len();
    (old, new)
}

fn questions(dir: &Path) -> Vec<std::path::PathBuf> {
    let mut files: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|f| f.unwrap().path())
        .filter(|f| f.extension().is_some_and(|ext| ext == "txt"))
        .collect();
    files.sort();
    assert!(!files.is_empty(), "no questions in {}", dir.display());
    files
}

fn replay(dir: &Path, samples: usize) -> usize {
    let files = questions(dir);
    let engine = Engine::deobfuscate();
    let (mut smaller, mut larger, mut single) = (0, 0, 0);
    for path in &files {
        let name = path.file_stem().unwrap().to_str().unwrap();
        let text = std::fs::read_to_string(path).unwrap();
        let (before, after) = check(&engine, name, &text, samples);
        smaller += usize::from(after < before);
        larger += usize::from(after > before);
        single += usize::from(after == 1);
    }
    println!(
        "{} cases, {samples} inputs each, {smaller} smaller, {larger} larger, {single} single-node results",
        files.len()
    );
    files.len()
}

#[test]
fn a_false_assumption_negates_the_same_input_as_the_root() {
    let text = "## root 0\nx0:1\n## assume == 0x0\nx0:1\n";
    let mut cx = Context::new();
    let (root, guards) = parse(&mut cx, text, "predicate_false_guard");
    assert_eq!(guards, [cx.not(root).unwrap()]);
}

#[test]
fn simplification_preserves_obfuscated_expressions() {
    on_corpus_stack(|| {
        assert!(replay(Path::new(FIXTURES), 12) >= 23);
    });
}

#[test]
#[ignore = "extended replay of the bundled questions or BITWRIGHT_EXPRESSION_CORPUS"]
fn extended_corpus() {
    on_corpus_stack(|| {
        match std::env::var_os("BITWRIGHT_EXPRESSION_CORPUS") {
            Some(dir) => replay(Path::new(&dir), 12),
            None => replay(Path::new(FIXTURES), 128),
        };
    });
}

#[cfg(all(feature = "prove", feature = "mba"))]
fn corpus_files() -> Vec<std::path::PathBuf> {
    let dir = std::env::var_os("BITWRIGHT_EXPRESSION_CORPUS")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| FIXTURES.into());
    questions(&dir)
}

#[cfg(all(feature = "prove", feature = "mba"))]
fn batch_config() -> bitwright::batch::Config {
    let mut budget = Budget::fuel(1 << 14);
    budget.pass_work = 1 << 17;
    bitwright::batch::Config::default()
        .with_threads(6)
        .with_split(bitwright::batch::Split::none())
        .with_prove(
            corpus_limits(1 << 14)
                .with_simplify_budget(budget)
                .with_max_propagations(400_000),
        )
        .with_shared_normalization(true)
        .with_adaptive(true)
        .with_refinement(4)
        .with_proof_feedback(true)
}

#[cfg(all(feature = "prove", feature = "mba"))]
#[test]
#[ignore = "parallel cold and stored batches, with independent evaluation"]
fn batched_corpus() {
    on_corpus_stack(|| {
        use bitwright::batch::{Answer, Ask, Session, Source};
        let files = corpus_files();
        let session = Session::new(batch_config());
        let mut contexts = Vec::new();
        let mut inputs = Vec::new();
        for path in &files {
            let name = path.file_stem().unwrap().to_str().unwrap();
            let mut cx = Context::new();
            let (root, guards) = parse(&mut cx, &std::fs::read_to_string(path).unwrap(), name);
            let (facts, _) = assume(&mut cx, &guards);
            contexts.push(cx);
            inputs.push((root, guards, facts, name));
        }
        let asks: Vec<_> = inputs
            .iter()
            .map(|(root, _, facts, _)| [Ask::simplify(*root).under(facts)])
            .collect();
        let mut groups: Vec<_> = contexts
            .iter_mut()
            .zip(asks.iter().map(|a| a.as_slice()))
            .collect();
        let time = std::time::Instant::now();
        let first = session.run_contexts(&mut groups).unwrap();
        let cold = time.elapsed();
        groups.reverse();
        let time = std::time::Instant::now();
        let again = session.run_contexts(&mut groups).unwrap();
        let warm = time.elapsed();
        assert_eq!(first.len(), files.len());
        let stats = session.stats();
        assert_eq!(again.len(), files.len());
        let (mut single, mut smaller, mut larger, mut nodes) = (0, 0, 0, 0);
        for (i, (cx, (root, guards, _, name))) in contexts.iter_mut().zip(inputs).enumerate() {
            let repeated = &again[files.len() - 1 - i][0];
            assert_eq!(first[i][0].answer, repeated.answer, "{name}");
            assert_eq!(first[i][0].cost, repeated.cost, "{name}");
            if stats.flushes == 0 {
                assert_eq!(repeated.source, Source::Stored, "{name}");
            }
            let Answer::Simplified { expr, .. } = repeated.answer else {
                panic!("{name}")
            };
            let (old, new) = verify(
                cx,
                name,
                [root, expr],
                &guards,
                &vec![true; guards.len()],
                12,
            );
            single += usize::from(new == 1);
            smaller += usize::from(new < old);
            larger += usize::from(new > old);
            nodes += new;
        }
        assert_eq!(larger, 0);
        println!(
            "{} cases, {smaller} smaller, {larger} larger, {single} single-node results, {nodes} nodes, first {cold:?}, repeat {warm:?}, {:?}",
            files.len(),
            stats
        );
    });
}

#[cfg(all(feature = "prove", feature = "mba"))]
#[test]
#[ignore = "replay every counterexample and retry only undecided predicates"]
fn batched_predicates() {
    on_corpus_stack(|| {
        use bitwright::batch::{Answer, Ask, Config, Session, Split};
        let mut files = corpus_files();
        files.retain(|p| {
            p.file_stem()
                .unwrap()
                .to_str()
                .unwrap()
                .starts_with("predicate_")
        });
        for fuel in [1 << 14, 1 << 16] {
            if files.is_empty() {
                break;
            }
            let session = Session::new(if fuel == 1 << 14 {
                batch_config()
            } else {
                Config::default()
                    .with_threads(6)
                    .with_split(Split::none())
                    .with_prove(
                        corpus_limits(fuel)
                            .with_max_propagations(1_600_000)
                            .with_max_nodes(400_000)
                            .with_max_conflicts(8_000),
                    )
            });
            let mut contexts = Vec::new();
            let mut inputs = Vec::new();
            for path in &files {
                let name = path.file_stem().unwrap().to_str().unwrap();
                let mut cx = Context::new();
                let (root, guards) = parse(&mut cx, &std::fs::read_to_string(path).unwrap(), name);
                let (facts, _) = assume(&mut cx, &guards);
                contexts.push(cx);
                inputs.push((root, guards, facts));
            }
            let asks: Vec<_> = inputs
                .iter()
                .map(|(root, _, facts)| [Ask::valid(*root).under(facts)])
                .collect();
            let mut groups: Vec<_> = contexts
                .iter_mut()
                .zip(asks.iter().map(|a| a.as_slice()))
                .collect();
            let start = std::time::Instant::now();
            let replies = session.run_contexts(&mut groups).unwrap();
            let elapsed = start.elapsed();
            assert_eq!(files.len(), replies.len());
            let (mut proved, mut refuted) = (0, 0);
            let mut retry = Vec::new();
            for (i, path) in files.into_iter().enumerate() {
                let name = path.file_stem().unwrap().to_str().unwrap();
                let cx = &mut contexts[i];
                let (root, guards, _) = &inputs[i];
                match &replies[i][0].answer {
                    Answer::Proved => {
                        assert!(!REFUTABLE.contains(&name), "{name}");
                        let yes = cx.one(Width::W1).unwrap();
                        verify(
                            cx,
                            name,
                            [*root, yes],
                            guards,
                            &vec![true; guards.len()],
                            12,
                        );
                        proved += 1;
                    }
                    Answer::Refuted(model) => {
                        assert!(!VALID.contains(&name), "{name}");
                        let mut roots = vec![*root];
                        roots.extend(guards);
                        let vs = Canonical::new(cx, &roots).eval(model, &[]);
                        assert!(!vs[0].bit(0) && vs[1..].iter().all(|v| v.bit(0)), "{name}");
                        refuted += 1;
                    }
                    Answer::Unknown(_) => retry.push(path),
                    other => panic!("{name}: {other:?}"),
                }
            }
            println!(
                "{fuel} fuel in {elapsed:?}, {proved} proved, {refuted} refuted, {} unknown",
                retry.len()
            );
            files = retry;
        }
    });
}

// The two rotation formulas depend on the low six bits. Check all counts
// with two different upper words independently of the proof.
#[test]
fn variable_rotations_agree_at_every_count() {
    let mut cx = Context::new();
    let (root, guards) = parse(
        &mut cx,
        include_str!("questions/obfuscated/predicate_variable_rotation.txt"),
        "predicate_variable_rotation",
    );
    assert!(guards.is_empty());
    let after = Engine::deobfuscate().simplify(&mut cx, root).unwrap().expr;
    let reference = Canonical::new(&mut cx, &[root, after]);
    for high in [0, 0xa56c_730b_9fe1_5240u64] {
        for count in 0..64 {
            let input = BitVec::from_u64(Width::W64, high | count).unwrap();
            let values = reference.eval(&[("x0".into(), input)], &[]);
            assert_eq!(values[0], values[1], "input {input:?}");
            assert!(values[0].bit(0), "input {input:?}");
        }
    }
}

#[cfg(all(feature = "prove", feature = "mba"))]
fn corpus_limits(fuel: u64) -> bitwright::prove::Config {
    bitwright::prove::Config::default()
        .with_simplify_fuel(fuel)
        .with_max_nodes(200_000)
        .with_max_conflicts(2_000)
        .with_max_propagations(200_000)
        .with_escalation(false)
}

#[cfg(all(feature = "prove", feature = "mba"))]
#[test]
fn proofs_and_counterexamples_at_small_limits() {
    on_corpus_stack(|| {
        use bitwright::prove::{self, Outcome};
        let cfg = corpus_limits(1 << 14);
        for (cases, expected) in [(VALID, true), (REFUTABLE, false)] {
            for &name in cases {
                let text = std::fs::read_to_string(Path::new(FIXTURES).join(format!("{name}.txt")))
                    .unwrap();
                let mut cx = Context::new();
                let (root, guards) = parse(&mut cx, &text, name);
                let (facts, _) = assume(&mut cx, &guards);
                let answer = prove::valid_under(&mut cx, root, Some(&facts), &cfg).unwrap();
                match answer {
                    Outcome::Proved(_) if expected => {}
                    Outcome::Refuted(model) if !expected => {
                        let mut roots = vec![root];
                        roots.extend(guards);
                        let values = Canonical::new(&mut cx, &roots).eval(&model, &[]);
                        assert!(
                            !values[0].bit(0) && values[1..].iter().all(|v| v.bit(0)),
                            "{name}"
                        );
                    }
                    other => panic!("{name}: expected valid={expected}, got {other:?}"),
                }
            }
        }
    });
}

#[cfg(feature = "prove")]
#[test]
fn extended_borrow_has_a_checked_proof_without_simplification() {
    use bitwright::prove::{self, Config, Outcome};
    let mut cx = Context::new();
    let (root, guards) = parse(
        &mut cx,
        include_str!("questions/obfuscated/predicate_extended_borrow.txt"),
        "predicate_extended_borrow",
    );
    assert!(guards.is_empty());
    let cfg = Config::default()
        .with_simplify(false)
        .with_certificate(true)
        .with_max_conflicts(2_000)
        .with_max_propagations(200_000)
        .with_max_nodes(100_000);
    let Outcome::Proved(Some(proof)) = prove::valid(&mut cx, root, &cfg).unwrap() else {
        panic!("missing borrow certificate")
    };
    proof.check().unwrap();
}
