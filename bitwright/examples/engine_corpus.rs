//! Runs a directory of simplifier inputs through an engine and prints, for each, its time in
//! milliseconds, the result's reachable DAG nodes and its constant value, if any.
//!
//! `cargo run --release --example engine_corpus --no-default-features --features mba,prove -- DIR`
//!
//! Each file holds `# engine: deep|forms|...` and `# fuel: N` lines and, after `## root 0`, the
//! expression in Bitwright's text form (as a devirtualizer's `--export-questions` writes them
//! under `engine/`). Supply width-annotated symbols for mixed-width inputs. The default
//! is the host's inline profile (no basis sums, kept steps 2^12); `DIR --default-strategy`
//! uses the ordinary deobfuscation profile. Neither reconstructs omitted assumptions.
//! Add `--fixpoint` to run bounded fresh attempts, report idempotence and time
//! a separate verification call. The verification checks every positive flag.
use std::sync::Arc;

use bitwright::engine::{Budget, Engine, Run, Strategy};
use bitwright::mba::{MbaConfig, MbaSolver, NfOptions, NormalFormSolver};
use bitwright::{Bounded, Context, ParseOptions, View, Width};

fn stock() -> MbaConfig {
    MbaConfig::default().with_opaque_sweep(true)
}

fn forms() -> MbaConfig {
    stock().with_noise_forms(true).with_known_atoms(true)
}

fn main() {
    let mut args = std::env::args_os().skip(1);
    let dir = args
        .next()
        .expect("directory [--default-strategy] [--fixpoint]");
    let (mut default_strategy, mut fixpoint) = (false, false);
    for arg in args {
        if arg == "--default-strategy" {
            default_strategy = true;
        } else if arg == "--fixpoint" {
            fixpoint = true;
        } else {
            panic!("usage: engine_corpus DIR [--default-strategy] [--fixpoint]");
        }
    }
    let mut files: Vec<_> = std::fs::read_dir(&dir)
        .expect("read dir")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .collect();
    files.sort();
    let solver: Arc<dyn MbaSolver> = Arc::new(NormalFormSolver::new(
        NfOptions::default()
            .with_memo(1 << 14)
            .with_basis_sums(default_strategy),
    ));
    let build = |m| {
        let strategy = Strategy::deobfuscate().with_mba(m);
        let strategy = if default_strategy {
            strategy
        } else {
            strategy.with_basis_sums(false).with_kept_steps(1 << 12)
        };
        Engine::builder()
            .builtin()
            .strategy(strategy)
            .mba_solver(Arc::clone(&solver))
            .build()
            .unwrap()
    };
    let (stock_engine, forms_engine) = (build(stock()), build(forms()));
    let mut missing_assumptions = 0usize;
    for f in files {
        let mut cx = Context::new();
        let text = std::fs::read_to_string(&f).unwrap();
        if text.lines().any(|line| line == "# assumptions: true") {
            missing_assumptions += 1;
        }
        let what = text
            .lines()
            .find_map(|l| l.strip_prefix("# engine: "))
            .unwrap_or("deep")
            .to_owned();
        let fuel: u64 = text
            .lines()
            .find_map(|l| l.strip_prefix("# fuel: "))
            .and_then(|v| v.parse().ok())
            .unwrap_or(1 << 19);
        let Some(root) = text.split("## root 0\n").nth(1) else {
            continue;
        };
        let e = match cx.parse(root.trim(), &ParseOptions::width(Width::W64)) {
            Ok(e) => e,
            Err(err) => {
                println!("{} parse-error {err}", f.display());
                continue;
            }
        };
        let engine = if what == "forms" {
            &forms_engine
        } else {
            &stock_engine
        };
        let step = Budget::fuel(fuel);
        let run = if fixpoint {
            Run::default()
                .with_per_call(Budget::fuel(fuel.saturating_mul(4)))
                .with_fixpoint_budget(step)
        } else {
            Run::default().with_per_call(step)
        };
        let t = std::time::Instant::now();
        let out = engine.run(&mut cx, &[e], run);
        let ms = t.elapsed().as_secs_f64() * 1e3;
        let name = f.file_name().unwrap().to_string_lossy();
        let o = match out {
            Ok(o) => o,
            Err(err) => {
                println!("{name} {what} {ms:.2} error={err}");
                continue;
            }
        };
        let r = o.roots[0].expr;
        let Bounded::Exact(nodes) = cx.dag_size(&[r], u32::MAX).expect("a result") else {
            unreachable!("the arena's node indices fit in u32")
        };
        let constant = match cx.view(r).expect("a result") {
            View::Const(v) => v.to_string(),
            _ => "-".into(),
        };
        print!("{name} {what} {ms:.2} nodes={nodes} constant={constant}");
        if fixpoint {
            let idempotent = o.roots[0].idempotent;
            let t = std::time::Instant::now();
            let check = engine
                .run(&mut cx, &[r], Run::default().with_per_call(step))
                .unwrap();
            let retry_ms = t.elapsed().as_secs_f64() * 1e3;
            let changed = check.roots[0].changed;
            assert!(!idempotent || !changed, "incorrect fixed point for {name}");
            print!(" idempotent={idempotent} retry_ms={retry_ms:.2} retry_changed={changed}");
        }
        println!();
    }
    if missing_assumptions > 0 {
        eprintln!("{missing_assumptions} inputs marked as assumed were replayed unconstrained");
    }
}
