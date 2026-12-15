//! Replay the bundled questions through independent parse/simplify and
//! parse/prove paths. Run from the repository root. An optional output
//! directory receives the original guarded goals, bare terms and checks
//! of the actual simplifier outputs, including partial results.
#[allow(dead_code)]
#[path = "../src/counter.rs"]
mod counter;
use bitwright::engine::{Budget, Engine, Run, Sharing, Strategy};
use bitwright::mba::{MbaConfig, NfOptions, NoCache, NormalFormSolver};
use bitwright::prove::{self, Config, Outcome};
use bitwright::{Assumptions, Context, Expr, ParseOptions, Width, smtlib};
use std::fs;
use std::path::PathBuf;
use std::sync::Arc;

fn parse(cx: &mut Context, text: &str) -> (Expr, Vec<Expr>, Assumptions) {
    let opts = ParseOptions::width(Width::W64);
    let mut parts = text.split("## assume == ");
    let p = cx
        .parse(
            parts
                .next()
                .unwrap()
                .strip_prefix("## root 0")
                .unwrap()
                .trim(),
            &opts,
        )
        .unwrap();
    let mut gs = vec![];
    let mut path = Assumptions::new();
    for item in parts {
        let (kind, src) = item.split_once('\n').unwrap();
        let g = cx.parse(src.trim(), &opts).unwrap();
        let g = match kind.trim() {
            "0x0" => cx.not(g).unwrap(),
            "0x1" => g,
            _ => panic!(),
        };
        path.assume_true(cx, g).unwrap();
        gs.push(g);
    }
    (p, gs, path)
}

fn main() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap();
}

fn run() {
    let export = std::env::args_os().nth(1).map(PathBuf::from);
    if let Some(dir) = &export {
        fs::create_dir_all(dir.join("rewrites")).unwrap();
    }
    let mut files = fs::read_dir("bitwright/tests/questions/obfuscated")
        .unwrap()
        .map(|x| x.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "txt"))
        .collect::<Vec<_>>();
    files.sort();
    let labels = fs::read_to_string("bitwright/tests/obfuscated_corpus.rs").unwrap();
    let group = |name: &str| {
        labels
            .split_once(&format!("const {name}:"))
            .unwrap()
            .1
            .split_once("];")
            .unwrap()
            .0
    };
    // Read the same checked-in labels as the corpus oracle. Matching a
    // complete quoted name avoids treating a prefix as a labeled question.
    let valid = group("VALID");
    let invalid = group("REFUTABLE");
    let cfg = Config::default()
        .with_max_conflicts(5_000)
        .with_max_propagations(320_000)
        .with_max_nodes(1 << 20);
    let mut counter = counter::Counters::open();
    println!(
        "case\tgroup\texpected\tverdict\tguards\tbefore\tafter\tsimp_end\tsimp_cpu_ns\tsimp_ins\tproof_cpu_ns\tproof_ins\tchanged\tanswer"
    );
    for warm in [true, false] {
        let norm = Arc::new(NormalFormSolver::new(NfOptions::default().with_memo(0)));
        let eng = Engine::builder()
            .mba_solver(norm.clone())
            .builtin()
            .mba_cache(Arc::new(NoCache))
            .strategy(
                Strategy::deobfuscate()
                    .with_mba(MbaConfig::default().with_opaque_sweep(true))
                    .with_sharing(Sharing::Ignored),
            )
            .build()
            .unwrap();
        let sim = prove::Simplifiers::new().with_mba_solver(norm);
        let _ = sim.engine(cfg.strict, cfg.proved_words);
        for f in &files {
            let name = f.file_stem().unwrap().to_str().unwrap();
            let text = fs::read_to_string(f).unwrap();
            let key = format!("\"{name}\"");
            let expected = if valid.contains(&key) {
                "unsat"
            } else if invalid.contains(&key) {
                "sat"
            } else {
                assert!(name.starts_with("word_"));
                "word"
            };
            let start = counter.start();
            let mut cx = Context::new();
            let (e, guards, a) = parse(&mut cx, &text);
            let run = Run::default()
                .with_per_call(Budget::fuel(200_000))
                .with_assumptions(&a);
            let out = eng.run(&mut cx, &[e], run).unwrap().roots[0];
            let sc = counter.stop(start);
            let before = cx.post_order(&[e]).unwrap().len();
            let after = cx.post_order(&[out.expr]).unwrap().len();
            let (verdict, p) = if expected != "word" {
                let t = counter.start();
                let mut query = Context::new();
                let (q, _, path) = parse(&mut query, &text);
                let result =
                    prove::valid_under_with(&mut query, q, Some(&path), &cfg, &sim).unwrap();
                let p = counter.stop(t);
                let v = match result {
                    Outcome::Proved(_) => "unsat",
                    Outcome::Refuted(_) => "sat",
                    Outcome::Unknown(_) => "unknown",
                    _ => panic!("new outcome"),
                };
                assert!(v == "unknown" || v == expected, "{name} {v} vs {expected}");
                (v, p)
            } else {
                ("word", Default::default())
            };
            if warm {
                continue;
            }
            if let Some(dir) = &export {
                let mut roots = vec![e];
                roots.extend(&guards);
                let mut script = format!(
                    "(set-logic QF_BV)\n{}",
                    smtlib::export(&mut cx, &roots).unwrap()
                );
                if expected != "word" {
                    for i in 1..roots.len() {
                        script.push_str(&format!("(assert (= root{i} #b1))\n"));
                    }
                    script.push_str("(assert (= root0 #b0))\n(check-sat)\n");
                    fs::write(dir.join(format!("{name}.smt2")), script).unwrap();
                }
                let term = smtlib::export(&mut cx, &[e]).unwrap();
                fs::write(
                    dir.join(format!("{name}.term")),
                    format!("(set-logic QF_BV)\n{term}"),
                )
                .unwrap();
                let m = smtlib::equivalence_query_under(&mut cx, e, out.expr, &a, out.relies_on)
                    .unwrap();
                fs::write(dir.join(format!("rewrites/{name}.smt2")), m).unwrap();
            }
            let display = cx.display(out.expr).to_string().replace(['\n', '\t'], " ");
            println!(
                "{name}\tbundled\t{expected}\t{verdict}\t{}\t{before}\t{after}\t{:?}\t{}\t{}\t{}\t{}\t{}\t{display}",
                guards.len(),
                out.end,
                sc.cpu_ns,
                sc.instructions.unwrap_or(0),
                p.cpu_ns,
                p.instructions.unwrap_or(0),
                e != out.expr
            );
        }
    }
}
