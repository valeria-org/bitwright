//! Replay the full TSV from compare/examples/word_controls.rs, one mode per process.
//! Run `cargo run -p bitwright-bench --release --example word_control_bench -- MODE controls.tsv`.
//! Modes are compares, standard, compile, mba and proof. Alternate baseline and
//! candidate order across runs. Filter near misses by group after measurement.
//! Proof asks whether the input always equals zero and reports the input DAG.
#[allow(dead_code)]
#[path = "../src/counter.rs"]
mod counter;
#[allow(dead_code)]
#[path = "../src/workload.rs"]
mod workload;

use bitwright::engine::{Budget, Engine, Phase, Run, Sharing, Strategy};
use bitwright::mba::{MbaConfig, NfOptions, NoCache, NormalFormSolver};
use bitwright::prove::{self, Config, Outcome};
use bitwright::{Bounded, CmpOp, Context, Expr, ParseOptions, Width};
use std::io::{self, Write};
use std::sync::Arc;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn digest(s: &str) -> u64 {
    s.bytes().fold(0xcbf29ce484222325, |h, b| {
        (h ^ u64::from(b)).wrapping_mul(0x100000001b3)
    })
}

fn unescape(s: &str) -> Result<String> {
    let mut chars = s.chars();
    let mut out = String::new();
    while let Some(c) = chars.next() {
        out.push(if c == '\\' {
            match chars.next() {
                Some('n') => '\n',
                Some('t') => '\t',
                Some('\\') => '\\',
                _ => return Err("invalid TSV escape".into()),
            }
        } else {
            c
        });
    }
    Ok(out)
}

fn size(cx: &mut Context, e: Expr) -> Result<u32> {
    let Bounded::Exact(n) = cx.dag_size(&[e], u32::MAX)? else {
        return Err("DAG exceeds size limit".into());
    };
    Ok(n)
}

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().collect();
    let [_, mode, path] = args.as_slice() else {
        return Err("usage: word_control_bench MODE controls.tsv".into());
    };
    let text = std::fs::read_to_string(path)?;
    let mut lines = text.lines();
    if lines.next() != Some("id\tgroup\twidth\tinput_hash\tinput") {
        return Err("expected word_controls TSV header".into());
    }
    let mut cases = Vec::new();
    for line in lines {
        let fields: Vec<_> = line.split('\t').collect();
        let [id, group, bits, hash, input] = fields[..] else {
            return Err(format!("invalid control row: {line}").into());
        };
        let id = id.parse::<usize>()?;
        let input = unescape(input)?;
        let hash = u64::from_str_radix(hash, 16)?;
        if hash != digest(&input) {
            return Err(format!("input hash mismatch for case {id}").into());
        }
        cases.push((id, group, Width::new(bits.parse()?)?, input, hash));
    }
    cases.sort_unstable_by_key(|row| row.0);
    if cases.is_empty() || cases.windows(2).any(|p| p[0].0 == p[1].0) {
        return Err("expected nonempty input with distinct case IDs".into());
    }
    let mut rng = workload::Rng::new(0xa982_6bbd);
    for i in 0..cases.len() {
        cases.swap(i, rng.below(i as u64 + 1) as usize);
    }

    let cfg = Config::default()
        .with_max_conflicts(5_000)
        .with_max_propagations(320_000)
        .with_max_nodes(1 << 20);
    let mut timer = counter::Counters::open();
    if let Some(reason) = &timer.unavailable {
        eprintln!("Instruction counts unavailable ({reason}). The ins column will be blank.");
    }
    let mut rows = io::BufWriter::new(io::stdout().lock());
    writeln!(
        rows,
        "group\tid\twidth\tbefore\tafter\tverdict\tins\tcpu_ns\twall_ns\tpasswork\tinput_hash\toutput_hash"
    )?;
    // Filter after choosing warm-up rows so both versions visit the same IDs.
    let warmup = cases.iter().take(32).map(|row| (true, row));
    let mut written = 0;
    for (warm, (id, group, width, input, hash)) in
        warmup.chain(cases.iter().map(|row| (false, row)))
    {
        if mode == "proof" && (!id.is_multiple_of(7) || *group == "rand120_w64") {
            continue;
        }
        // Each case gets fresh solver state. Only context creation, parsing and
        // the simplification or proof (including goal construction) are timed.
        let opts = ParseOptions::width(*width);
        let solver = Arc::new(NormalFormSolver::new(NfOptions::default().with_memo(0)));
        let simplifiers = prove::Simplifiers::new().with_mba_solver(solver.clone());
        let builder = || Engine::builder().builtin();
        let engine = match mode.as_str() {
            "standard" => builder().strategy(Strategy::standard()).build()?,
            "compile" => builder().strategy(Strategy::compile()).build()?,
            "compares" => builder()
                .strategy(
                    Strategy::new("compare", vec![Phase::Compares])
                        .with_max_rounds(1)
                        .with_sharing(Sharing::Ignored),
                )
                .build()?,
            "mba" => builder()
                .mba_cache(Arc::new(NoCache))
                .mba_solver(solver)
                .strategy(
                    Strategy::deobfuscate()
                        .with_mba(MbaConfig::default().with_opaque_sweep(true))
                        .with_sharing(Sharing::Ignored),
                )
                .build()?,
            // Warm the default engine outside the clock. The proof itself
            // uses the fresh simplifier handle above.
            "proof" => Engine::standard(),
            _ => return Err(format!("unknown mode {mode}").into()),
        };
        let start = timer.start();
        let mut cx = Context::new();
        let e = cx
            .parse(input, &opts)
            .map_err(|err| format!("case {id}: {err}"))?;
        let (cost, out, work, verdict) = if mode == "proof" {
            let zero = cx.zero(cx.width(e)?)?;
            let goal = cx.cmp(CmpOp::Eq, e, zero)?;
            let answer = prove::valid_under_with(&mut cx, goal, None, &cfg, &simplifiers)?;
            let cost = timer.stop(start);
            let verdict = match answer {
                Outcome::Proved(_) => "proved",
                Outcome::Refuted(_) => "refuted",
                Outcome::Unknown(_) => "unknown",
                _ => return Err("unexpected proof outcome".into()),
            };
            (cost, e, 0, verdict.to_owned())
        } else {
            let run = Run::default().with_per_call(Budget::fuel(200_000));
            let result = engine.run(&mut cx, &[e], run)?;
            let cost = timer.stop(start);
            let root = result.roots[0];
            if result.stats.quarantined != 0 || !root.relies_on.is_none() {
                return Err(format!("unexpected quarantine or reliance in case {id}").into());
            }
            (
                cost,
                root.expr,
                result.stats.pass_work,
                format!("{:?}", root.end),
            )
        };
        if !warm {
            let ins = cost.instructions.map(|v| v.to_string()).unwrap_or_default();
            writeln!(
                rows,
                "{group}\t{id}\t{}\t{}\t{}\t{verdict}\t{ins}\t{}\t{}\t{work}\t{hash:016x}\t{:016x}",
                width.bits(),
                size(&mut cx, e)?,
                size(&mut cx, out)?,
                cost.cpu_ns,
                cost.wall_ns,
                digest(&cx.display(out).to_string())
            )?;
            written += 1;
        }
    }
    if written == 0 {
        return Err("no controls selected".into());
    }
    Ok(rows.flush()?)
}
