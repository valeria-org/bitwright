//! Two independent paths from text: simplify the left side without the answer,
//! and ask whether both sides agree. A fresh context per call with both MBA caches off.
use crate::counter::Counters;
use bitwright::engine::{Budget, Engine, Run, Sharing, Strategy};
use bitwright::mba::{MbaConfig, NfOptions, NoCache, NormalFormSolver};
use bitwright::prove::{self, Config, Outcome};
use bitwright::{Bounded, Context, ParseOptions, Width, smtlib};
use std::path::Path;
use std::sync::Arc;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn instantiate(text: &str, w: u16) -> String {
    text.replace("{w}", &w.to_string())
        .replace("{half}", &((1u64 << (w / 2)) - 1).to_string())
        .replace("{mask}", &((1u64 << (w - 2)) - 1).to_string())
        .replace("{quarter}", &((1u64 << (w / 4)) - 1).to_string())
        .replace("{top}", &(w - 1).to_string())
}

pub fn report(dir: Option<&Path>) -> Result<()> {
    if let Some(dir) = dir {
        std::fs::create_dir_all(dir.join("rewrites"))?;
    }
    let cfg = Config::default()
        .with_max_conflicts(5000)
        .with_max_propagations(320_000)
        .with_max_nodes(1 << 20);
    let mut timer = Counters::open();
    println!(
        "case\tgroup\texpected\tverdict\tbefore\tafter\ttarget\texact\tsimp_cpu_ns\tsimp_wall_ns\tsimp_ins\tproof_cpu_ns\tproof_wall_ns\tproof_ins\tchanged\tanswer"
    );
    // Include all families in warm-up so that one-time synth tables do not
    // get charged to whichever example first needs them.
    for warm in [true, false] {
        // No answer from the warm-up may be reused by the timed pass. The
        // normal-form solver has its own memo in addition to the MBA cache.
        let solver = Arc::new(NormalFormSolver::new(NfOptions::default().with_memo(0)));
        let simplifiers = prove::Simplifiers::new().with_mba_solver(solver.clone());
        let engine = Engine::builder()
            .mba_solver(solver)
            .builtin()
            .mba_cache(Arc::new(NoCache))
            .strategy(
                Strategy::deobfuscate()
                    .with_mba(MbaConfig::default().with_opaque_sweep(true))
                    .with_sharing(Sharing::Ignored),
            )
            .build()?;
        let _ = simplifiers.engine(cfg.strict, cfg.proved_words);
        for row in include_str!("word_predicates.tsv").lines().skip(1) {
            let fields = row.split('\t').collect::<Vec<_>>();
            let [name, positive, target, negative, valid_group, invalid_group] = fields[..] else {
                return Err(row.into());
            };
            for w in [8, 16, 32, 64] {
                let opts = ParseOptions::width(Width::new(w)?);
                let rhs = instantiate(target, w);
                for (valid, lhs) in [(true, positive), (false, negative)] {
                    let lhs = instantiate(lhs, w);
                    let label = if valid { "unsat" } else { "sat" };
                    let id = format!("{name}-{w}-{label}");
                    let group = if valid { valid_group } else { invalid_group };
                    let start = timer.start();
                    let mut cx = Context::new();
                    let a = cx.parse(&lhs, &opts)?;
                    let run = engine.run(
                        &mut cx,
                        &[a],
                        Run::default().with_per_call(Budget::fuel(200_000)),
                    )?;
                    let answer = run.roots[0];
                    let s = timer.stop(start);
                    if !matches!(answer.end, bitwright::engine::End::Completed)
                        || !answer.relies_on.is_none()
                    {
                        return Err(format!("{id}: {answer:?}").into());
                    }
                    let b = cx.parse(&rhs, &opts)?;
                    let mut size = |e| match cx.dag_size(&[e], u32::MAX).unwrap() {
                        Bounded::Exact(n) => n,
                        _ => unreachable!(),
                    };
                    let (before, after, target) = (size(a), size(answer.expr), size(b));
                    let exact = answer.expr == b;
                    let original = a;
                    let changed = answer.expr != original;
                    if exact && !valid {
                        return Err(format!("invalid rewrite: {id}").into());
                    }
                    let text = cx
                        .display(answer.expr)
                        .to_string()
                        .replace(['\t', '\n'], " ");

                    let start = timer.start();
                    let mut query = Context::new();
                    let a = query.parse(&lhs, &opts)?;
                    let b = query.parse(&rhs, &opts)?;
                    let pred = query.cmp(bitwright::CmpOp::Eq, a, b)?;
                    let result =
                        prove::valid_under_with(&mut query, pred, None, &cfg, &simplifiers)?;
                    let p = timer.stop(start);
                    let verdict = match result {
                        Outcome::Proved(_) if valid => "unsat",
                        Outcome::Refuted(_) if !valid => "sat",
                        Outcome::Unknown(_) => "unknown",
                        other => return Err(format!("contradiction on {id}: {other:?}").into()),
                    };
                    if warm {
                        continue;
                    }
                    if let Some(dir) = dir {
                        // This second obligation checks the actual returned
                        // expression, even if it differs from the conjecture.
                        let check = smtlib::equivalence_query(&mut cx, original, answer.expr)?;
                        std::fs::write(dir.join("rewrites").join(format!("{id}.smt2")), check)?;
                        let script = smtlib::equivalence_query(&mut query, a, b)?;
                        std::fs::write(dir.join(format!("{id}.smt2")), script)?;
                        let term = smtlib::export(&mut query, &[a])?;
                        std::fs::write(
                            dir.join(format!("{id}.term")),
                            format!("(set-logic QF_BV)\n{term}"),
                        )?;
                    }
                    let ins = |i: Option<u64>| i.map(|n| n.to_string()).unwrap_or_default();
                    println!(
                        "{id}\t{group}\t{label}\t{verdict}\t{before}\t{after}\t{target}\t{exact}\t{}\t{}\t{}\t{}\t{}\t{}\t{changed}\t{text}",
                        s.cpu_ns,
                        s.wall_ns,
                        ins(s.instructions),
                        p.cpu_ns,
                        p.wall_ns,
                        ins(p.instructions)
                    );
                }
            }
        }
    }
    Ok(())
}
