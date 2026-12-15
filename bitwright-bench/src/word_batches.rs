//! W64 batches with independent predicates and retained intermediate results.
//! Time only Engine::run. Each replay uses the original input handles.
use crate::counter::Counters;
use bitwright::engine::{End, Engine, Phase, Run, Strategy};
use bitwright::{Bounded, Context, Expr, ParseOptions, Width};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

// A # suffix gives every group its own symbols. The last expression in a
// shared group retains values used by the preceding predicates.
fn cases() -> Vec<(&'static str, &'static str, Vec<String>)> {
    let l = "(z#*x#*x#+(t#|1)*x#)";
    let p = format!("{l}==y#*(z#*y#+(t#|1))");
    let low = "zext<64>(trunc<8>(x#))";
    let a = format!("popcnt({low}^u#)");
    let b = format!("popcnt({low}|u#)");
    let [x, y, z] = ["x", "y", "z"].map(|v| {
        let v = format!("zext<64>(trunc<8>({v}#))");
        format!("({v}*{v}-{v})")
    });
    vec![
        ("offset", "miss", vec!["x#*(z#*x#+3)==y#*(z#*y#+5)".into()]),
        (
            "view",
            "miss",
            vec![format!("{a}==popcnt(zext<64>(trunc<8>(y#))|u#)")],
        ),
        ("even", "miss", vec!["x#*(z#*x#+4)!=y#*(z#*y#+4)".into()]),
        ("quadratic", "hit", vec![p.clone()]),
        ("count", "hit", vec![format!("{a}=={b}")]),
        (
            "div",
            "hit",
            vec!["(udiv(x#,z#)==udiv(y#,z#))&(urem(x#,z#)==urem(y#,z#))".into()],
        ),
        ("linear", "shared", vec![p, l.into()]),
        (
            "counts",
            "shared",
            vec![format!("{a}=={b}"), format!("concat({a},{b})")],
        ),
        (
            "packed",
            "shared",
            vec![
                format!("{x}!={y}"),
                format!("{y}=={z}"),
                format!("concat({x},{y})"),
            ],
        ),
    ]
}

fn size(cx: &mut Context, roots: &[Expr]) -> Result<u32> {
    match cx.dag_size(roots, u32::MAX)? {
        Bounded::Exact(n) => Ok(n),
        _ => Err("incomplete DAG size".into()),
    }
}

fn sample(
    engine: &Engine,
    timer: &mut Counters,
    label: &str,
    src: &[String],
    groups: usize,
    pos: usize,
    preheat: bool,
) -> Result<()> {
    let opts = ParseOptions::width(Width::W64);
    // Discard one complete pair to warm process-wide tables.
    for rep in 0..=3 {
        let mut cx = Context::new();
        let mut roots = Vec::new();
        for i in 0..groups {
            let mut block = src
                .iter()
                .map(|s| cx.parse(&s.replace('#', &i.to_string()), &opts))
                .collect::<std::result::Result<Vec<_>, _>>()?;
            if preheat && engine.simplify(&mut cx, block[0])?.end != End::Completed {
                return Err(format!("preheat stopped in {label}").into());
            }
            if let Some(last) = block.pop() {
                block.insert(pos, last);
            }
            roots.extend(block);
        }
        let before = size(&mut cx, &roots)?;
        let mut measure = || -> Result<_> {
            let start = timer.start();
            let out = engine.run(&mut cx, &roots, Run::default())?;
            Ok((out, timer.stop(start)))
        };
        let pair = [measure()?, measure()?];
        for (call, (out, reading)) in pair.into_iter().enumerate() {
            if out
                .roots
                .iter()
                .any(|r| r.end != End::Completed || !r.relies_on.is_none())
            {
                return Err(format!("incomplete output in {label}").into());
            }
            if rep == 0 {
                continue;
            }
            let result = out.roots.iter().map(|r| r.expr).collect::<Vec<_>>();
            let after = size(&mut cx, &result)?;
            let changed = out.roots.iter().filter(|r| r.changed).count();
            let mut digest = 0u64;
            for e in result {
                digest = digest.rotate_left(7) ^ cx.structural_hash(e)?;
            }
            let ins = reading
                .instructions
                .map(|n| n.to_string())
                .unwrap_or_default();
            println!(
                "{label}\t{rep}\t{}\t{}\t{}\t{ins}\t{}\t{}\t{}\t{changed}\t{before}\t{after}\t{digest:016x}",
                call + 1,
                reading.cpu_ns,
                reading.wall_ns,
                out.stats.node_visits,
                out.stats.pass_work,
                out.stats.memo_hits
            );
        }
    }
    Ok(())
}

pub fn report() -> Result<()> {
    let linear = Engine::builder()
        .builtin()
        .strategy(Strategy::new(
            "linear+compares",
            vec![Phase::Linear, Phase::Compares],
        ))
        .build()?;
    let mut timer = Counters::open();
    println!(
        "profile\tcase\tgroup\tgroups\troots\tretained_at\tpreheat\trep\tcall\tcpu_ns\twall_ns\tins\tvisits\twork\tmemo\tchanged\tbefore\tafter\tdigest"
    );
    for (profile, engine) in [
        ("standard", Engine::standard()),
        ("linear+compares", linear),
    ] {
        for (case, group, src) in cases() {
            for groups in [1, 8, 24, 96] {
                if groups == 96 && !matches!(case, "offset" | "quadratic") {
                    continue;
                }
                for pos in 0..src.len() {
                    let retained = if src.len() == 1 { 0 } else { pos + 1 };
                    for preheat in [false, true] {
                        if preheat && retained == 0 {
                            continue;
                        }
                        let roots = groups * src.len();
                        let label = format!(
                            "{profile}\t{case}\t{group}\t{groups}\t{roots}\t{retained}\t{preheat}"
                        );
                        sample(&engine, &mut timer, &label, &src, groups, pos, preheat)?;
                    }
                }
            }
        }
    }
    Ok(())
}
