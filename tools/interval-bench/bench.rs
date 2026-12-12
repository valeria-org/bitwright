//! Run both binaries in release mode. Keep the metered build separate.
use bitwright::engine::{Allowance, Budget, Engine, Run, minimize_interval_predicate};
use bitwright::{Assumptions, Context, Expr, ParseOptions, Width, traps};
use std::hint::black_box;
use std::time::Instant;

#[allow(dead_code)]
#[path = "../../bitwright-bench/src/workload.rs"]
mod workload;

#[cfg(feature = "meter")]
mod meter;
#[cfg(not(feature = "meter"))]
mod meter {
    pub fn snapshot() -> (u64, u64) {
        (0, 0)
    }
}

const WIDTHS: [u16; 6] = [4, 8, 13, 16, 32, 64];
// Fewer repetitions for the larger DAGs. Every trial includes all widths.
const CASES: &[(&str, usize)] = &[
    ("sdiv", 4),
    ("thresholds", 4),
    ("mux", 2),
    ("range", 2),
    ("factor", 2),
    ("overlap", 2),
    ("grid64", 1),
    ("larger", 1),
    ("derived", 2),
    ("care", 2),
    ("ordered", 2),
    ("alternating", 2),
    ("wide", 4),
    ("arithmetic", 4),
    ("mixed_dag", 1),
    ("workbench", 1),
];

struct Input {
    cx: Context,
    pred: Expr,
    paths: Vec<Assumptions>,
}

fn fixture(shape: &str, i: usize) -> Input {
    let mut cx = Context::new();
    let w = if shape == "wide" {
        Width::W128
    } else {
        workload::width(WIDTHS[i % WIDTHS.len()])
    };
    let mut paths = Vec::new();
    let options = ParseOptions::width(w);
    let pred = match shape {
        "sdiv" | "wide" | "alternating" => {
            let x = cx.symbol("x", w).unwrap();
            let y = cx.symbol("y", w).unwrap();
            if shape == "alternating" {
                for s in ["x == (1 << 3)", "y != 0"] {
                    let test = cx.parse(s, &options).unwrap();
                    let mut a = Assumptions::new();
                    a.assume_true(&mut cx, test).unwrap();
                    paths.push(a);
                }
            }
            traps::sdiv(&mut cx, x, y).unwrap()
        }
        "workbench" => {
            let (width, lines, index) = match i % 10 {
                j @ 0..=7 => (
                    Width::W32,
                    include_str!("../../workbench/samples/corpus-32.txt"),
                    j,
                ),
                j => (
                    Width::W64,
                    include_str!("../../workbench/samples/corpus-64.txt"),
                    j - 8,
                ),
            };
            let expr = lines
                .lines()
                .filter(|s| !s.is_empty() && !s.starts_with('#'))
                .nth(index)
                .unwrap();
            cx.parse(expr, &ParseOptions::width(width)).unwrap()
        }
        "mixed_dag" => workload::dag(
            &mut cx,
            0x5ca1e + i as u64,
            workload::Dag {
                // This generator includes byte swaps.
                width: workload::width([8, 16, 24, 32, 64, 128][i % 6]),
                symbols: 6,
                nodes: 80,
                heavy_ops: true,
            },
        ),
        _ => {
            let source = match shape {
                "thresholds" => "((x <s 0) & (y <=u 3)) | ((z == 1) & (x >=s 0))",
                "mux" => "((x == 1) & (y == 0)) | ((x != 1) & (z == 0)) | ((y == 0) & (z == 0))",
                "range" => "(((x - 3) <=u 4) & (y <s 0)) | ((x <=u 1) & (z == 0))",
                "factor" => {
                    "((x >=u 3) & (x <=u 6) & (y == 0)) | ((x >=u 3) & (x <=u 6) & (y != 0))"
                }
                "overlap" => "((x <=u 3) & (y != 0)) | ((x >=u 2) & (z == 1))",
                "grid64" => {
                    "((x == 1) & (y == ~0)) | ((y == 1) & (z == ~0)) | ((z == 1) & (x == ~0))"
                }
                "larger" => {
                    "((x == 1) & (y == ~0)) | ((y == 1) & (z == ~0)) | ((z == 1) & (x == ~0)) | ((x == 3) & (z == 0))"
                }
                "derived" => "((x == 1) & ((x + y) == 1)) | ((y & z) == 3)",
                "care" | "ordered" => "((x >=u 3) & (y <u 3)) | ((x == 1) & (y == 7))",
                "arithmetic" => "((x & y) + (x | y)) ^ (x * 3)",
                _ => unreachable!(),
            };
            let root = cx.parse(source, &options).unwrap();
            if matches!(shape, "care" | "ordered") {
                let s = if shape == "care" {
                    "~((x == 1) & (y == 7))"
                } else {
                    "x <u y"
                };
                let test = cx.parse(s, &options).unwrap();
                let mut a = Assumptions::new();
                a.assume_true(&mut cx, test).unwrap();
                paths.push(a);
            }
            root
        }
    };
    Input { cx, pred, paths }
}

// For each shape, the exact expression, charges and stopping reason are
// compared to the other builds separately from timing.
#[derive(Default)]
struct Sample {
    queries: u64,
    ns: u128,
    calls: u64,
    bytes: u64,
    rewrites: u64,
    work: u64,
    digest: u64,
}

fn measure(engine: &Engine, shape: &str, mode: &str, n: usize) {
    let mut total = Sample::default();
    let warm = mode == "warm";
    let repeats = if warm && shape == "mixed_dag" {
        2
    } else if warm {
        24
    } else if shape == "alternating" {
        8
    } else {
        1
    };
    for i in 0..n {
        let Input {
            mut cx,
            pred,
            paths,
        } = fixture(shape, i);
        for j in 0..(repeats + usize::from(warm)) {
            let path = paths.get(j % paths.len().max(1));
            let mut allow = Allowance::new(Budget::default());
            let mut run = Run::default().with_allowance(&mut allow);
            if let Some(a) = path {
                run = run.with_assumptions(a);
            }
            let start_alloc = meter::snapshot();
            let start = Instant::now();
            let result = if mode == "direct" {
                black_box(
                    minimize_interval_predicate(&mut cx, pred, path, Budget::default()).unwrap(),
                )
                .map_or(pred, |(e, _)| e)
            } else {
                let out = black_box(engine.run(&mut cx, &[pred], run).unwrap());
                let root = out.roots[0];
                assert_eq!(root.end, bitwright::engine::End::Completed);
                root.expr
            };
            let ns = start.elapsed().as_nanos();
            let (calls, bytes) = meter::snapshot();
            if warm && j == 0 {
                continue;
            }
            total.queries += 1;
            total.ns += ns;
            total.calls += calls - start_alloc.0;
            total.bytes += bytes - start_alloc.1;
            total.rewrites += u64::from(result != pred);
            total.work += allow.spent().pass_work;
            total.digest = total
                .digest
                .rotate_left(7)
                .wrapping_add(cx.structural_hash(result).unwrap());
        }
    }
    emit(shape, mode, &total);
}

fn emit(shape: &str, mode: &str, r: &Sample) {
    println!(
        "{shape},{mode},{},{},{},{},{},{},{:016x}",
        r.queries, r.ns, r.calls, r.bytes, r.rewrites, r.work, r.digest
    );
}

// Both schedules include fixture construction, dispatch and destruction.
// No mutable store is shared across workers.
fn throughput(workers: usize, n: usize) {
    let jobs = n * 6 * CASES.len();
    let start = Instant::now();
    let partials = std::thread::scope(|s| {
        let handles: Vec<_> = (0..workers)
            .map(|id| {
                s.spawn(move || {
                    let engine = Engine::standard();
                    let mut accum = Sample::default();
                    for job in (id..jobs).step_by(workers) {
                        let i = job / CASES.len();
                        let Input {
                            mut cx,
                            pred,
                            paths,
                        } = fixture(CASES[job % CASES.len()].0, i);
                        let mut run = Run::default();
                        if let Some(path) = paths.get(i % paths.len().max(1)) {
                            run = run.with_assumptions(path);
                        }
                        let out = engine.run(&mut cx, &[pred], run).unwrap();
                        let r = out.roots[0];
                        assert_eq!(r.end, bitwright::engine::End::Completed);
                        accum.queries += 1;
                        accum.rewrites += u64::from(r.changed);
                        accum.digest = accum.digest.wrapping_add(
                            cx.structural_hash(r.expr)
                                .unwrap()
                                .rotate_left((job % 64) as u32),
                        );
                    }
                    accum
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().unwrap())
            .collect::<Vec<_>>()
    });
    let mut total = Sample {
        ns: start.elapsed().as_nanos(),
        ..Sample::default()
    };
    for r in partials {
        total.queries += r.queries;
        total.rewrites += r.rewrites;
        total.digest = total.digest.wrapping_add(r.digest);
    }
    emit(
        "mixed",
        if workers == 1 { "serial" } else { "parallel3" },
        &total,
    );
}

fn main() {
    let n: usize = std::env::args()
        .nth(1)
        .map(|s| s.parse().unwrap())
        .unwrap_or(4);
    assert!(n > 0);
    let engine = Engine::standard();
    println!("shape,mode,queries,ns,allocations,requested_bytes,rewrites,pass_work,digest");
    for &(shape, scale) in CASES {
        let batch = if shape == "workbench" {
            10
        } else {
            WIDTHS.len()
        };
        let count = n * batch * scale;
        if !matches!(shape, "arithmetic" | "mixed_dag" | "workbench") {
            measure(&engine, shape, "direct", count);
        }
        measure(&engine, shape, "cold", count);
        if shape != "alternating" {
            measure(&engine, shape, "warm", batch * n);
        }
    }
    if !cfg!(feature = "meter") {
        throughput(1, n);
        throughput(3, n);
    }
}
