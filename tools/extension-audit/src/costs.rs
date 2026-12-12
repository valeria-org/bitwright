use bitwright::engine::{Engine, Run};
use bitwright::prove::{Incremental, IncrementalAnswer as Answer, Limits, Unknown};
use bitwright::{BitVec, Context, SymbolKey, Width};

use bitwright::ext::{ExtOp, ExtSig, Registry};
use bitwright::{BinOp, ContextConfig, Error, Expr, KnownBits};
use std::hint::black_box;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::time::Instant;

static SIG: AtomicUsize = AtomicUsize::new(0);
static EVAL: AtomicUsize = AtomicUsize::new(0);
static KB: AtomicUsize = AtomicUsize::new(0);
static EXPAND: AtomicUsize = AtomicUsize::new(0);
fn counts() -> [usize; 4] {
    [&SIG, &EVAL, &KB, &EXPAND].map(|a| a.swap(0, Relaxed))
}

fn check_counts(label: &str, expected: [usize; 4], verify: bool) {
    let actual = counts();
    println!("{label} {actual:?}");
    if verify {
        assert_eq!(actual, expected, "{label}");
    }
}

// Equal host work per callback for every subset of outputs requested.
struct Bundle;
impl ExtOp for Bundle {
    fn name(&self) -> &str {
        "audit.bundle"
    }
    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        SIG.fetch_add(1, Relaxed);
        match args {
            [w] => Ok(ExtSig::new(&[("out", *w); 8])),
            _ => Err("one operand".into()),
        }
    }
    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        EVAL.fetch_add(1, Relaxed);
        let x = args[0];
        for (i, y) in out.iter_mut().enumerate() {
            *y = BitVec::apply_bin(
                BinOp::Add,
                &x,
                &BitVec::wrapping_from_u64(x.width(), i as u64),
            )
            .unwrap();
        }
    }
    fn known_bits(&self, _: &[KnownBits], _: &mut [KnownBits]) {
        KB.fetch_add(1, Relaxed);
    }
    fn expand(&self, c: &mut Context, args: &[Expr]) -> Option<Result<Vec<Expr>, Error>> {
        EXPAND.fetch_add(1, Relaxed);
        Some(
            (0..8)
                .map(|i| {
                    let k = c.constant(&BitVec::wrapping_from_u64(c.width(args[0])?, i))?;
                    c.add(args[0], k)
                })
                .collect(),
        )
    }
}
fn median_ns(warmups: usize, calls: usize, mut f: impl FnMut()) -> u128 {
    for _ in 0..warmups {
        f();
    }
    let mut times = [0; 9];
    for t in &mut times {
        let start = Instant::now();
        for _ in 0..calls {
            f();
        }
        *t = start.elapsed().as_nanos() / calls as u128;
    }
    times.sort_unstable();
    times[4]
}
fn bundle(verify: bool) {
    let registry = Arc::new(Registry::builder().register(Bundle).unwrap().build());
    let id = registry.id("audit.bundle").unwrap();
    let mut c = Context::with_registry(ContextConfig::default(), registry);
    let x = c.symbol("x", Width::W32).unwrap();
    let k = c.constant_u64(Width::W32, 42).unwrap();
    let env = [(
        SymbolKey::from("x"),
        BitVec::wrapping_from_u64(Width::W32, 42),
    )];
    counts();
    let outputs = c.ext(id, &[x]).unwrap();
    check_counts(
        "[signature,eval,known_bits,expand] symbolic construction",
        [1, 0, 0, 0],
        verify,
    );
    let folded = c.ext(id, &[k]).unwrap();
    check_counts("constant construction", [1, 1, 0, 0], verify);
    for r in &outputs {
        black_box(c.facts(*r).unwrap());
    }
    check_counts("cold facts", [1, 0, 1, 0], verify);
    for r in &outputs {
        black_box(c.facts(*r).unwrap());
    }
    check_counts("warm facts", [0; 4], verify);
    let predicates: Vec<_> = outputs
        .iter()
        .zip(&folded)
        .map(|(&output, &k)| c.eq(output, k).unwrap())
        .collect();
    let mut inc = Incremental::new(1 << 20);
    counts();
    let answer = inc
        .solve(&mut c, &predicates, Limits::conflicts(100))
        .unwrap();
    assert!(matches!(answer, Answer::Sat(_)));
    check_counts("expanded outputs 8, callbacks", [1, 0, 0, 1], verify);
    for n in [1, 2, 4, 8] {
        let values = c.eval(&outputs[..n], &env[..]).unwrap();
        assert_eq!(values, c.eval(&folded[..n], &env[..]).unwrap());
        c.eval(&outputs[..n], &env[..]).unwrap();
        counts();
        black_box(c.eval(&outputs[..n], &env[..]).unwrap());
        let count = counts();
        if verify {
            assert_eq!(count, [1, 1, 0, 0], "evaluating {n} outputs");
        }
        let ns = median_ns(200, 10_000, || {
            black_box(c.eval(&outputs[..n], &env[..]).unwrap());
        });
        println!("warm eval {n} outputs {count:?} {ns} ns");
    }
    let one = median_ns(200, 10_000, || {
        black_box(c.ext_output(id, 0, &[k]).unwrap());
    });
    let all = median_ns(200, 10_000, || {
        black_box(c.ext(id, &[k]).unwrap());
    });
    println!("repeated construction on constants, one {one} ns, all {all} ns");
    let g = c.symbol("g", Width::W1).unwrap();
    let h = c.constant_u64(Width::W32, 999).unwrap();
    let choice = c.select(g, k, h).unwrap();
    let ext = c.ext_output(id, 1, &[choice]).unwrap();
    let native = Bundle.expand(&mut c, &[choice]).unwrap().unwrap()[1];
    let e = Engine::standard();
    let mixed = c.sub(ext, native).unwrap();
    let out = e.run(&mut c, &[mixed], Run::default()).unwrap();
    let shown = c.display(out.roots[0].expr).to_string();
    let host_set = c.enumerate_values(ext, 2).unwrap();
    let native_set = c.enumerate_values(native, 2).unwrap();
    println!("host/native difference -> {shown}, bounded covers {host_set:?} {native_set:?}");
    if verify {
        assert_eq!(
            c.as_const(out.roots[0].expr).unwrap(),
            Some(BitVec::zero(Width::W32))
        );
        assert_eq!(
            host_set,
            Some(vec![
                BitVec::wrapping_from_u64(Width::W32, 43),
                BitVec::wrapping_from_u64(Width::W32, 1000),
            ])
        );
        assert_eq!(host_set, native_set);
    }
}

struct True;
impl ExtOp for True {
    fn name(&self) -> &str {
        "probe.true"
    }
    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        match args {
            [_] => Ok(ExtSig::new(&[("out", Width::W1)])),
            _ => Err("one arg".into()),
        }
    }
    fn eval(&self, _args: &[BitVec], out: &mut [BitVec]) {
        out[0] = BitVec::from_bool(true);
    }
}
/// Complementing the product, then complementing each slice, forces a full
/// multiply without adding any AND gates. Both queries ask for the same bits
/// in the same order. Only solver creation, solving and drop are timed.
fn time_joined(c: &mut Context, product: Expr, both: Expr) -> crate::Result {
    let inverted = c.not(product)?;
    let mut observation = |start, value| -> crate::Result<Expr> {
        let window = c.extract(inverted, start, Width::W8)?;
        let window = c.not(window)?;
        let constant = c.constant_u64(Width::W8, value)?;
        Ok(c.eq(window, constant)?)
    };
    let low = observation(0, 37)?;
    let high = observation(4, 2)?;
    let control = c.and(low, high)?;
    for (label, query) in [("full", control), ("planned", both)] {
        let mut sample = Incremental::new(100_000);
        let Answer::Sat(model) = sample.solve(c, &[query], Limits::conflicts(100))? else {
            panic!("missing witness for {label}");
        };
        assert!(
            c.eval(&[both, control], model.as_slice())?
                .iter()
                .all(BitVec::is_ones)
        );
        let ns = median_ns(3, 5, || {
            let mut inc = Incremental::new(100_000);
            let answer = inc.solve(c, &[query], Limits::conflicts(100)).unwrap();
            assert!(matches!(black_box(answer), Answer::Sat(_)));
        });
        println!(
            "joint timing {} {label} nodes={} median_ns={ns}",
            c.width(product)?.bits(),
            sample.nodes()
        );
    }
    Ok(())
}

pub fn products() -> crate::Result {
    let verify = std::env::args().any(|a| a == "--verify-stock");
    let time = std::env::args().any(|a| a == "--time-products");
    for w in [16, 32, 64, 128, 512] {
        let mut c = Context::new();
        let width = Width::new(w)?;
        let x = c.symbol("x", width)?;
        let y = c.symbol("y", width)?;
        let product = c.mul(x, y)?;
        let byte = c.extract(product, 0, Width::W8)?;
        let high = c.extract(product, 4, Width::W8)?;
        for (label, expr, value) in [
            ("zero", product, 0),
            ("low", byte, 37),
            ("offset", high, 37),
        ] {
            let k = c.constant_u64(c.width(expr)?, value)?;
            let p = c.eq(expr, k)?;
            let mut inc = Incremental::new(100_000);
            let answer = inc.solve(&mut c, &[p], Limits::conflicts(100))?;
            if verify {
                let bits = usize::from(w);
                let ceiling = if expr == product {
                    5 * bits + 1
                } else {
                    2 * bits + 1024
                };
                assert!(inc.nodes() <= ceiling, "{label} at {w} bits");
                assert!(matches!(answer, Answer::Sat(_)), "{label} at {w} bits");
            }
            let result = match answer {
                Answer::Sat(model) => {
                    assert_eq!(c.eval(&[expr], model.as_slice())?[0].to_u64(), Some(value));
                    "Sat".to_string()
                }
                other => format!("{other:?}"),
            };
            println!("product {w} {label} nodes={} {result}", inc.nodes());
        }
        // The same two observations should fit whether the circuit planner
        // sees a shared product or two individually requested predicates.
        let value = c.constant_u64(Width::W8, 37)?;
        let shifted = c.constant_u64(Width::W8, 2)?;
        let p = c.eq(byte, value)?;
        let q = c.eq(high, shifted)?;
        let both = c.and(p, q)?;
        if time && matches!(w, 64 | 128) {
            time_joined(&mut c, product, both)?;
        }
        for (label, predicates) in [("joined", &[both][..]), ("separate", &[p, q][..])] {
            let mut inc = Incremental::new(100_000);
            let answer = inc.solve(&mut c, predicates, Limits::conflicts(100))?;
            if verify {
                assert!(matches!(answer, Answer::Sat(_)));
                assert!(inc.nodes() <= 2 * usize::from(w) + 1024);
            }
            let result = match answer {
                Answer::Sat(model) => {
                    assert!(c.eval(&[both], model.as_slice())?[0].is_ones());
                    "Sat".to_string()
                }
                other => format!("{other:?}"),
            };
            println!("product {w} {label} nodes={} {result}", inc.nodes());
        }
    }
    Ok(())
}
pub fn run() -> crate::Result {
    let verify = std::env::args().any(|a| a == "--verify-stock");
    bundle(verify);
    products()?;
    let r = Arc::new(Registry::builder().register(True)?.build());
    let id = r.id("probe.true").unwrap();
    let mut cx = Context::with_registry(ContextConfig::default(), r);
    let mut inc = Incremental::new(10_000_000);
    let mut prev = inc.nodes();
    let mut total_symbols = 0;
    for i in 0..=64 {
        let x = cx.symbol(format!("x{i}").as_str(), Width::W64)?;
        let pred = cx.ext(id, &[x])?[0];
        if i == 0 {
            let mut small = Incremental::new(65);
            let ans = small.solve(&mut cx, &[pred], Limits::conflicts(10000))?;
            if verify {
                assert!(matches!(
                    ans,
                    Answer::Unknown(Unknown::TooLarge { nodes: 65 })
                ));
            }
            println!("max_nodes=65, nodes={}, ans={:?}", small.nodes(), ans);
        }
        if i == 64 {
            inc = inc.with_question_nodes(64)
        }
        let ans = inc.solve(&mut cx, &[pred], Limits::conflicts(10000))?;
        if let Answer::Sat(model) = &ans {
            total_symbols += model.len();
            assert!(cx.eval(&[pred], model.as_slice())?[0].is_ones());
        }
        let n = inc.nodes();
        if verify {
            if i == 64 {
                assert_eq!(n - prev, 64);
                assert!(matches!(ans, Answer::Unknown(Unknown::TooLarge { .. })));
            } else {
                assert!(matches!(ans, Answer::Sat(_)));
                if i >= 4 {
                    assert_eq!(n - prev, 65);
                }
            }
        }
        if i == 0 || (i + 1usize).is_power_of_two() || i == 64 {
            let status = match &ans {
                Answer::Sat(_) => "Sat".to_string(),
                Answer::Unsat(_) => "Unsat".to_string(),
                other => format!("{other:?}"),
            };
            println!(
                "{} calls, {} nodes, last {} gates, {status}",
                i + 1,
                n,
                n - prev
            );
        }
        prev = n;
    }
    println!("incremental output model entries {total_symbols}");
    if verify {
        assert_eq!(total_symbols, 64);
    }
    Ok(())
}
