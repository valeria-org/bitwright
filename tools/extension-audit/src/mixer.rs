use bitwright::prove::{self, mixer};
use bitwright::{Assumptions, BitVec, CmpOp, Context, ContextConfig, SymbolKey, Width};
use std::sync::Arc;
use std::time::Instant;

fn implication(mut cx: Context) -> crate::Result {
    let w = Width::W64;
    let x = cx.symbol("x", w)?;
    let a = mixer::mk_round(&mut cx, x, 3)?;
    let b = mixer::mk_round(&mut cx, x, 5)?;
    let t = cx.xor(a, b)?;
    let x0 = 0x7890def00a3456;
    let val = mixer::eval_round(x0, 3) ^ mixer::eval_round(x0, 5);
    let wanted = cx.constant_u64(w, val)?;
    let goal = cx.cmp(CmpOp::Ne, t, wanted)?;
    let mask = cx.constant_u64(w, 255)?;
    let observed = cx.and(t, mask)?;
    let env = [(SymbolKey::from("x"), BitVec::wrapping_from_u64(w, x0))];
    for outside in [256, 0] {
        let rhs = cx.constant_u64(w, (val & 255) | outside)?;
        let ne = cx.cmp(CmpOp::Ne, observed, rhs)?;
        let mut assumptions = Assumptions::new();
        assumptions.assume_true(&mut cx, ne)?;
        let simp = mixer::simplify_predicate(&mut cx, goal, Some(&assumptions), 0)?;
        let vals = cx.eval(&[ne, goal, simp], &env[..])?;
        println!(
            "{}  x={x0:#x}  target={val:#x}  [assumption,goal,simplified] {vals:?}",
            cx.display(ne)
        );
        for strict in [false, true] {
            let cfg = prove::Config::default().with_strict(strict);
            println!(
                "strict={strict}  {:?}",
                prove::valid_under(&mut cx, goal, Some(&assumptions), &cfg)?
            );
        }
    }
    Ok(())
}

fn sharing(mut cx: Context) -> crate::Result {
    let w = Width::W64;
    let x = cx.symbol("x", w)?;
    let a = cx.symbol("a", w)?;
    let b = cx.symbol("b", w)?;
    let mut v = mixer::mk_round(&mut cx, x, 3)?;
    let z = cx.zero(w)?;
    for level in 1..=18 {
        let left = cx.or(v, a)?;
        let right = cx.or(v, b)?;
        v = cx.or(left, right)?;
        if !matches!(level, 8 | 12 | 14 | 16 | 18) {
            continue;
        }
        let p = cx.eq(v, z)?;
        let mut times = [0; 3];
        let mut n = 0;
        for t in &mut times {
            let start = Instant::now();
            let systems = mixer::extract_systems(&cx, p, None)?;
            *t = start.elapsed().as_micros();
            n = systems[0].equations().len();
        }
        times.sort_unstable();
        println!(
            "{level} levels, {} nodes, {n} equations, {} us",
            cx.post_order(&[p])?.len(),
            times[1]
        );
    }
    Ok(())
}

pub fn run() -> crate::Result {
    let context = || Context::with_registry(ContextConfig::default(), Arc::new(mixer::registry()));
    implication(context())?;
    implication(Context::new())?;
    sharing(context())?;
    // The optional cases deliberately exercise a known panic on the audited revision.
    if std::env::args().any(|a| a == "--gf2") {
        use mixer::{Equation, System};
        for (n, overlap) in [(128, false), (129, false), (127, true)] {
            let mut rows = vec![Equation::new((1..=n).collect::<Vec<u64>>(), 0)];
            if overlap {
                rows.push(Equation::new(vec![127, 128], 0));
            }
            let sys = System::new(rows);
            let ok = std::panic::catch_unwind(|| sys.reduce_gf2()).is_ok();
            println!("first row {n}, overlapping row {overlap}, completed {ok}");
        }
    }
    Ok(())
}
