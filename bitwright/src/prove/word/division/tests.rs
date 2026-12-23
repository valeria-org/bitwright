use super::*;
use crate::prove::{Config, word};
use crate::{BinOp, BitVec, CmpOp, FnEnv, SymbolKey, UnOp, Width};

/// Use the same input words across quotient, remainder, mask and
/// comparison identities. This also lets us cross their operands to
/// generate near misses. Some claims cease to be true at one bit.
fn terms(cx: &mut Context, width: u16) -> Vec<(u32, u32)> {
    let w = Width::new(width).unwrap();
    let x = cx.symbol(0u64, w).unwrap().index();
    let y = cx.symbol(1u64, w).unwrap().index();
    macro_rules! op {
        ($name:ident,$a:expr,$b:expr) => {{
            let (i, j) = ($a, $b);
            cx.c_bin(BinOp::$name, i, j).unwrap()
        }};
    }
    macro_rules! relation {
        ($name:ident,$a:expr,$b:expr) => {{
            let (i, j) = ($a, $b);
            cx.c_cmp(CmpOp::$name, i, j).unwrap()
        }};
    }
    let z = cx.mk_const(&BitVec::zero(w)).unwrap();
    let nx = cx.c_un(UnOp::Not, x).unwrap();
    let ny = cx.c_un(UnOp::Not, y).unwrap();
    let neg = cx.c_un(UnOp::Neg, x).unwrap();
    let q = op!(UDiv, x, y);
    let r = op!(URem, x, y);
    let p = op!(Mul, y, q);
    let np = cx.c_un(UnOp::Not, p).unwrap();
    let nr = cx.c_un(UnOp::Not, r).unwrap();
    let xx = op!(Mul, x, x);
    let xy = op!(Mul, x, y);
    let m = op!(And, x, y);
    let ym = op!(UDiv, z, y);
    let xm = op!(UDiv, z, x);
    let mx = op!(URem, m, x);
    let d = op!(Add, x, x);
    let inc = op!(Add, x, y);
    let by = op!(And, x, ny);
    let end = op!(And, x, op!(URem, y, x));
    let qr = op!(UDiv, r, y);
    let nqr = cx.c_un(UnOp::Not, qr).unwrap();
    let nq = cx.c_un(UnOp::Not, q).unwrap();
    vec![
        (op!(Sub, x, r), p),
        (op!(Add, nx, r), np),
        (op!(And, xx, ym), op!(Mul, x, op!(And, x, ym))),
        (op!(And, x, mx), mx),
        (op!(And, y, mx), mx),
        (op!(Mul, x, op!(URem, y, xm)), xy),
        (op!(UDiv, op!(And, x, inc), x), op!(UDiv, by, x)),
        (op!(UDiv, xx, ym), nqr),
        (op!(UDiv, nx, d), op!(UDiv, neg, d)),
        (op!(UDiv, op!(URem, m, y), x), op!(UDiv, op!(And, y, r), x)),
        (op!(UDiv, op!(URem, x, m), x), op!(UDiv, by, x)),
        (op!(UDiv, x, op!(Mul, y, op!(UDiv, x, x))), q),
        (op!(URem, nr, y), op!(URem, nx, y)),
        (op!(URem, r, q), op!(URem, x, q)),
        (relation!(Ule, xx, q), relation!(Ule, y, op!(UDiv, x, xx))),
        (relation!(Ult, op!(UDiv, x, xy), y), relation!(Ult, q, xy)),
        (
            relation!(Ule, op!(URem, d, y), y),
            relation!(Eq, x, op!(Mul, x, op!(UDiv, y, y))),
        ),
        (relation!(Ule, y, mx), relation!(Eq, y, end)),
        (relation!(Ult, mx, y), relation!(Ne, y, end)),
        (relation!(Ult, op!(UDiv, x, nx), y), relation!(Ult, x, nq)),
        (relation!(Ult, x, op!(UDiv, x, xx)), relation!(Eq, z, xx)),
    ]
}

#[test]
fn recognized_claims_and_mutations_agree_with_every_small_input() {
    for bits in 1..=4 {
        let mut cx = Context::new();
        let problems = terms(&mut cx, bits);
        let mut resolved = vec![];
        let mut misses = 0;
        for &(lhs, _) in &problems {
            for &(_, rhs) in &problems {
                if cx.wid(lhs) != cx.wid(rhs) || lhs == rhs {
                    continue;
                }
                let eq = cx.c_cmp(CmpOp::Eq, lhs, rhs).unwrap();
                let ne = cx.c_cmp(CmpOp::Ne, lhs, rhs).unwrap();
                let mut ids = vec![eq, ne];
                if cx.wid(lhs) == 1 {
                    ids.push(cx.c_bin(BinOp::Xor, lhs, rhs).unwrap());
                }
                for id in ids {
                    let mut a = Allowance::new(Budget::default());
                    match constant(&cx, id, &mut a) {
                        Some(value) => resolved.push((id, value)),
                        None => misses += 1,
                    }
                }
            }
        }
        assert!(misses > 100);
        assert!(resolved.len() >= if bits == 1 { 4 } else { 40 });
        let ids = resolved.iter().map(|p| p.0).collect::<Vec<_>>();
        for x in 0..1u64 << bits {
            for y in 0..1u64 << bits {
                let env = FnEnv(|key: &SymbolKey, w: Width| {
                    let v = match key {
                        SymbolKey::U64(0) => x,
                        SymbolKey::U64(1) => y,
                        _ => unreachable!(),
                    };
                    Some(BitVec::wrapping_from_u64(w, v))
                });
                let answers = cx.eval_ids(&ids, &env).unwrap();
                for ((&q, (_, expected)), value) in ids.iter().zip(&resolved).zip(answers) {
                    assert_eq!(
                        !value.is_zero(),
                        *expected,
                        "{bits} bits, ({x},{y}), node {q}"
                    );
                }
            }
        }
    }
}

#[test]
fn full_width_claims_work_with_a_fixed_budget_and_no_allocated_terms() {
    for bits in [2, 3, 7, 32, 63, 128, 255, Width::MAX_BITS] {
        let mut cx = Context::new();
        for (i, (a, b)) in terms(&mut cx, bits).into_iter().enumerate() {
            let id = cx.c_cmp(CmpOp::Ne, b, a).unwrap();
            let original = cx.len();
            let mut budget = Allowance::new(Budget::ZERO.with_pass_work(256));
            assert_eq!(
                constant(&cx, id, &mut budget),
                Some(false),
                "pair {i} at {bits} bits"
            );
            assert_eq!(budget.remaining(), Budget::ZERO);
            let mut full = Allowance::new(Budget::default());
            assert_eq!(
                word::constant(&mut cx, id, &Config::default(), &mut full, None).unwrap(),
                Some(false)
            );
            assert_eq!(full.spent(), Budget::ZERO.with_pass_work(256));
            assert_eq!(cx.len(), original);
        }
    }
}

#[test]
fn skip_large_terms_disabled_trials_and_short_budgets() {
    let mut cx = Context::new();
    let (a, b) = terms(&mut cx, 512)[0];
    let id = cx.c_cmp(CmpOp::Ne, a, b).unwrap();
    let cfg = Config::default();
    for config in [cfg.with_simplify(false), cfg.with_certificate(true)] {
        let mut full = Allowance::new(Budget::default());
        assert_eq!(
            word::constant(&mut cx, id, &config, &mut full, None).unwrap(),
            None
        );
        assert_eq!(full.spent(), Budget::ZERO);
    }
    let mut short = Allowance::new(Budget::default().with_pass_work(255));
    assert_eq!(constant(&cx, id, &mut short), None);
    assert_eq!(short.spent(), Budget::ZERO);
    let mut term = a;
    for _ in 0..8 {
        term = cx.c_bin(BinOp::Mul, term, term).unwrap();
    }
    let big = cx.c_cmp(CmpOp::Eq, term, b).unwrap();
    assert!(cx.meta[big as usize].tree > 32);
    let mut full = Allowance::new(Budget::default());
    assert_eq!(constant(&cx, big, &mut full), None);
    assert_eq!(full.spent(), Budget::ZERO);
}
