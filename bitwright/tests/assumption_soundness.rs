//! What the engine and the prover answer under assumptions, against values that satisfy them.

#![cfg(all(feature = "prove", feature = "mba"))]

use bitwright::engine::{Engine, Run, Strategy};
use bitwright::prove::{Config, Outcome, valid_under};
use bitwright::{
    Assumptions, BinOp, BitVec, CmpOp, Context, Error, Expr, FnEnv, KnownBits, SymbolKey, UnOp,
    Width,
};

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        (self.next() >> 8) % n
    }
}

fn at<const N: usize>(
    values: [(&'static str, u64); N],
) -> impl Fn(&SymbolKey, Width) -> Option<BitVec> {
    move |s, w| {
        let (_, v) = values.iter().find(|(n, _)| *s == SymbolKey::from(*n))?;
        Some(BitVec::wrapping_from_u64(w, *v))
    }
}

/// Issue 64: given `x == 0`, `select(x != 0, x, y)` is `y`, so nothing bounds it. Its
/// difference from `x` reduces to the symbol `y` alone, which the constant sweep took for
/// zero where `y` had more bits than are enumerated.
#[test]
fn a_symbol_left_by_the_assumptions_is_no_constant() -> Result<(), Error> {
    let engine = Engine::builder()
        .builtin()
        .strategy(Strategy::deobfuscate())
        .build()
        .unwrap();
    for bits in [8, 16, 17, 32, 64] {
        let w = Width::new(bits).unwrap();
        let mut cx = Context::new();
        let (x, y, zero) = (cx.symbol("x", w)?, cx.symbol("y", w)?, cx.zero(w)?);
        let (is, not) = (cx.eq(x, zero)?, cx.ne(x, zero)?);
        let mut given = Assumptions::new();
        given.assume_true(&mut cx, is)?;
        let s = cx.select(not, x, y)?;
        let run = Run::default().with_assumptions(&given);
        assert_eq!(engine.run(&mut cx, &[s], run)?.roots[0].expr, y, "{bits}");

        let k = cx.constant(&BitVec::wrapping_from_u64(w, 0x1c69f))?;
        let sum = cx.add(s, x)?;
        let never = cx.ne(sum, k)?;
        let out = valid_under(&mut cx, never, Some(&given), &Config::default())?;
        assert!(matches!(out, Outcome::Refuted(_)), "{bits}: {out:?}");
    }
    Ok(())
}

/// A symbol declared after the assumptions were made has them propagated again, with other
/// work than before.
#[test]
fn a_late_declaration_only_adds_to_the_assumptions() -> Result<(), Error> {
    let w = Width::W8;
    let mut cx = Context::new();
    let mut e = cx.symbol("q", w)?;
    let (q, d) = (e, cx.symbol("d", w)?);
    for i in 0..18 {
        let k = cx.constant_u64(w, 2 * i + 65)?;
        e = cx.mul(e, k)?;
        e = cx.add(e, d)?;
        e = cx.xor(e, q)?;
    }
    let [x, y, z] = ["x", "y", "z"].map(|n| cx.symbol(n, w).unwrap());
    let [three, five, nine] = [3, 5, 9].map(|v| cx.constant_u64(w, v).unwrap());
    let mut given = Assumptions::new();
    for c in [cx.ne(e, nine)?, cx.eq(x, three)?] {
        given.assume_true(&mut cx, c)?;
    }
    let high = BitVec::wrapping_from_u64(w, 0x80);
    cx.declare_known(d, KnownBits::new(high, BitVec::zero(w)).unwrap())?;
    // `v` with `o` added and taken away again.
    let hidden = |cx: &mut Context, v: Expr, o: Expr| -> Result<Expr, Error> {
        let mut e = v;
        for _ in 0..3 {
            let (both, either) = (cx.and(e, o)?, cx.or(e, o)?);
            let sum = cx.add(both, either)?;
            e = cx.sub(sum, o)?;
        }
        Ok(e)
    };
    let (hy, hz) = (hidden(&mut cx, y, z)?, hidden(&mut cx, z, y)?);
    let (u1, u2, u3) = (cx.ult(x, five)?, cx.eq(hy, three)?, cx.eq(hz, five)?);
    let two = cx.and(u1, u2)?;
    let all = cx.and(two, u3)?;
    let claim = cx.not(all)?;
    for early in [true, false] {
        let mut cfg = Config::default();
        if !early {
            cfg = cfg
                .with_early_enumeration_bits(0)
                .with_enumeration_work(0)
                .with_samples(0);
        }
        let out = valid_under(&mut cx, claim, Some(&given), &cfg)?;
        assert!(matches!(out, Outcome::Refuted(_)), "{out:?}");
    }
    Ok(())
}

const CASES: u32 = 4_000;

/// Random expressions of three wide symbols under one or two assumptions: a proof holds, and
/// a simplified expression keeps its value, wherever the assumptions do.
#[test]
fn proofs_and_results_hold_wherever_the_assumptions_do() -> Result<(), Error> {
    let engine = Engine::builder()
        .builtin()
        .strategy(Strategy::deobfuscate())
        .build()
        .unwrap();
    let names = ["x", "y", "z"];
    let mut rng = Rng(0x64_2026_1224);
    let (mut proved, mut points) = (0, 0);
    for case in 0..CASES {
        let w = Width::new([17, 24, 32, 64][rng.below(4) as usize]).unwrap();
        let mut cx = Context::new();
        let syms: Vec<Expr> = names
            .iter()
            .map(|n| cx.symbol(*n, w))
            .collect::<Result<_, _>>()?;
        // Each assumption ties or bounds one symbol; a point meeting all is built from them.
        let mut given = Assumptions::new();
        let (small, other) = (rng.below(4), 1 + rng.below(2) as usize);
        let k = cx.constant(&BitVec::wrapping_from_u64(w, small))?;
        let first = match rng.below(3) {
            0 => cx.cmp(CmpOp::Eq, syms[0], k)?,
            1 => cx.cmp(CmpOp::Ule, syms[0], k)?,
            _ => cx.cmp(CmpOp::Eq, syms[0], syms[other])?,
        };
        given.assume_true(&mut cx, first)?;
        let mut terms = syms.clone();
        terms.push(k);
        for _ in 0..3 + rng.below(6) {
            let pick = |rng: &mut Rng, n: usize| rng.below(n as u64) as usize;
            let (a, b) = (
                terms[pick(&mut rng, terms.len())],
                terms[pick(&mut rng, terms.len())],
            );
            let e = match rng.below(9) {
                0 => cx.add(a, b)?,
                1 => cx.bin(BinOp::Sub, a, b)?,
                2 => cx.bin(BinOp::And, a, b)?,
                3 => cx.bin(BinOp::Xor, a, b)?,
                4 => cx.bin(BinOp::Mul, a, b)?,
                5 => cx.un(UnOp::Not, a)?,
                6 => cx.constant(&BitVec::wrapping_from_u64(w, rng.below(5)))?,
                op => {
                    // Often a condition the assumptions decide, which leaves one side.
                    let (l, r) = match rng.below(3) {
                        0 => (a, b),
                        1 => (syms[0], k),
                        _ => (syms[0], syms[other]),
                    };
                    let c = cx.cmp(if op == 7 { CmpOp::Ne } else { CmpOp::Ult }, l, r)?;
                    cx.select(c, a, b)?
                }
            };
            terms.push(e);
        }
        if rng.below(2) == 0 {
            // A value chosen by a decided condition, beside the symbol the condition reads.
            let (l, r) = (terms[rng.below(4) as usize], terms[rng.below(4) as usize]);
            let c = cx.cmp(CmpOp::Ne, syms[0], [k, syms[other]][rng.below(2) as usize])?;
            let chosen = cx.select(c, l, r)?;
            let op = [BinOp::Add, BinOp::Sub, BinOp::Xor][rng.below(3) as usize];
            terms.push(cx.bin(op, chosen, syms[0])?);
        }
        let (e, f) = (terms[terms.len() - 1], terms[terms.len() - 2]);
        let target = match rng.below(3) {
            0 => f,
            _ => cx.constant(&BitVec::wrapping_from_u64(w, rng.next()))?,
        };
        let claim = cx.ne(e, target)?;
        let run = Run::default().with_assumptions(&given);
        let simple = engine.run(&mut cx, &[e], run)?.roots[0].expr;
        let cfg = Config::default().with_max_conflicts(2_000);
        let valid = matches!(
            valid_under(&mut cx, claim, Some(&given), &cfg)?,
            Outcome::Proved(_)
        );
        proved += u32::from(valid);
        let goal = cx.eval(&[target], &FnEnv(at([("x", 0), ("y", 0), ("z", 0)])))?[0]
            .to_u64()
            .unwrap();
        for _ in 0..64 {
            let mut v = [0u64; 3];
            for x in &mut v {
                *x = match rng.below(4) {
                    0 => rng.below(4),
                    // Values that make a sum or a difference meet the constant.
                    1 => goal.wrapping_add(rng.below(3)).wrapping_sub(1),
                    2 => u64::MAX - rng.below(3),
                    _ => rng.next(),
                };
            }
            v[0] = match rng.below(3) {
                0 => small,
                1 => rng.below(small + 1),
                _ => v[other],
            };
            let env = FnEnv(at([("x", v[0]), ("y", v[1]), ("z", v[2])]));
            let got = cx.eval(&[first, e, simple, claim], &env)?;
            if got[0].is_zero() {
                continue;
            }
            points += 1;
            assert_eq!(got[1], got[2], "case {case} at {v:x?}: {}", cx.display(e));
            assert!(
                !valid || !got[3].is_zero(),
                "case {case} at {v:x?}: {}",
                cx.display(claim)
            );
        }
    }
    assert!(
        proved > 50 && points > 20_000,
        "{proved} proofs, {points} points"
    );
    Ok(())
}
