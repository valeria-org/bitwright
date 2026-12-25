//! What [`related`] says of two records, on every operand.

use super::*;
use crate::testutil::Rng;

/// The value of `bits` where input `k` is bit `k` of `inputs`.
fn read(g: &Aig, inputs: u64, bits: &[L]) -> BitVec {
    let values = g.eval_words(|k| if inputs >> k & 1 == 1 { u64::MAX } else { 0 });
    let word =
        (bits.iter().enumerate()).fold(0, |word, (j, &l)| word | (Aig::word(&values, l) & 1) << j);
    BitVec::from_u64(Width::new(bits.len() as u16).unwrap(), word).unwrap()
}

/// `fact` read with the inputs at `inputs`.
fn holds(g: &Aig, inputs: u64, fact: L) -> bool {
    !read(g, inputs, &[fact]).is_zero()
}

/// The inputs with the outputs of both records, which are inputs in order after the first
/// `at`, set to `words`.
fn with_outputs(mut inputs: u64, mut at: usize, words: &[BitVec]) -> u64 {
    for w in words {
        inputs |= w.to_u64().unwrap() << at;
        at += w.width().bits() as usize;
    }
    inputs
}

/// Two records over the same few inputs, constants and complements among their operands, of
/// widths of their own: a relation between them excludes the candidate it was made for, and no
/// operands with their right results, zero divisors included.
#[test]
fn relations_hold_for_all_operands() {
    let mut rng = Rng(0x58_0011);
    let mut made = [0; 2];
    for _ in 0..150_000 {
        let mut g = Aig::new();
        let n = 1 + rng.below(6) as usize;
        let pool: Bits = (0..n).map(|_| g.input()).collect();
        let kind = [Kind::Product, Kind::Division][rng.below(2) as usize];
        let record = |g: &mut Aig, rng: &mut Rng| {
            let w = 1 + rng.below(5) as usize;
            let mut operand = || -> Bits {
                let mut bit = |_| match rng.below(8) {
                    0 | 1 => FALSE,
                    2 => TRUE,
                    3 => pool[rng.below(n as u64) as usize] ^ 1,
                    _ => pool[rng.below(n as u64) as usize],
                };
                (0..w).map(&mut bit).collect()
            };
            let (a, b) = (operand(), operand());
            let out = (0..w).map(|_| g.input()).collect();
            let rems = if kind == Kind::Division { w } else { 0 };
            let rem = (0..rems).map(|_| g.input()).collect();
            Record {
                kind,
                a,
                b,
                out,
                rem,
                told: Told::default(),
                exact: false,
            }
        };
        let (r, s) = (record(&mut g, &mut rng), record(&mut g, &mut rng));
        let results = |g: &Aig, at: u64| -> Vec<BitVec> {
            [&r, &s]
                .into_iter()
                .flat_map(|x| {
                    let (a, b) = (read(g, at, &x.a), read(g, at, &x.b));
                    let (out, rem) = right(kind, &a, &b);
                    core::iter::once(out).chain(rem)
                })
                .collect()
        };
        // Any operands, and any outputs.
        let at = rng.below(1 << n);
        let outputs = [&r.out, &r.rem, &s.out, &s.rem].map(Vec::len);
        let outputs = outputs.iter().sum::<usize>();
        let candidate = at | rng.below(1 << outputs) << n;
        let values = |g: &Aig, x: &Record| {
            let a = read(g, candidate, &x.a);
            Values {
                a,
                b: read(g, candidate, &x.b),
                out: read(g, candidate, &x.out),
                rem: if x.rem.is_empty() {
                    a
                } else {
                    read(g, candidate, &x.rem)
                },
            }
        };
        let (v, u) = (values(&g, &r), values(&g, &s));
        if key(kind, &v).is_none() || key(kind, &v) != key(kind, &u) {
            continue;
        }
        let Some(fact) = related(&mut g, (&r, &v), (&s, &u)) else {
            continue;
        };
        made[usize::from(kind == Kind::Division)] += 1;
        assert!(!holds(&g, candidate, fact), "{r:?} {s:?} at {candidate:b}");
        for at in 0..1 << n {
            let truth = with_outputs(at, n, &results(&g, at));
            assert!(holds(&g, truth, fact), "{r:?} {s:?} at {at:b}");
        }
    }
    assert!(made[0] > 1_000 && made[1] > 1_000, "{made:?}");
}
