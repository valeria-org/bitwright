use super::*;
use crate::testutil::Rng;

const KINDS: [Kind; 2] = [Kind::Product, Kind::Division];

fn word(w: usize, v: u64) -> BitVec {
    BitVec::wrapping_from_u64(width(w), v)
}

/// The operation's outputs, from [`BitVec`] arithmetic alone.
fn outputs(kind: Kind, a: &BitVec, b: &BitVec) -> (BitVec, BitVec) {
    let of = |op| BitVec::apply_bin(op, a, b).unwrap();
    match kind {
        Kind::Product => (of(BinOp::Mul), BitVec::zero(a.width())),
        Kind::Division => (of(BinOp::UDiv), of(BinOp::URem)),
    }
}

/// Every fact at width `w` with every parameter (the values are those of the operands, so a
/// fact about a region is tried at each of its corners).
fn all_facts(kind: Kind, w: usize) -> Vec<Fact> {
    let mut facts = Vec::new();
    if kind == Kind::Division {
        facts.extend([Fact::ZeroDivisor, Fact::Remainder, Fact::Below]);
        facts.extend((0..w).map(Fact::PowerDivisor));
    }
    facts.push(Fact::Zeros);
    for k in 0..=2 * w {
        facts.extend([Fact::LowestSet(k), Fact::Clear(k), Fact::ShortFactors(k)]);
    }
    facts.extend((0..=w).map(Fact::ShortProduct));
    facts.extend((1..=w).map(Fact::Low));
    for swapped in [false, true] {
        for by in 0..=w {
            for upper in [false, true] {
                facts.push(Fact::Shifted { swapped, by, upper });
            }
        }
        for v in 0..1 << w {
            for bits in 1..=w {
                facts.push(Fact::Multiple {
                    swapped,
                    value: word(w, v),
                    bits,
                });
            }
        }
    }
    for x in 0..1 << w {
        for y in 0..1 << w {
            let (x, y) = (word(w, x), word(w, y));
            for upper in [false, true] {
                facts.push(Fact::Corner { x, y, upper });
            }
        }
    }
    facts
}

/// The bits of an operand: inputs, or some of them constant or literals of another.
fn operand(g: &mut Aig, rng: &mut Rng, w: usize, plain: bool, shared: &[L]) -> Bits {
    (0..w)
        .map(|_| match rng.below(if plain { 1 } else { 6 }) {
            1 => FALSE,
            2 => TRUE,
            3 if !shared.is_empty() => {
                shared[rng.below(shared.len() as u64) as usize] ^ rng.below(2) as L
            }
            _ => g.input(),
        })
        .collect()
}

/// The value of a word whose inputs are the bits of `assignment`, in the order created.
fn value(g: &Aig, bits: &[L], assignment: &[bool]) -> BitVec {
    let vals = evaluate(g, assignment);
    read(&vals, bits)
}

fn evaluate(g: &Aig, assignment: &[bool]) -> Vec<bool> {
    g.eval_all(|n| assignment.get(n as usize).copied().unwrap_or(false))
}

fn read(vals: &[bool], bits: &[L]) -> BitVec {
    let mut limbs = [0u64; 8];
    for (i, &l) in bits.iter().enumerate() {
        limbs[i / 64] |= u64::from(Aig::value(vals, l)) << (i % 64);
    }
    BitVec::wrapping_from_limbs(width(bits.len()), &limbs)
}

/// An operation over inputs, the outputs being free inputs as well.
struct Case {
    g: Aig,
    kind: Kind,
    a: Bits,
    b: Bits,
    out: Bits,
    rem: Bits,
    /// The inputs of the operands (those after them are the outputs').
    free: usize,
}

impl Case {
    fn new(rng: &mut Rng, kind: Kind, w: usize, plain: bool) -> Case {
        let mut g = Aig::new();
        let a = operand(&mut g, rng, w, plain, &[]);
        let b = operand(&mut g, rng, w, plain, &a.clone());
        let free = g.len() - 1;
        let out = (0..w).map(|_| g.input()).collect();
        let rem = match kind {
            Kind::Product => Vec::new(),
            Kind::Division => (0..w).map(|_| g.input()).collect(),
        };
        Case {
            g,
            kind,
            a,
            b,
            out,
            rem,
            free,
        }
    }

    /// The operand inputs, followed by the outputs they give.
    fn truth(&self, inputs: &[bool]) -> Vec<bool> {
        let (a, b) = (
            value(&self.g, &self.a, inputs),
            value(&self.g, &self.b, inputs),
        );
        let (out, rem) = outputs(self.kind, &a, &b);
        let mut all = inputs.to_vec();
        all.extend(
            self.out
                .iter()
                .enumerate()
                .map(|(i, _)| out.bit(i as u16) == Some(true)),
        );
        all.extend(
            self.rem
                .iter()
                .enumerate()
                .map(|(i, _)| rem.bit(i as u16) == Some(true)),
        );
        all
    }
}

/// Checks literals under many assignments at once.
fn hold(g: &Aig, lits: &[L], assignments: &[Vec<bool>], what: &dyn Fn(usize) -> String) {
    for chunk in assignments.chunks(64) {
        let words = g.eval_words(|n| {
            chunk.iter().enumerate().fold(0, |w, (k, a)| {
                w | u64::from(a.get(n as usize) == Some(&true)) << k
            })
        });
        let all = if chunk.len() == 64 {
            u64::MAX
        } else {
            (1 << chunk.len()) - 1
        };
        for (i, &l) in lits.iter().enumerate() {
            assert_eq!(Aig::word(&words, l) & all, all, "{}", what(i));
        }
    }
}

fn bools(v: u64, n: usize) -> Vec<bool> {
    (0..n).map(|i| v >> i & 1 == 1).collect()
}

/// Every fact, with every parameter, for all operands of the smallest widths: with free
/// operands, and with constant bits in them and literals of one in the other.
#[test]
fn facts_hold_for_all_operands_of_small_widths() {
    let mut rng = Rng(1);
    for kind in KINDS {
        for w in 1..=4 {
            let facts = all_facts(kind, w);
            for round in 0..6 {
                let mut case = Case::new(&mut rng, kind, w, round == 0);
                let truths: Vec<_> = (0..1u64 << case.free)
                    .map(|v| case.truth(&bools(v, case.free)))
                    .collect();
                let mut lits = Vec::new();
                let mut from = Vec::new();
                let (a, b, out, rem) = (
                    case.a.clone(),
                    case.b.clone(),
                    case.out.clone(),
                    case.rem.clone(),
                );
                let op = Op {
                    kind,
                    a: &a,
                    b: &b,
                    out: &out,
                    rem: &rem,
                };
                let residues: Vec<Fact> = (0..8).map(|_| residue_fact(&mut rng, w)).collect();
                for fact in facts.iter().chain(&residues) {
                    fact.state(&mut case.g, &op, &mut lits);
                    from.resize(lits.len(), fact);
                }
                hold(&case.g, &lits, &truths, &|i| {
                    format!("{kind:?} {w} {:?}", from[i])
                });
            }
        }
    }
}

/// The residue fact the ladder makes for a random proposal with a wrong product.
fn residue_fact(rng: &mut Rng, w: usize) -> Fact {
    let v = Values {
        a: word(w, rng.next()),
        b: word(w, rng.next()),
        out: word(w, rng.next()),
        rem: word(w, 0),
    };
    Point::of(Kind::Product, &v).residues(rng.below(w as u64) as usize)
}

/// Values that make carries, borrows and boundaries likely, as well as plain random ones.
fn interesting(rng: &mut Rng, w: usize) -> BitVec {
    let width = width(w);
    let limbs: Vec<u64> = (0..8).map(|_| rng.next()).collect();
    let v = BitVec::wrapping_from_limbs(width, &limbs);
    let k = rng.below(w as u64 + 1) as u32;
    match rng.below(7) {
        0 => BitVec::zero(width),
        1 => low_mask(width, k),
        2 => bv_shl(&BitVec::one(width), k),
        3 => bv_and(&v, &low_mask(width, k)),
        4 => bv_shl(&v, k),
        5 => bv_or(&v, &low_mask(width, k)),
        _ => v,
    }
}

/// A proposal for the operands: the right outputs, changed a little or replaced.
fn wrong_outputs(rng: &mut Rng, kind: Kind, a: &BitVec, b: &BitVec) -> (BitVec, BitVec) {
    let (mut out, mut rem) = outputs(kind, a, b);
    let w = usize::from(a.width().bits());
    for v in [&mut out, &mut rem] {
        match rng.below(4) {
            0 => *v = interesting(rng, w),
            1 => {
                *v = bv_xor(
                    v,
                    &bv_shl(&BitVec::one(a.width()), rng.below(w as u64) as u32),
                )
            }
            _ => {}
        }
    }
    if kind == Kind::Product {
        rem = BitVec::zero(a.width());
    }
    (out, rem)
}

/// The facts chosen for wrong proposals of wide operations hold for other operands, near the
/// proposal's and far from them.
#[test]
fn chosen_facts_hold_for_wide_operands() {
    let mut rng = Rng(2);
    for w in [8, 13, 32, 53, 64, 65, 113, 128, 200, 256, 512] {
        for kind in KINDS {
            for round in 0..if w > 128 { 6 } else { 20 } {
                let mut case = Case::new(&mut rng, kind, w, round % 2 == 0);
                let inputs = |rng: &mut Rng, near: Option<&[bool]>| -> Vec<bool> {
                    let (a, b) = (interesting(rng, w), interesting(rng, w));
                    let bits = blast::konst(&a).into_iter().chain(blast::konst(&b));
                    let mut v: Vec<bool> = bits.take(case.free).map(|l| l == TRUE).collect();
                    if let Some(near) = near {
                        v.copy_from_slice(near);
                        for _ in 0..rng.below(3) {
                            if !v.is_empty() {
                                let i = rng.below(v.len() as u64) as usize;
                                v[i] ^= true;
                            }
                        }
                    }
                    v
                };
                let at = inputs(&mut rng, None);
                let mut others: Vec<_> = (0..32).map(|_| inputs(&mut rng, None)).collect();
                others.extend((0..32).map(|_| inputs(&mut rng, Some(&at))));
                let truths: Vec<_> = others.iter().map(|v| case.truth(v)).collect();
                let (a, b) = (value(&case.g, &case.a, &at), value(&case.g, &case.b, &at));
                let (out, rem) = wrong_outputs(&mut rng, kind, &a, &b);
                let v = Values { a, b, out, rem };
                let mut told = Told {
                    regions: if rng.chance(1, 4) { REGION_FACTS } else { 0 },
                    ..Told::default()
                };
                let (a, b, out, rem) = (
                    case.a.clone(),
                    case.b.clone(),
                    case.out.clone(),
                    case.rem.clone(),
                );
                let op = Op {
                    kind,
                    a: &a,
                    b: &b,
                    out: &out,
                    rem: &rem,
                };
                match refine(&mut case.g, &op, &v, &mut told) {
                    Step::Consistent => assert_eq!(outputs(kind, &v.a, &v.b), (v.out, v.rem)),
                    Step::Facts(lits) | Step::Exact(lits) => {
                        hold(&case.g, &lits, &truths, &|i| {
                            format!("{kind:?} {w} {v:?} {i}")
                        });
                    }
                }
            }
        }
    }
}

/// Whatever is proposed, each answer excludes it, and the operation is exact after the
/// documented number of answers. The proposals satisfy everything said before, as a search's
/// do.
#[test]
fn every_wrong_proposal_is_excluded_until_the_operation_is_exact() {
    let mut rng = Rng(3);
    for w in [1, 2, 5, 16, 33, 64, 128] {
        for kind in KINDS {
            for round in 0..4 {
                let mut case = Case::new(&mut rng, kind, w, round % 2 == 0);
                let mut told = Told::default();
                let mut said: Vec<L> = Vec::new();
                let mut answers = 0;
                let mut exact = false;
                for _ in 0..if w > 64 { 60 } else { 300 } {
                    let a = interesting(&mut rng, w);
                    let b = interesting(&mut rng, w);
                    let bits = blast::konst(&a).into_iter().chain(blast::konst(&b));
                    let at: Vec<bool> = bits.take(case.free).map(|l| l == TRUE).collect();
                    let (a, b) = (value(&case.g, &case.a, &at), value(&case.g, &case.b, &at));
                    let (out, rem) = wrong_outputs(&mut rng, kind, &a, &b);
                    let mut all = at.clone();
                    all.extend(blast::konst(&out).iter().map(|&l| l == TRUE));
                    if kind == Kind::Division {
                        all.extend(blast::konst(&rem).iter().map(|&l| l == TRUE));
                    }
                    let vals = evaluate(&case.g, &all);
                    if said.iter().any(|&l| !Aig::value(&vals, l)) {
                        continue;
                    }
                    let v = Values { a, b, out, rem };
                    let (a, b, out, rem) = (
                        case.a.clone(),
                        case.b.clone(),
                        case.out.clone(),
                        case.rem.clone(),
                    );
                    let op = Op {
                        kind,
                        a: &a,
                        b: &b,
                        out: &out,
                        rem: &rem,
                    };
                    let lits = match refine(&mut case.g, &op, &v, &mut told) {
                        Step::Consistent => {
                            assert_eq!(outputs(kind, &v.a, &v.b), (v.out, v.rem));
                            continue;
                        }
                        Step::Facts(lits) => lits,
                        Step::Exact(lits) => {
                            exact = true;
                            lits
                        }
                    };
                    answers += 1;
                    assert!(answers <= ROUNDS + 1);
                    let vals = evaluate(&case.g, &all);
                    assert!(
                        lits.iter().any(|&l| !Aig::value(&vals, l)),
                        "{kind:?} {v:?}"
                    );
                    said.extend(lits);
                    if exact {
                        break;
                    }
                }
            }
        }
    }
}

/// The exact circuit admits the operation's outputs and no others.
#[test]
fn the_exact_circuit_is_the_operation() {
    let mut rng = Rng(4);
    for kind in KINDS {
        for w in 1..=if kind == Kind::Product { 5 } else { 4 } {
            for round in 0..3 {
                let mut case = Case::new(&mut rng, kind, w, round == 0);
                let (a, b, out, rem) = (
                    case.a.clone(),
                    case.b.clone(),
                    case.out.clone(),
                    case.rem.clone(),
                );
                let op = Op {
                    kind,
                    a: &a,
                    b: &b,
                    out: &out,
                    rem: &rem,
                };
                let mut lits = Vec::new();
                exact(&mut case.g, &op, &mut lits);
                let all = case.g.and_all(&lits);
                let words = out.len() + rem.len();
                let mut assignments = Vec::new();
                let mut expected = Vec::new();
                for v in 0..1u64 << case.free {
                    let truth = case.truth(&bools(v, case.free));
                    for o in 0..1u64 << words {
                        let mut at = truth[..case.free].to_vec();
                        at.extend(bools(o, words));
                        expected.push(at == truth);
                        assignments.push(at);
                    }
                }
                for (at, expected) in assignments.chunks(64).zip(expected.chunks(64)) {
                    let vals = case.g.eval_words(|n| {
                        at.iter()
                            .enumerate()
                            .fold(0, |w, (k, a)| w | u64::from(a[n as usize]) << k)
                    });
                    let got = Aig::word(&vals, all);
                    for (k, &e) in expected.iter().enumerate() {
                        assert_eq!(got >> k & 1 == 1, e, "{kind:?} {w} {:?}", at[k]);
                    }
                }
            }
        }
    }
}

/// A refused construction leaves what the operation was told as it was.
#[test]
fn a_refused_construction_is_forgotten() {
    let mut rng = Rng(5);
    let mut case = Case::new(&mut rng, Kind::Product, 64, true);
    let (a, b, out) = (case.a.clone(), case.b.clone(), case.out.clone());
    let op = Op {
        kind: Kind::Product,
        a: &a,
        b: &b,
        out: &out,
        rem: &[],
    };
    let v = Values {
        a: word(64, 3),
        b: word(64, 5),
        out: word(64, 16),
        rem: word(64, 0),
    };
    let mut told = Told::default();
    let limit = case.g.len() + 5;
    assert!(
        case.g
            .bounded_gates(limit, |g| refine(g, &op, &v, &mut told))
            .is_none()
    );
    assert_eq!(told.rounds, 0);
    assert!(matches!(
        refine(&mut case.g, &op, &v, &mut told),
        Step::Facts(_)
    ));
    assert_eq!(told.rounds, 1);
}

/// Output bits reported constant are, for all operands with the constant bits given; and the
/// top of a product of zero-extended factors is found.
#[test]
fn fixed_bits_are_those_of_every_result() {
    let mut rng = Rng(6);
    for w in [1, 2, 3, 8, 64, 106, 128, 512] {
        for kind in KINDS {
            for _ in 0..20 {
                let case = Case::new(&mut rng, kind, w, false);
                let (out, rem) = fixed(kind, &case.a, &case.b);
                assert_eq!((out.len(), rem.len()), (case.out.len(), case.rem.len()));
                for _ in 0..20 {
                    let inputs: Vec<bool> = (0..case.free).map(|_| rng.chance(1, 2)).collect();
                    let truth = case.truth(&inputs);
                    let known = out.iter().chain(&rem).zip(&truth[case.free..]);
                    assert!(known.into_iter().all(|(k, &t)| k.is_none_or(|k| k == t)));
                }
            }
        }
    }
    let mut g = Aig::new();
    let mut half = || -> Bits {
        (0..64)
            .map(|i| if i < 24 { g.input() } else { FALSE })
            .collect()
    };
    let (a, b) = (half(), half());
    let (out, _) = fixed(Kind::Product, &a, &b);
    assert!(out[48..].iter().all(|&bit| bit == Some(false)));
    assert!(out[..48].iter().all(Option::is_none));
}
