//! Semantic classes ([`Phase::Classes`](crate::engine::Phase::Classes)): the nodes of a root's
//! DAG that compute one value, or one value up to a cheap relation, merged into one spelling
//! before the other passes read them.
//!
//! Every pass recognizes what it can solve by its form: the MBA lowering counts atoms, the
//! comparisons pass peels shared operands, a guard is a node it can substitute. Two spellings
//! of one value (a parity written with `popcnt` and as a xor of bits, `select(c, a, b)` and
//! `select(!c, b, a)`, a sum associated two ways, a flag computed twice by a lifter) are two
//! independent inputs to all of them, so each spelling a pass did not foresee is a miss. This
//! phase makes recognition independent of spelling: it reads each node's values at the
//! engine's signature points (`views::eval_sigs`), puts nodes whose values agree, or agree up
//! to a complement, a negation, a constant added or a constant xored, in one class, proves each
//! member against the smallest of its class (`views::prove_pair`'s word-level procedures, then a
//! bounded circuit equality), and rewrites the root with every proved member written as that
//! relation of its representative. Agreement at the points only nominates a pair; nothing is
//! merged unproved.

use super::{Fin, PassKind, Runner, Stop, views};
use crate::BitVec;
use crate::engine::budget::Counter;
use crate::engine::dispatch::bit;
use crate::engine::oracle::{EqualityCaps, EqualityVerdict};
use crate::expr::{Context, OpCode};
use crate::hash::{IdMap, combine};
use crate::ops::{BinOp, UnOp};

/// The members a class keeps as candidate representatives.
const BUCKET: usize = 4;

/// Circuit equalities asked in one call.
const CIRCUITS: u8 = 16;

/// The least pass work a circuit equality is given.
const MIN_CIRCUIT: u64 = 256;

/// The largest pair (tree nodes of both sides) asked as a circuit equality.
const MAX_CIRCUIT_TREE: u64 = 1 << 12;

/// How a member is written in terms of its representative.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum Rel {
    Same,
    Not,
    Neg,
    Add(BitVec),
    Xor(BitVec),
}

impl Rel {
    /// The nodes the relation adds to the representative.
    fn cost(&self) -> u32 {
        match self {
            Rel::Same => 0,
            Rel::Not | Rel::Neg => 1,
            Rel::Add(_) | Rel::Xor(_) => 2,
        }
    }
}

type Sig = [BitVec; views::LANES];

/// The class keys of a signature: one per relation, so that related nodes share a key.
fn keys(w: u16, v: &Sig) -> [(u8, u16, u64); 4] {
    let h = |vals: &mut dyn Iterator<Item = BitVec>| {
        vals.fold(u64::from(w), |h, x| {
            x.limbs().iter().fold(h, |h, &l| combine(h, l))
        })
    };
    let same = h(&mut v.iter().copied());
    let not = h(&mut v.iter().map(|x| BitVec::un_unchecked(UnOp::Not, x)));
    let neg = h(&mut v.iter().map(|x| BitVec::un_unchecked(UnOp::Neg, x)));
    let add = h(&mut v[1..]
        .iter()
        .map(|x| BitVec::bin_unchecked(BinOp::Sub, x, &v[0])));
    let xor = h(&mut v[1..]
        .iter()
        .map(|x| BitVec::bin_unchecked(BinOp::Xor, x, &v[0])));
    [
        (0, w, same.min(not)),
        (1, w, same.min(neg)),
        (2, w, add),
        (3, w, xor),
    ]
}

/// How `b`'s signature is `a`'s under a relation, if it is.
fn relation(a: &Sig, b: &Sig) -> Option<Rel> {
    if a == b {
        return Some(Rel::Same);
    }
    let all = |f: &dyn Fn(&BitVec) -> BitVec| a.iter().zip(b).all(|(x, y)| f(x) == *y);
    if all(&|x| BitVec::un_unchecked(UnOp::Not, x)) {
        return Some(Rel::Not);
    }
    if a[0].width().bits() == 1 {
        return None;
    }
    if all(&|x| BitVec::un_unchecked(UnOp::Neg, x)) {
        return Some(Rel::Neg);
    }
    let c = BitVec::bin_unchecked(BinOp::Sub, &b[0], &a[0]);
    if all(&|x| BitVec::bin_unchecked(BinOp::Add, x, &c)) {
        return Some(Rel::Add(c));
    }
    let c = BitVec::bin_unchecked(BinOp::Xor, &b[0], &a[0]);
    if all(&|x| BitVec::bin_unchecked(BinOp::Xor, x, &c)) {
        return Some(Rel::Xor(c));
    }
    None
}

/// `a` related to `b` by a bounded circuit equality of at most `cap` gates and propagations:
/// the general rung of the proof ladder, for whatever operators `views::prove_pair`'s
/// procedures do not read.
fn circuit(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    a: u32,
    b: u32,
    cap: u64,
    remaining: &mut u8,
) -> Result<bool, Stop> {
    let key = (a.min(b), a.max(b));
    if r.demanded.view_refuted.contains_key(&key) {
        return Ok(false);
    }
    let (ma, mb) = (cx.meta[a as usize], cx.meta[b as usize]);
    if (ma.ops | mb.ops) >= bit(OpCode::Ext1o0)
        || u64::from(ma.tree).saturating_add(u64::from(mb.tree)) > MAX_CIRCUIT_TREE
    {
        return Ok(false);
    }
    let left = r.meter.left_in(|b| b.pass_work);
    let cap = cap.min(left / 2).min(1 << 16);
    if *remaining == 0 || cap < MIN_CIRCUIT {
        return Ok(false);
    }
    *remaining -= 1;
    r.meter.deadline_now()?;
    let mut scratch = Context::new();
    let terms = scratch
        .import(cx, &[cx.handle(a), cx.handle(b)])
        .map_err(Stop::Error)?;
    let caps = EqualityCaps {
        samples: 0,
        max_nodes: cap as usize,
        max_propagations: cap,
    };
    let proof =
        crate::circuit_equality()(&mut scratch, terms[0], terms[1], &caps).map_err(Stop::Error)?;
    let cost = (proof.nodes as u64).saturating_add(proof.propagations);
    r.meter.charge(Counter::PassWork, cost.min(left))?;
    match proof.verdict {
        EqualityVerdict::Proved => {
            r.relations
                .record(a, b, BitVec::ones(cx.width_of(a)), Fin::FINAL);
            Ok(true)
        }
        EqualityVerdict::Refuted => {
            r.demanded.view_refuted.insert(key, ());
            Ok(false)
        }
        EqualityVerdict::Budget | EqualityVerdict::Unknown => Ok(false),
    }
}

/// `root` with the members of its semantic classes written as relations of their
/// representatives, where any is proved (see the module).
pub(crate) fn merge(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    root: u32,
) -> Result<Option<(u32, Fin)>, Stop> {
    if cx.is_const(root) || cx.meta[root as usize].ops >= bit(OpCode::Ext1o0) {
        return Ok(None);
    }
    // The phase spends at most an eighth of the call's pass work over all its rounds, and a
    // quarter of what is left when it runs, so the passes keep theirs: at a small fuel it
    // merges what is cheap to prove.
    let start = r.meter.left_in(|b| b.pass_work);
    let share = (r.meter.limit.pass_work / 8).saturating_sub(r.demanded.classes_work);
    let allow = share.min(start / 4);
    let order = cx.post_order_ids(&[root]);
    let scan = (2 + views::LANES as u64) * order.len() as u64;
    if scan > allow {
        return Ok(None);
    }
    r.meter.charge(Counter::PassWork, 2 * order.len() as u64)?;
    views::eval_sigs(r, cx, &order)?;
    let merged = merge_within(r, cx, root, &order, start, allow);
    let spent = start.saturating_sub(r.meter.left_in(|b| b.pass_work));
    r.demanded.classes_work = r.demanded.classes_work.saturating_add(spent);
    merged
}

impl Rel {
    /// `base` under the relation.
    fn apply(&self, cx: &mut Context, base: u32) -> Result<u32, crate::Error> {
        match self {
            Rel::Same => Ok(base),
            Rel::Not => cx.c_un(UnOp::Not, base),
            Rel::Neg => cx.c_un(UnOp::Neg, base),
            Rel::Add(c) => {
                let k = cx.mk_const(c)?;
                cx.c_bin(BinOp::Add, base, k)
            }
            Rel::Xor(c) => {
                let k = cx.mk_const(c)?;
                cx.c_bin(BinOp::Xor, base, k)
            }
        }
    }
}

/// The least tree size of a guard read by its values: a smaller one is no spelling to see
/// through.
const MIN_GUARD_TREE: u32 = 8;

/// The guards read by their values in one call.
const GUARDS: usize = 32;

/// The most input bits a guard's values are read at.
const GUARD_INPUTS: u8 = 20;

/// Evaluations of a guard's program per unit of pass work (a block evaluates 128 lanes an
/// instruction).
const GUARD_LANES: u64 = 64;

/// Guards read by what they compute: each 1-bit node of `order` (largest first) whose value
/// depends on at most [`GUARD_INPUTS`] bits of its inputs (the bits the demanded-bits analysis
/// says reach it) is evaluated at all of them; one that is constant, or true (or false) at a
/// single assignment, is written as that constant or as the equality of those bits with their
/// values there (`x & m == v`, one per input read), into `reps` where that is smaller. A
/// hash of a field compared with a constant, a subset sum of its bits, an MBA over it: the
/// same guard, whatever its spelling, is the same field equality.
fn guards(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    order: &[u32],
    start: u64,
    allow: u64,
    reps: &mut IdMap<u32, u32>,
) -> Result<(), Stop> {
    let mut guards: Vec<u32> = (order.iter().copied())
        .filter(|&g| {
            cx.wid(g) == 1
                && cx.node(g).op.arity() != 0
                && cx.meta[g as usize].tree >= MIN_GUARD_TREE
        })
        .collect();
    guards.sort_by(|&a, &b| {
        (cx.meta[b as usize].tree)
            .cmp(&cx.meta[a as usize].tree)
            .then_with(|| cx.order(a, b))
    });
    guards.truncate(GUARDS);
    // The nodes below a guard written as its form: nothing below it is read again.
    let mut covered: IdMap<u32, ()> = IdMap::default();
    for g in guards {
        let spent = start.saturating_sub(r.meter.left_in(|b| b.pass_work));
        if spent >= allow {
            break;
        }
        if covered.contains_key(&g) {
            continue;
        }
        let Some((_, read)) = super::demanded::demands(r, cx, g)? else {
            continue;
        };
        let mut by_key: Vec<(crate::SymbolKey, u64)> = Vec::new();
        for (&i, bits) in &read {
            if cx.node(i).op == OpCode::Sym
                && let Ok(Some(id)) = cx.symbol_id(cx.handle(i))
                && let Some(key) = cx.symbol_key(id)
                && let Some(m) = bits.to_u64()
            {
                by_key.push((key.clone(), m));
            }
        }
        let read_of = |k: &crate::SymbolKey| by_key.iter().find(|(key, _)| key == k).map(|p| p.1);
        let spent = start.saturating_sub(r.meter.left_in(|b| b.pass_work));
        let work = allow
            .saturating_sub(spent)
            .saturating_mul(GUARD_LANES)
            .min(1 << 28);
        let Some((truth, cost)) = crate::prove::guard_truth(cx, g, &read_of, GUARD_INPUTS, work)
        else {
            continue;
        };
        r.meter
            .charge(Counter::PassWork, cost.div_ceil(GUARD_LANES))?;
        let Some(truth) = truth else { continue };
        let form = r.build(cx, |cx| match &truth {
            crate::prove::GuardTruth::Constant(b) => cx.mk_const_u64(1, u64::from(*b)),
            crate::prove::GuardTruth::Point(holds, fields) => {
                let mut conj: Option<u32> = None;
                for (key, m, v) in fields {
                    let Some(sym) = cx.find_symbol(key) else {
                        return Err(crate::Error::Contract("a guard's symbol".into()));
                    };
                    let s = cx.id(sym)?;
                    let w = cx.wid(s);
                    let full = u64::MAX >> (64 - w);
                    let lhs = if *m == full {
                        s
                    } else {
                        let mask = cx.mk_const_u64(w, *m)?;
                        cx.c_bin(BinOp::And, s, mask)?
                    };
                    let val = cx.mk_const_u64(w, *v)?;
                    let eq = cx.c_cmp(crate::CmpOp::Eq, lhs, val)?;
                    conj = Some(match conj {
                        Some(c) => cx.c_bin(BinOp::And, c, eq)?,
                        None => eq,
                    });
                }
                let conj = match conj {
                    Some(c) => c,
                    None => cx.mk_const_u64(1, 1)?,
                };
                if *holds {
                    Ok(conj)
                } else {
                    cx.c_un(UnOp::Not, conj)
                }
            }
        })?;
        if form != g && cx.meta[form as usize].tree < cx.meta[g as usize].tree {
            reps.insert(g, form);
            for i in cx.post_order_ids(&[g]) {
                covered.insert(i, ());
            }
        }
    }
    Ok(())
}

/// [`merge`] over `order` (the DAG below `root`, its signatures evaluated), spending at most
/// `allow` of the pass work `start` left.
fn merge_within(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    root: u32,
    order: &[u32],
    start: u64,
    allow: u64,
) -> Result<Option<(u32, Fin)>, Stop> {
    let mut pinned = views::Pinned::default();
    // Smallest first: a class's representative is the first member met, preferring a node
    // another root keeps alive.
    let mut by_size = order.to_vec();
    by_size.sort_by(|&a, &b| {
        let pa = !pinned.contains(r, cx, a);
        let pb = !pinned.contains(r, cx, b);
        pa.cmp(&pb)
            .then_with(|| cx.meta[a as usize].tree.cmp(&cx.meta[b as usize].tree))
            .then_with(|| cx.order(a, b))
    });
    let mut buckets: IdMap<(u8, u16, u64), Vec<u32>> = IdMap::default();
    let mut pairs: Vec<(u32, u32, Rel)> = Vec::new();
    for b in by_size {
        let v = r.demanded.view_sigs[&b];
        // A constant, or a node constant at every point (a point equality), is the
        // constant passes' to fold.
        if v.iter().all(|x| *x == v[0]) {
            continue;
        }
        let w = cx.wid(b);
        let ks = keys(w, &v);
        let kinds = if w == 1 { &ks[..1] } else { &ks[..] };
        if cx.node(b).op.arity() != 0 {
            r.meter.charge(Counter::PassWork, kinds.len() as u64)?;
            let tree = cx.meta[b as usize].tree;
            let mut best: Option<(u32, Rel)> = None;
            for k in kinds {
                for &a in buckets.get(k).into_iter().flatten() {
                    if let Some(rel) = relation(&r.demanded.view_sigs[&a], &v)
                        && cx.meta[a as usize].tree.saturating_add(rel.cost()) < tree
                        && best.as_ref().is_none_or(|(_, b)| rel.cost() < b.cost())
                    {
                        best = Some((a, rel));
                    }
                }
            }
            if let Some((a, rel)) = best {
                pairs.push((a, b, rel));
            }
        }
        for k in kinds {
            let bucket = buckets.entry(*k).or_default();
            if bucket.len() < BUCKET && !bucket.contains(&b) {
                bucket.push(b);
            }
        }
    }
    let before = cx.len() as u32;
    let mut reps: IdMap<u32, u32> = IdMap::default();
    let mut fin = Fin::FINAL;
    guards(r, cx, order, start, allow, &mut reps)?;
    if pairs.is_empty() && reps.is_empty() {
        return Ok(None);
    }
    let mut circuits = CIRCUITS;
    for (a, b, rel) in pairs {
        let spent = start.saturating_sub(r.meter.left_in(|b| b.pass_work));
        if spent >= allow {
            break;
        }
        if reps.contains_key(&b) {
            continue;
        }
        let base = reps.get(&a).copied().unwrap_or(a);
        let mark = cx.len() as u32;
        let cand = r.build(cx, |cx| rel.apply(cx, base))?;
        let proved = match views::prove_pair(r, cx, cand, b, &mut circuits)? {
            Some(f) => Some(f),
            None if circuit(r, cx, cand, b, (allow - spent) / 4, &mut circuits)? => {
                Some(Fin::FINAL)
            }
            None => None,
        };
        match proved {
            Some(f) => {
                // The proof is of b == rel(base), even if the cost model later
                // declines this representative. Publish only its certified bits.
                use crate::facts::known::{low_mask, trailing_zeros};
                let w = cx.width_of(b);
                let (mask, delta) = match rel {
                    Rel::Same => (BitVec::zero(w), BitVec::zero(w)), // already recorded
                    Rel::Not => (BitVec::ones(w), BitVec::ones(w)),
                    Rel::Xor(k) => (BitVec::ones(w), k),
                    Rel::Add(k) => (low_mask(w, trailing_zeros(&k)), BitVec::zero(w)),
                    Rel::Neg => (BitVec::one(w), BitVec::zero(w)),
                };
                r.relations.link(base, b, mask, delta, f);
                fin = fin.and(f);
                reps.insert(b, cand);
            }
            None => super::discard(r, cx, mark),
        }
    }
    if reps.is_empty() {
        super::discard(r, cx, before);
        return Ok(None);
    }
    for &i in order {
        if reps.contains_key(&i) {
            continue;
        }
        let node = cx.node(i);
        let mut kids = [node.a, node.b, node.c];
        let mut changed = false;
        for child in kids.iter_mut().take(node.op.arity()) {
            if let Some(&e) = reps.get(child) {
                changed |= e != *child;
                *child = e;
            }
        }
        if changed {
            let e = r.build(cx, |cx| cx.rebuild(i, kids))?;
            reps.insert(i, e);
        }
    }
    let Some(&e) = reps.get(&root) else {
        super::discard(r, cx, before);
        return Ok(None);
    };
    // A stage's rewrite, not a pass's: the engine reports it (`Stage::Classes`) and keeps it
    // only where the rounds over it end smaller.
    super::discard_but(r, cx, before, e);
    r.stats
        .passes
        .entry(PassKind::Classes.name())
        .or_default()
        .changed += 1;
    Ok(Some((e, fin)))
}

#[cfg(test)]
mod tests {
    use crate::engine::{Engine, Phase, Strategy};
    use crate::{Context, ParseOptions, Width};

    /// `src` at 8 bits under the linear, bitwise and linear-MBA passes, and with `classes`
    /// the semantic classes stage.
    fn simplify(classes: bool, src: &str) -> String {
        let mut phases = vec![Phase::Linear, Phase::Bitwise, Phase::LinearMba];
        if classes {
            phases.push(Phase::Classes);
        }
        let engine = Engine::builder()
            .builtin()
            .strategy(Strategy::new("t", phases))
            .build()
            .unwrap();
        let mut cx = Context::new();
        let e = cx.parse(src, &ParseOptions::width(Width::W8)).unwrap();
        let out = engine.simplify(&mut cx, e).unwrap();
        cx.display(out.expr).to_string()
    }

    /// `src` at 64 bits under deobfuscation with semantic classes; the result and whether it equals the
    /// input at `points` (every symbol at the point).
    fn deobfuscated(src: &str, points: &[u64]) -> String {
        let mut strategy = Strategy::deobfuscate();
        strategy.phases.push(Phase::Classes);
        let engine = Engine::builder()
            .builtin()
            .strategy(strategy)
            .build()
            .unwrap();
        let mut cx = Context::new();
        let e = cx.parse(src, &ParseOptions::width(Width::W64)).unwrap();
        let out = engine.simplify(&mut cx, e).unwrap();
        for &p in points {
            let env = crate::FnEnv(|_: &crate::SymbolKey, w: Width| {
                Some(crate::BitVec::wrapping_from_u64(w, p))
            });
            assert_eq!(
                cx.eval(&[e], &env).unwrap(),
                cx.eval(&[out.expr], &env).unwrap(),
                "{src} at {p:#x}"
            );
        }
        cx.display(out.expr).to_string()
    }

    /// A subset sum of a 16-bit field's bits against the sum at one value.
    fn knapsack(seed: u64, at: u64) -> String {
        let mut rng = crate::testutil::Rng(seed);
        let weights: Vec<u64> = (0..16).map(|_| rng.next()).collect();
        let target = (0..16)
            .filter(|k| at >> k & 1 == 1)
            .fold(0u64, |s, k| s.wrapping_add(weights[k]));
        let sum: Vec<String> = (0..16)
            .map(|k| format!("select(extract<{k}, 1>(t:16), {:#x}:64, 0)", weights[k]))
            .collect();
        format!("select({} == {target:#x}, 0x20:64, 0x10)", sum.join(" + "))
    }

    #[test]
    fn a_guard_is_read_as_the_field_equality_it_computes() {
        // The same check spelled as a subset sum and as a keyed hash of the low byte: each
        // reads few bits, and is true at one value of them.
        let sum = deobfuscated(&knapsack(11, 0x5a4d), &[0, 0x5a4d, 0x5a4c, u64::MAX]);
        assert_eq!(sum, "select(t == 23117, 32:64, 16)");
        // The keyed hash of the low byte at 0x37.
        let hash = "select(((zext<64>(trunc<8>(x)) ^ 0x9e) * 0x9e3779b97f4a7c15 ^ \
                    (zext<64>(trunc<8>(x)) * 0xbf58476d1ce4e5b9 >>u 29)) == 0x729f5b75d7912a54, y, 7)";
        let out = deobfuscated(hash, &[0, 0x37, 0x1237, 0x38, u64::MAX]);
        assert_eq!(out, "select(trunc<8>(x) == 55, y, 7)");
        // At a value no byte hashes to, the guard is false.
        let none = hash.replace("0x729f5b75d7912a54", "0x82a7f86d2a8b1b4f");
        assert_eq!(deobfuscated(&none, &[0, 0x37, u64::MAX]), "7:64");
    }

    #[test]
    fn a_guard_true_at_many_values_stays_as_written() {
        // True wherever the low two bits are clear: no single point, nothing rewritten.
        let src = "select((trunc<8>(x) * 0x9d & 3) == 0, y, 7)";
        let out = deobfuscated(src, &[0, 1, 4, 0xff, u64::MAX]);
        assert!(out.contains("select"), "{out}");
    }

    /// `p` and `q` count the same bits; `(p & z) + (p | z) - p` is `z`.
    const SAME: &str = "let p = popcnt(x); let q = popcnt(rotl(x, k)); (p & z) + (q | z) - p";
    /// `q` is `p ^ 0x80`.
    const XORED: &str =
        "let p = popcnt(x); let q = popcnt(rotl(x, k)) ^ 0x80; (p & z) + ((q ^ 0x80) | z) - p";
    /// `q` is `~p`.
    const NEGATED: &str = "let p = popcnt(x); let q = ~popcnt(rotl(x, k)); (p & z) + (~q | z) - p";

    #[test]
    fn two_spellings_of_one_value_fold_as_one() {
        for src in [SAME, XORED, NEGATED] {
            assert_ne!(
                simplify(false, src),
                "z",
                "{src}: folds without the classes"
            );
            assert_eq!(simplify(true, src), "z", "{src}");
        }
    }

    #[test]
    fn classes_merge_after_deobfuscation_rounds() {
        assert_eq!(deobfuscated(XORED, &[0, 1, 0x80, u64::MAX]), "z");
    }

    #[test]
    fn values_equal_only_at_some_points_stay_apart() {
        // `x * x` and `x` agree at 0 and 1 (two of the signature points) and nowhere else
        // that matters: nothing merges, and the result is still equal to the input.
        let src = "(x * x & z) + (x | z) - x";
        assert_eq!(simplify(true, src), simplify(false, src));
    }
}
