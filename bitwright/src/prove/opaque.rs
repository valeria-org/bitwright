//! Checks no search here decides ([`Config::opaque_checks`](super::Config::opaque_checks)).
//!
//! A hash of an input compared with a constant, or a subset sum of its bits against a target,
//! chooses between the values a devirtualizer asks about. Where such a comparison reads about
//! as many input bits as it compares, more than enumeration reaches, and every bit it reads
//! moves many of the bits of the difference it compares (the avalanche a hash is built for),
//! a search for an input that meets it is a preimage search that spends its limits and finds
//! nothing. Simplifying it, building its circuit and searching it are all time spent on
//! nothing.
//!
//! [`find`] reads such a check by its values (at fixed points, and with each input bit
//! flipped), never by its spelling, for the cost of a few hundred evaluations of the
//! comparison. Values alone do not tell a hash from an invertible mixer of an input, which the
//! simplifier undoes into `x == c`, so the prover takes the reading in two places only:
//!
//! - before it simplifies, of a comparison of more nodes than a quarter of the node visits
//!   the simplifier is allowed (it could not visit such a check four times, let alone undo
//!   it). The question is then asked without the check, by its two sides (`Sides` in the
//!   parent module): once with the check at the value every point gave it, once at the other;
//! - of the goal as the simplifier left it. Where the side the inputs take then folds to
//!   `true`, the question is its guard, and no circuit is built.

use crate::expr::{Context, OpCode};
use crate::hash::IdMap;
use crate::value::wide::{self, Limbs};
use crate::{Assumptions, BinOp, BitVec, Bounded, Error, FnEnv, SymbolKey};

/// The most nodes walked from a goal for its checks.
const WALK: usize = 4096;

/// The comparisons of one goal read.
const CANDIDATES: usize = 16;

/// The narrowest comparison read: a narrower one is a few bits to meet.
const MIN_WIDTH: u16 = 16;

/// The points a check is evaluated at, to see that none meets it.
const NEEDLE_POINTS: u64 = 16;

/// The input bits flipped, at one point, before the rest: most comparisons that no point
/// meets are no hashes, and say so here.
const SCREEN: u64 = 8;

/// The points each input bit is flipped at.
const FLIP_POINTS: u64 = 2;

/// The most input bits flipped per check (evenly spaced over its inputs).
const FLIPPED: u64 = 64;

/// The fewest input bits a check reads to be out of enumeration's reach.
const MIN_INPUTS: u64 = 24;

/// The most input bits a check reads beyond the bits it compares: a check reading many more
/// has about `2^(inputs - compared)` inputs that meet it, and a search finds one.
const SLACK: u64 = 8;

/// The most node evaluations reading one check may take.
const WORK: u64 = 1 << 23;

/// The nodes of a check that is read before the simplifier whatever its budget. A value
/// hidden behind an obfuscated comparison is a few hundred nodes; a cryptographic hash of
/// one block is several thousand, and no budget undoes it.
pub(super) const LARGE: u64 = 1 << 12;

/// Minimum constant-arm `Select` nodes identifying an affine bit-table hash comparison.
const BIT_TABLE_SELECTS: usize = 16;

const fn bit(op: OpCode) -> u128 {
    1 << (op as u8)
}

const COMPARISONS: u128 = bit(OpCode::Eq) | bit(OpCode::Ne);

// In these cones, flipping input bit k can only change output bit k (or nothing).
const BITWISE: u128 = bit(OpCode::Const)
    | bit(OpCode::Sym)
    | bit(OpCode::Not)
    | bit(OpCode::And)
    | bit(OpCode::Or)
    | bit(OpCode::Xor)
    | bit(OpCode::Zext);

// Children precede parents, and unfolding shared nodes never makes a graph smaller.
fn size_upper(cx: &Context, i: u32) -> u64 {
    (u64::from(i) + 1).min(u64::from(cx.meta[i as usize].tree))
}

/// A check no search here decides.
pub(super) struct Check {
    /// The comparison (1 bit).
    pub(super) node: u32,
    /// Its value at every point read: the side the inputs take but at a needle.
    pub(super) common: bool,
}

fn has_bit_table(cx: &Context, root: u32, min_selects: usize) -> bool {
    if cx.meta[root as usize].ops & bit(OpCode::Select) == 0 {
        return false;
    }
    let mut seen: IdMap<u32, ()> = IdMap::default();
    let mut stack = vec![root];
    let mut count = 0usize;
    while let Some(id) = stack.pop() {
        if seen.contains_key(&id) || seen.len() >= WALK {
            continue;
        }
        seen.insert(id, ());
        let n = cx.node(id);
        if n.op == OpCode::Select
            && cx.node(n.b).op == OpCode::Const
            && cx.node(n.c).op == OpCode::Const
        {
            count += 1;
            if count >= min_selects {
                return true;
            }
        }
        for c in n.children() {
            if !seen.contains_key(&c) && cx.meta[c as usize].ops & bit(OpCode::Select) != 0 {
                stack.push(c);
            }
        }
    }
    false
}

/// The first comparison of at least `min_nodes` nodes (or an affine bit-table comparison
/// when `allow_bit_table` is set), breadth first from `goal`, that is a
/// check no search here decides: one no point read meets (or every one does), reading at
/// least [`MIN_INPUTS`] bits of its inputs that `assumptions` leave open and at most
/// [`SLACK`] more than it compares, all but a sixteenth of which move an eighth to seven
/// eighths of the bits of the difference it compares that move at all.
///
/// A comparison with those values may still be one the simplifier undoes (an invertible
/// mixer of an input compared with a constant is `x == c'`): the caller reads the goal as
/// the simplifier left it, or one of more nodes than the simplifier may visit.
pub(super) fn find(
    cx: &mut Context,
    goal: u32,
    assumptions: Option<&Assumptions>,
    min_nodes: u64,
    allow_bit_table: bool,
    late: &dyn Fn() -> bool,
) -> Result<Option<Check>, Error> {
    let upper = size_upper(cx, goal);
    let compares = |cx: &Context, i: u32| cx.meta[i as usize].ops & COMPARISONS != 0;
    let goal_bit_table =
        allow_bit_table && min_nodes > 0 && has_bit_table(cx, goal, BIT_TABLE_SELECTS);
    if (!goal_bit_table && upper < min_nodes)
        || !compares(cx, goal)
        || cx.has_arrays(goal)
        || cx.meta[goal as usize].ops & bit(OpCode::Sym) == 0
    {
        return Ok(None);
    }
    // Shared arithmetic can have a huge unfolded tree and a tiny DAG. Reject the whole
    // goal with one bounded size lookup instead of measuring up to CANDIDATES subgraphs.
    if !goal_bit_table
        && min_nodes > u64::from(cx.meta[goal as usize].height) + 1
        && matches!(
            cx.dag_size(&[cx.handle(goal)], (min_nodes - 1) as u32)?,
            Bounded::Exact(_)
        )
    {
        return Ok(None);
    }
    let mut queue = std::collections::VecDeque::new();
    let mut seen: IdMap<u32, ()> = IdMap::default();
    let mut tried = 0;
    let mut i = goal;
    for _ in 0..WALK {
        let n = cx.node(i);
        if matches!(n.op, OpCode::Eq | OpCode::Ne) && cx.wid(n.a) >= MIN_WIDTH {
            tried += 1;
            // The preflight (or the goal's height) already established its minimum size.
            let minimum =
                if i == goal || (goal_bit_table && has_bit_table(cx, i, BIT_TABLE_SELECTS)) {
                    0
                } else {
                    min_nodes
                };
            if let Some(common) = opaque(cx, i, n.a, n.b, assumptions, minimum, late)? {
                return Ok(Some(Check { node: i, common }));
            }
        }
        if tried == CANDIDATES || (queue.is_empty() && !n.children().any(|c| compares(cx, c))) {
            break;
        }
        for c in n.children() {
            // Pruning irrelevant branches must not bring a comparison beyond WALK into
            // range. On a possibly larger DAG count every node in original BFS order.
            if (upper > WALK as u64 || compares(cx, c)) && seen.insert(c, ()).is_none() {
                queue.push_back(c);
            }
        }
        let Some(next) = queue.pop_front() else { break };
        i = next;
    }
    Ok(None)
}

/// `x` mixed with `k` (splitmix64).
fn mix(x: u64, k: u64) -> u64 {
    let mut z = x ^ k.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Bits set in `v`.
fn ones(v: &BitVec) -> u64 {
    v.limbs().iter().map(|l| u64::from(l.count_ones())).sum()
}

/// The bits `v` takes to write.
fn bit_len(v: &BitVec) -> u64 {
    (v.limbs().iter().enumerate())
        .rev()
        .find(|(_, l)| **l != 0)
        .map_or(0, |(i, l)| {
            64 * i as u64 + u64::from(64 - l.leading_zeros())
        })
}

struct SymMask {
    known_ones: BitVec,
    unknown_mask: BitVec,
    unknown_bits: u64,
    open_bits: u64,
}

/// Known bits and open bit count of `key` under optional `assumptions`.
/// Returns `None` if `assumptions` are infeasible.
fn sym_mask(
    cx: &mut Context,
    key: &SymbolKey,
    assumptions: Option<&Assumptions>,
) -> Result<Option<SymMask>, Error> {
    let s = cx.find_symbol(key).expect("reachable symbol");
    let facts = if let Some(a) = assumptions {
        let Some((f, _)) = cx.facts_under(s, a)? else {
            return Ok(None);
        };
        f
    } else {
        cx.facts(s)?
    };
    let known_ones = facts.known().known_one();
    let unknown_mask = facts.known().unknown_mask();
    let unknown_bits = ones(&unknown_mask);
    let range = facts.urange();
    let span = BitVec::bin_unchecked(BinOp::Sub, &range.hi(), &range.lo());
    let open_bits = unknown_bits.min(bit_len(&span));
    Ok(Some(SymMask {
        known_ones,
        unknown_mask,
        unknown_bits,
        open_bits,
    }))
}

fn nth_open_bit(masks: &[SymMask], mut idx: u64) -> (usize, usize) {
    for (s, m) in masks.iter().enumerate() {
        if idx < m.unknown_bits {
            for (l, &limb) in m.unknown_mask.limbs().iter().enumerate() {
                let c = u64::from(limb.count_ones());
                if idx < c {
                    let mut w = limb;
                    for _ in 0..idx {
                        w &= w - 1;
                    }
                    return (s, l * 64 + w.trailing_zeros() as usize);
                }
                idx -= c;
            }
        }
        idx -= m.unknown_bits;
    }
    unreachable!("open bit index out of bounds")
}

const fn evaluations(flips: u64) -> u64 {
    NEEDLE_POINTS + (1 + SCREEN) + FLIP_POINTS * (1 + flips)
}

// Fill once per base point, in the same sorted symbol and little-endian limb order as the
// flips, preserving bits fixed by `masks`. A flipped evaluation only needs to change (and
// restore) one of these bindings.
fn point(env: &mut [(SymbolKey, BitVec)], masks: &[SymMask], p: u64) {
    for (s, ((_, value), mask)) in env.iter_mut().zip(masks).enumerate() {
        let w = value.width();
        let seed = (s as u64) << 8;
        *value = if w.bits() <= 64 {
            let raw = (mix(p, seed) & mask.unknown_mask.raw()[0]) | mask.known_ones.raw()[0];
            BitVec::wrapping_from_u64(w, raw)
        } else {
            let mut limbs: Limbs = [0; wide::MAX_LIMBS];
            for (l, limb) in limbs[..wide::nlimbs(w.bits())].iter_mut().enumerate() {
                *limb = (mix(p, seed | l as u64) & mask.unknown_mask.raw()[l])
                    | mask.known_ones.raw()[l];
            }
            wide::mask_top(&mut limbs, w.bits());
            BitVec::from_canonical(w, limbs)
        };
    }
}

fn sides(
    cx: &mut Context,
    roots: &[u32; 2],
    env: &[(SymbolKey, BitVec)],
) -> Result<Vec<BitVec>, Error> {
    cx.eval_ids(
        roots,
        &FnEnv(|key: &SymbolKey, _| {
            env.binary_search_by(|(k, _)| k.cmp(key))
                .ok()
                .map(|i| env[i].1)
        }),
    )
}

/// Whether `g` (`a == b` or `a != b`) is a check no search here decides, and its value at
/// every point if it is. Nothing is said once it is `late`.
fn opaque(
    cx: &mut Context,
    g: u32,
    a: u32,
    b: u32,
    assumptions: Option<&Assumptions>,
    min_nodes: u64,
    late: &dyn Fn() -> bool,
) -> Result<Option<bool>, Error> {
    let upper = size_upper(cx, g);
    // A bitwise-only difference moves at most one bit per point for each input flip.
    // When w >= MIN_WIDTH, it cannot meet the w/8 lower bound for a wide flip.
    let lower = u64::from(cx.meta[g as usize].height) + 1;
    if upper < min_nodes
        || lower > WORK / evaluations(MIN_INPUTS)
        || (cx.meta[a as usize].ops | cx.meta[b as usize].ops) & !BITWISE == 0
    {
        return Ok(None);
    }
    let ge = cx.handle(g);
    let size = if upper <= WORK / evaluations(FLIPPED) && lower >= min_nodes {
        // Neither size gate can reject. Don't walk the DAG just to get an exact count.
        upper
    } else {
        // At least MIN_INPUTS bits must be read. Even the fewest possible evaluations
        // would exceed WORK beyond this size, independently of symbol count.
        match cx.dag_size(&[ge], (WORK / evaluations(MIN_INPUTS)) as u32)? {
            Bounded::Exact(n) if u64::from(n) >= min_nodes => u64::from(n),
            _ => return Ok(None),
        }
    };
    let mut env: Vec<(SymbolKey, BitVec)> = cx
        .symbols_in(&[ge])?
        .into_iter()
        .map(|s| {
            let entry = &cx.symbols.entries[s.0 as usize];
            (entry.key.clone(), BitVec::zero(entry.width))
        })
        .collect();
    let mut masks = Vec::with_capacity(env.len());
    for (key, _) in &env {
        let Some(mask) = sym_mask(cx, key, assumptions)? else {
            return Ok(None);
        };
        masks.push(mask);
    }
    let total_unknown: u64 = masks.iter().map(|m| m.unknown_bits).sum();
    let total_open: u64 = masks.iter().map(|m| m.open_bits).sum();
    let flips = total_unknown.min(FLIPPED);
    if total_open < MIN_INPUTS || total_unknown < MIN_INPUTS || evaluations(flips) * size > WORK {
        return Ok(None);
    }
    let roots = [a, b];
    let eq = cx.node(g).op == OpCode::Eq;
    let mut common = None;
    for p in 0..NEEDLE_POINTS {
        point(&mut env, &masks, p);
        if late() {
            return Ok(None);
        }
        let vals = sides(cx, &roots, &env)?;
        let v = (vals[0] == vals[1]) == eq;
        if *common.get_or_insert(v) != v {
            return Ok(None);
        }
    }
    let width = cx.width_of(a);
    // The bits of the difference each of `n` evenly spaced open input bits moves, summed over
    // `points` points from `p0`, and the bits of the difference any of them moves.
    let mut spread =
        |n: u64, p0: u64, points: u64| -> Result<Option<([u64; FLIPPED as usize], u64)>, Error> {
            let mut moved = [0u64; FLIPPED as usize];
            let mut any: Limbs = [0; wide::MAX_LIMBS];
            for p in p0..p0 + points {
                point(&mut env, &masks, p);
                let vals = sides(cx, &roots, &env)?;
                let base = BitVec::bin_unchecked(BinOp::Xor, &vals[0], &vals[1]);
                for (k, m) in moved[..n as usize].iter_mut().enumerate() {
                    if late() {
                        return Ok(None);
                    }
                    let flip = k as u64 * total_unknown / n;
                    let (symbol, local) = nth_open_bit(&masks, flip);
                    let original = env[symbol].1;
                    let mut limbs = *original.raw();
                    limbs[local / 64] ^= 1 << (local % 64);
                    env[symbol].1 = BitVec::from_canonical(original.width(), limbs);
                    let vals = sides(cx, &roots, &env)?;
                    env[symbol].1 = original;
                    for (l, &base) in base.limbs().iter().enumerate() {
                        let d = base ^ vals[0].raw()[l] ^ vals[1].raw()[l];
                        *m += u64::from(d.count_ones());
                        any[l] |= d;
                    }
                }
            }
            let w = any[..wide::nlimbs(width.bits())]
                .iter()
                .map(|v| u64::from(v.count_ones()))
                .sum();
            Ok(Some((moved, w)))
        };
    // A few flips at one point first: an input bit read that moves under a sixteenth of the
    // bits compared is no hash's.
    let Some((moved, _)) = spread(SCREEN.min(total_unknown), NEEDLE_POINTS, 1)? else {
        return Ok(None);
    };
    if (moved.iter()).any(|&m| m != 0 && 16 * m < u64::from(width.bits())) {
        return Ok(None);
    }
    let Some((moved, w)) = spread(flips, NEEDLE_POINTS + 1, FLIP_POINTS)? else {
        return Ok(None);
    };
    // The bits compared that the inputs move at all (a 32-bit hash extended to 64 bits
    // compares 32), the input bits read, and the ones that move an eighth to seven eighths
    // of those. All but a sixteenth of the bits read must: the high bits of a product's
    // factor move few bits of it, every bit of a hash's input moves many.
    let moved = &moved[..flips as usize];
    let read = moved.iter().filter(|&&m| m != 0).count() as u64;
    let wide = (moved.iter())
        .filter(|&&m| (FLIP_POINTS * w..=7 * FLIP_POINTS * w).contains(&(8 * m)))
        .count() as u64;
    if w < u64::from(MIN_WIDTH) || 16 * wide < 15 * read {
        return Ok(None);
    }
    // The bits read, scaled from the flipped open bits to all unknown bits, bounded by
    // the bits the assumptions leave open.
    let inputs = (read * total_unknown / flips).min(total_open);
    Ok((MIN_INPUTS..=w + SLACK)
        .contains(&inputs)
        .then_some(common.unwrap_or(false)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ParseOptions, Width};

    /// `find` on `src` (32-bit words): the check's value at the points read, if it is one.
    fn check(src: &str) -> Option<bool> {
        let mut cx = Context::new();
        let e = cx.parse(src, &ParseOptions::width(Width::W32)).unwrap();
        let g = cx.id(e).unwrap();
        find(&mut cx, g, None, 0, false, &|| false)
            .unwrap()
            .map(|c| c.common)
    }

    /// A 32-bit FNV-1a hash of `x`'s bytes taken 16 times over.
    fn fnv() -> String {
        let mut h = "0x811c9dc5".to_string();
        for r in 0..16 {
            let lo = 8 * (r % 4);
            h = format!("(({h}) ^ zext<32>(extract<{lo}, 8>(x))) * 0x1000193");
        }
        h
    }

    #[test]
    fn a_hash_against_a_constant_is_a_check_no_search_decides() {
        assert_eq!(check(&format!("{} == 0x1d3c5b7a", fnv())), Some(false));
        assert_eq!(check(&format!("{} != 0x1d3c5b7a", fnv())), Some(true));
    }

    #[test]
    fn nested_check_counts_distinct_nodes_and_includes_the_minimum() {
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W32);
        let hash = cx.parse(&format!("{} == 0x1d3c5b7a", fnv()), &o).unwrap();
        let plain = cx.parse("x == 7", &o).unwrap();
        let goal = cx.bin(BinOp::Or, plain, hash).unwrap();
        let g = cx.id(goal).unwrap();
        let Bounded::Exact(size) = cx.dag_size(&[hash], u32::MAX).unwrap() else {
            unreachable!();
        };
        let check = find(&mut cx, g, None, u64::from(size), false, &|| false)
            .unwrap()
            .unwrap();
        assert_eq!(check.node, cx.id(hash).unwrap());
        assert!(!check.common);
        assert!(
            find(&mut cx, g, None, u64::from(size) + 1, false, &|| false)
                .unwrap()
                .is_none()
        );
    }

    #[test]
    fn probe_points_keep_symbol_and_limb_order_at_odd_widths() {
        let w = Width::new(137).unwrap();
        let mut env = [
            (SymbolKey::from("a"), BitVec::zero(Width::W8)),
            (SymbolKey::from("b"), BitVec::zero(w)),
        ];
        let masks = [
            SymMask {
                known_ones: BitVec::zero(Width::W8),
                unknown_mask: BitVec::ones(Width::W8),
                unknown_bits: 8,
                open_bits: 8,
            },
            SymMask {
                known_ones: BitVec::zero(w),
                unknown_mask: BitVec::ones(w),
                unknown_bits: 137,
                open_bits: 137,
            },
        ];
        for p in [0, NEEDLE_POINTS, NEEDLE_POINTS + FLIP_POINTS] {
            point(&mut env, &masks, p);
            assert_eq!(env[0].1, BitVec::wrapping_from_u64(Width::W8, mix(p, 0)));
            assert_eq!(
                env[1].1,
                BitVec::wrapping_from_limbs(w, &[mix(p, 256), mix(p, 257), mix(p, 258)])
            );
        }
    }

    #[test]
    fn a_check_many_inputs_meet_is_left_to_the_search() {
        // 2^16 values of x meet 16 bits of the hash.
        assert_eq!(check(&format!("trunc<16>({}) == 0x5b7a", fnv())), None);
    }

    #[test]
    fn a_product_compared_with_a_constant_is_no_hash() {
        // A low input bit moves the bits above it, a high one few: an inversion undoes it.
        assert_eq!(check("x * 0x9e3779b1 == 0x1d3c5b7a"), None);
        assert_eq!(check("x == 0x1d3c5b7a"), None);
    }

    #[test]
    fn a_hash_of_an_input_the_assumptions_bound_is_enumerable() {
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W32);
        let e = cx.parse(&format!("{} == 0x1d3c5b7a", fnv()), &o).unwrap();
        let bound = cx.parse("x <u 0x10000", &o).unwrap();
        let mut a = Assumptions::default();
        a.assume_true(&mut cx, bound).unwrap();
        let g = cx.id(e).unwrap();
        let find = |cx: &mut Context, a, n| find(cx, g, a, n, false, &|| false).unwrap();
        assert!(find(&mut cx, Some(&a), 0).is_none());
        assert!(find(&mut cx, None, 0).is_some());
        // A check smaller than the simplifier may read is the simplifier's to undo first.
        assert!(find(&mut cx, None, 1 << 20).is_none());
    }

    fn wide_bit_table_hash() -> String {
        let mut terms = Vec::new();
        for bit_idx in 0..40u64 {
            let mut w = bit_idx
                .wrapping_mul(0x9e37_79b9_7f4a_7c15)
                .wrapping_add(0x517c_c1b7_2722_0a95);
            w = (w ^ (w >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            w ^= w >> 27;
            w |= 1;
            terms.push(format!(
                "select(((x >>u {bit_idx}) & 1) != 0, {w:#x}:64, 0:64)"
            ));
        }
        terms.join(" + ")
    }

    #[test]
    fn wide_bit_table_guard_is_detected_when_allow_bit_table_is_set() {
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W64);
        let hash_cmp = format!("({}) == 0x123456789abcdef1:64", wide_bit_table_hash());
        let g_expr = cx.parse(&hash_cmp, &o).unwrap();
        let g = cx.id(g_expr).unwrap();
        assert!(
            find(&mut cx, g, None, LARGE, false, &|| false)
                .unwrap()
                .is_none()
        );
        let found = find(&mut cx, g, None, LARGE, true, &|| false)
            .unwrap()
            .expect("wide bit-table hash should bypass node threshold");
        assert_eq!(found.node, g);
        assert!(!found.common);
    }

    #[test]
    fn wide_bit_table_sides_split_resolves_proved_and_guarded_opaque() {
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W64);
        let hash_cmp = format!("({}) == 0x123456789abcdef1:64", wide_bit_table_hash());
        let cfg = crate::prove::Config::default();

        // Guarded opaque when the common arm and needle arm differ.
        let guarded = cx
            .parse(&format!("select({hash_cmp}, y, x) == x"), &o)
            .unwrap();
        let out = crate::prove::valid(&mut cx, guarded, &cfg).unwrap();
        assert!(matches!(
            out,
            crate::prove::Outcome::Unknown(crate::prove::Unknown::Guarded { ref why, .. })
                if why.reason() == &crate::prove::Unknown::Opaque
        ));

        // Proved when both arms yield the same expression.
        let same = cx
            .parse(&format!("select({hash_cmp}, x ^ 7, x ^ 7) == (x ^ 7)"), &o)
            .unwrap();
        let out_same = crate::prove::valid(&mut cx, same, &cfg).unwrap();
        assert!(matches!(out_same, crate::prove::Outcome::Proved(_)));
    }

    #[test]
    fn wide_bit_table_guard_under_selector_assumption_is_detected() {
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W64);
        let hash_cmp = format!(
            "(select(extract<31, 1>(flag:64), y:64 * 0x9e3779b97f4a7c15:64, 0:64) + {}) == 0x123456789abcdef1:64",
            wide_bit_table_hash()
        );
        let guard_expr = cx.parse(&hash_cmp, &o).unwrap();
        let assum_pred = cx.parse("~extract<31, 1>(flag:64)", &o).unwrap();
        let mut a = Assumptions::default();
        a.assume_true(&mut cx, assum_pred).unwrap();

        let g = cx.id(guard_expr).unwrap();
        let found = find(&mut cx, g, Some(&a), LARGE, true, &|| false)
            .unwrap()
            .expect("wide bit-table hash selected under assumption should be detected");
        assert_eq!(found.node, g);
        assert!(!found.common);

        let cfg = crate::prove::Config::default();
        let q_expr = cx
            .parse(&format!("select({hash_cmp}, z:64, x ^ 1) == (x ^ 1)"), &o)
            .unwrap();
        let out = crate::prove::valid_under(&mut cx, q_expr, Some(&a), &cfg).unwrap();
        assert!(matches!(
            out,
            crate::prove::Outcome::Unknown(crate::prove::Unknown::Guarded { ref why, .. })
                if why.reason() == &crate::prove::Unknown::Opaque
        ));
    }
}
