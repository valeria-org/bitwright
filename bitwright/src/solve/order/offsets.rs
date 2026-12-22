//! Equality up to modular offsets. In a connected component every rank
//! is one base plus a known offset. This holds in either order because
//! flipping the high bit adds the same constant to both sides.
//!
//! Translate each rank interval to the base, where it may wrap through
//! zero. A strict or non-strict comparison within the component gives
//! another interval. Merging their forbidden ranges finds the least
//! available base, or shows that none exists.

use super::{BinOp, BitVec, CmpOp, Context, Counter, IdMap, MAX_TERMS, Meter, OpCode};

/// Rank of term b = rank of term a + offset (modulo the term width).
pub(super) type Link = (usize, usize, BitVec);

fn add(a: BitVec, b: BitVec) -> BitVec {
    BitVec::bin_unchecked(BinOp::Add, &a, &b)
}

fn sub(a: BitVec, b: BitVec) -> BitVec {
    BitVec::bin_unchecked(BinOp::Sub, &a, &b)
}

pub(super) fn collect(
    cx: &Context,
    atoms: &[(CmpOp, usize, usize)],
    terms: &mut Vec<u32>,
    mut index: IdMap<u32, usize>,
    meter: &mut Meter<'_>,
) -> Option<Vec<Link>> {
    let mut links = Vec::new();
    if !atoms.iter().any(|&(op, _, _)| op == CmpOp::Eq) {
        return Some(links);
    }
    let mut intern = |i, terms: &mut Vec<u32>| {
        *index.entry(i).or_insert_with(|| {
            terms.push(i);
            terms.len() - 1
        })
    };
    for &(op, a, b) in atoms {
        if op != CmpOp::Eq {
            continue;
        }
        meter.charge(Counter::PassWork, 1).ok()?;
        for (lhs, rhs) in [(a, b), (b, a)] {
            let n = cx.node(terms[lhs]);
            if n.op == OpCode::Sub
                && let Some(k) = cx.const_val(terms[rhs])
            {
                links.push((intern(n.b, terms), intern(n.a, terms), k));
            }
        }
        if terms.len() > MAX_TERMS {
            return None;
        }
    }
    let mut i = 0;
    while i < terms.len() {
        meter.charge(Counter::PassWork, 1).ok()?;
        let n = cx.node(terms[i]);
        let base = match n.op {
            OpCode::Add => cx
                .const_val(n.a)
                .map(|k| (n.b, k))
                .or_else(|| cx.const_val(n.b).map(|k| (n.a, k))),
            OpCode::Sub => cx
                .const_val(n.b)
                .map(|k| (n.a, sub(BitVec::zero(k.width()), k))),
            _ => None,
        };
        if let Some((x, k)) = base {
            links.push((intern(x, terms), i, k));
            if terms.len() > MAX_TERMS {
                return None;
            }
        }
        i += 1;
    }
    Some(links)
}

/// On success the lower bounds become *candidate* ranks, which still
/// need to be checked against the original question.
pub(super) fn assign(
    links: &[Link],
    class: &[usize],
    order: &[Vec<(usize, bool)>],
    lo: &mut [BitVec],
    hi: &[BitVec],
    meter: &mut Meter<'_>,
) -> Option<bool> {
    let mut graph = vec![Vec::new(); lo.len()];
    for &(a, b, k) in links {
        meter.charge(Counter::PassWork, 1).ok()?;
        let (a, b) = (class[a], class[b]);
        graph[a].push((b, k));
        graph[b].push((a, sub(BitVec::zero(k.width()), k)));
    }
    let mut root = vec![usize::MAX; lo.len()];
    let mut offset: Vec<_> = lo.iter().map(|k| BitVec::zero(k.width())).collect();
    let mut group = Vec::new();
    let mut forbidden = Vec::new();
    for start in 0..lo.len() {
        if graph[start].is_empty() || root[start] != usize::MAX {
            continue;
        }
        let width = lo[start].width();
        let (zero, one, max) = (BitVec::zero(width), BitVec::one(width), BitVec::ones(width));
        group.clear();
        root[start] = start;
        group.push(start);
        let mut next = 0;
        while next < group.len() {
            let a = group[next];
            next += 1;
            meter
                .charge(Counter::PassWork, 1 + graph[a].len() as u64)
                .ok()?;
            for &(b, k) in &graph[a] {
                let v = add(offset[a], k);
                if root[b] == usize::MAX {
                    group.push(b);
                    root[b] = start;
                    offset[b] = v;
                } else if offset[b] != v {
                    return Some(false);
                }
            }
        }
        forbidden.clear();
        for &a in &group {
            meter
                .charge(Counter::PassWork, 1 + order[a].len() as u64)
                .ok()?;
            let mut end = hi[a];
            for &(b, strict) in &order[a] {
                if root[b] != start {
                    continue;
                }
                // b = a + d. If d != 0, a <= b and a < b both
                // say exactly that this unsigned addition did not wrap.
                let d = sub(offset[b], offset[a]);
                if strict && d.is_zero() {
                    return Some(false);
                }
                end = end.min(sub(max, d));
            }
            if end < lo[a] {
                return Some(false);
            }
            if end == max && lo[a].is_zero() {
                continue;
            }
            // The complement of [lo,end] is [end+1,lo-1] on the circle.
            let l = sub(add(end, one), offset[a]);
            let h = sub(sub(lo[a], one), offset[a]);
            if l <= h {
                forbidden.push((l, h));
            } else {
                forbidden.extend([(zero, h), (l, max)]);
            }
        }
        let n = forbidden.len();
        meter
            .charge(
                Counter::PassWork,
                (n * (1 + n.max(1).ilog2() as usize)) as u64,
            )
            .ok()?;
        forbidden.sort_unstable();
        let mut base = zero;
        for &(l, h) in &forbidden {
            if l > base {
                break;
            }
            if h == max {
                return Some(false);
            }
            base = base.max(add(h, one));
        }
        for &i in &group {
            lo[i] = add(base, offset[i]);
        }
    }
    Some(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Width, engine::Budget, testutil::Rng};

    #[test]
    fn exact_intersection_of_translated_intervals_and_comparisons() {
        let mut rng = Rng(37012);
        let mut outcomes = [0; 2];
        for bits in 1..=5 {
            let w = Width::new(bits).unwrap();
            let mask = (1u64 << bits) - 1;
            let v = |i| BitVec::wrapping_from_u64(w, i);
            for _ in 0..1600 {
                let n = 2 + rng.below(7) as usize;
                let mut links = Vec::new();
                let mut shift = vec![0; n];
                let mut order = vec![Vec::new(); n];
                let mut lo = vec![v(0); n];
                let mut hi = vec![v(mask); n];
                for i in 1..n {
                    let j = rng.below(i as u64) as usize;
                    let k = rng.next() & mask;
                    links.push((j, i, v(k)));
                    shift[i] = (shift[j] + k) & mask;
                }
                if rng.chance(1, 3) {
                    links.push((0, n - 1, v(rng.next())));
                }
                for i in 0..n {
                    if rng.chance(1, 3) {
                        let (x, y) = (rng.next() & mask, rng.next() & mask);
                        lo[i] = v(x.min(y));
                        hi[i] = v(x.max(y));
                    }
                    if rng.chance(1, 3) {
                        order[i].push((rng.below(n as u64) as usize, rng.chance(1, 2)));
                    }
                }
                let feasible = |m: &[BitVec]| {
                    (0..n).all(|i| {
                        lo[i] <= m[i]
                            && m[i] <= hi[i]
                            && order[i].iter().all(
                                |&(j, s)| {
                                    if s { m[i] < m[j] } else { m[i] <= m[j] }
                                },
                            )
                    }) && links.iter().all(|&(a, b, k)| {
                        (m[a].to_u64().unwrap() + k.to_u64().unwrap()) & mask
                            == m[b].to_u64().unwrap()
                    })
                };
                // The tree forces all other values once the first is fixed.
                let possible = (0..=mask).any(|x| {
                    feasible(&shift.iter().map(|&s| v((s + x) & mask)).collect::<Vec<_>>())
                });
                let mut result = lo.clone();
                let class = (0..n).collect::<Vec<_>>();
                let mut meter = Meter::new(Budget::UNLIMITED, None);
                let found = assign(&links, &class, &order, &mut result, &hi, &mut meter).unwrap();
                assert_eq!(found, possible);
                assert!(!found || feasible(&result));
                outcomes[found as usize] += 1;
            }
        }
        assert!(outcomes.into_iter().all(|x| x > 1000));
    }
}
