//! Use a lane's intermediate values to change one symbol toward a comparison literal.
//! These are proposals, not inverse facts: another operand (or selector) can share the symbol.

use super::{BinOp, CmpOp, Op, Program, UnOp, binary};

#[derive(Clone, Copy)]
pub(super) struct Target {
    pub(super) slot: usize,
    pub(super) value: u64,
}

impl Target {
    pub(super) fn literal(p: &Program, a: usize, b: usize) -> Option<Self> {
        match (&p.ops[a].op, &p.ops[b].op) {
            (_, Op::Constant(v)) => Some(Self { slot: a, value: *v }),
            (Op::Constant(v), _) => Some(Self { slot: b, value: *v }),
            _ => None,
        }
    }

    // Invert a chain of literal products modulo the width actually observed.
    // A low extraction between two products is immaterial to their low bits.
    // Combine the factors before solving: the high input bits lost to an even
    // factor should remain free, rather than becoming targets of the next inverse.
    fn product(self, p: &Program, values: &[u64], fuel: &mut u8) -> Option<Self> {
        let mut slot = self.slot;
        let mask = p.ops[slot].mask;
        let mut factor = 1u64;
        loop {
            match p.ops[slot].op {
                Op::Binary(BinOp::Mul, a, b) => {
                    let Some(t) = Self::literal(p, a, b) else {
                        break;
                    };
                    factor = factor.wrapping_mul(t.value);
                    slot = t.slot;
                }
                Op::Extract(a, 0) if p.ops[slot].mask >= mask => slot = a,
                _ => break,
            }
            *fuel = fuel.checked_sub(1)?;
        }
        (slot != self.slot).then_some(())?;
        Some(Self {
            slot,
            value: Self::quotient(self.value, factor, mask, values[slot])?,
        })
    }

    fn quotient(value: u64, factor: u64, mask: u64, old: u64) -> Option<u64> {
        let factor = factor & mask;
        if factor == 0 {
            return None;
        }
        let shift = factor.trailing_zeros();
        if value >> shift << shift != value {
            return None;
        }
        let odd = factor >> shift;
        // Every odd number is its own inverse modulo 8. Each Newton step
        // doubles the precision until all the observed bits are correct.
        let fixed = mask >> shift;
        let mut bits = 3;
        let mut inverse = odd;
        while bits < 64 - fixed.leading_zeros() {
            inverse = inverse.wrapping_mul(2u64.wrapping_sub(odd.wrapping_mul(inverse)));
            bits *= 2;
        }
        let low = (value >> shift).wrapping_mul(inverse) & fixed;
        Some((old & !fixed) | low)
    }

    pub(super) fn invert(self, p: &Program, values: &[u64], fuel: &mut u8) -> Option<(usize, u64)> {
        let Self { slot, value } = self;
        let ins = &p.ops[slot];
        let delta = values[slot] ^ value;
        if delta == 0 || delta & !ins.mask != 0 {
            return None;
        }
        *fuel = fuel.checked_sub(1)?;
        // Change only bits that differ. In particular, reclaim all unobserved bits
        // from this lane before subtracting an offset; carries then need no guessing.
        let flip = |a: usize, bits| Self {
            slot: a,
            value: values[a] ^ bits,
        };
        if matches!(ins.op, Op::Unary(UnOp::Not, _) | Op::Binary(BinOp::Or, ..))
            && let Some((a, n)) = super::weighted::rotation(p, slot)
        {
            let bits = binary(BinOp::RotR, delta, u64::from(n), ins.width) & ins.mask;
            return flip(a, bits).invert(p, values, fuel);
        }
        let next = match ins.op {
            Op::Symbol(s) => return (delta & !p.symbols[s].free == 0).then_some((s, value)),
            Op::Unary(UnOp::Not, a) | Op::Zext(a) => flip(a, delta),
            Op::Extract(a, lo) => flip(a, delta << lo),
            Op::Concat(hi, lo, lo_bits) => {
                let delta_lo = delta & p.ops[lo].mask;
                let delta_hi = delta >> lo_bits;
                if delta_lo != 0
                    && let Some(patch) = flip(lo, delta_lo).invert(p, values, fuel)
                {
                    return Some(patch);
                }
                if delta_hi != 0
                    && let Some(patch) = flip(hi, delta_hi).invert(p, values, fuel)
                {
                    return Some(patch);
                }
                return None;
            }
            Op::Select(c, t, e) => flip(if values[c] != 0 { t } else { e }, delta),
            Op::MixerRound(a, key) => {
                let pre = crate::prove::mixer::invert_round(value, key)?;
                Self {
                    slot: a,
                    value: pre,
                }
            }
            Op::MixerUnround(a, key) if key & 1 == 1 => Self {
                slot: a,
                value: crate::prove::mixer::eval_round(value, key),
            },
            Op::Binary(BinOp::Mul, a, b) => {
                if let Some(t) = self.product(p, values, fuel) {
                    t
                } else {
                    // On this assignment the other factor is a known word. A
                    // shared input can invalidate the proposal, never a verdict.
                    for (child, factor) in [(a, b), (b, a)] {
                        if !matches!(p.ops[child].op, Op::Constant(_))
                            && let Some(value) =
                                Self::quotient(value, values[factor], ins.mask, values[child])
                            && let Some(patch) =
                                (Self { slot: child, value }).invert(p, values, fuel)
                        {
                            return Some(patch);
                        }
                    }
                    return None;
                }
            }
            Op::Binary(op @ (BinOp::Xor | BinOp::Add | BinOp::Sub), orig_a, orig_b) => {
                let (a, b) = if matches!(p.ops[orig_b].op, Op::Symbol(_)) {
                    (orig_b, orig_a)
                } else {
                    (orig_a, orig_b)
                };
                for (child, other) in [(a, b), (b, a)] {
                    if matches!(p.ops[child].op, Op::Constant(_)) {
                        continue;
                    }
                    let target = match op {
                        BinOp::Xor => value ^ values[other],
                        BinOp::Add => value.wrapping_sub(values[other]) & ins.mask,
                        BinOp::Sub if child == orig_a => {
                            value.wrapping_add(values[orig_b]) & ins.mask
                        }
                        BinOp::Sub => values[orig_a].wrapping_sub(value) & ins.mask,
                        _ => unreachable!(),
                    };
                    if let Some(patch) = (Self {
                        slot: child,
                        value: target,
                    })
                    .invert(p, values, fuel)
                    {
                        return Some(patch);
                    }
                }
                return None;
            }
            Op::Binary(BinOp::Shl | BinOp::LShr, a, b)
                if matches!(p.ops[b].op, Op::Constant(_)) && values[b] < u64::from(ins.width) =>
            {
                let shift = values[b];
                if matches!(ins.op, Op::Binary(BinOp::Shl, ..)) {
                    if delta >> shift << shift != delta {
                        return None;
                    }
                    flip(a, delta >> shift)
                } else {
                    let bits = (delta << shift) & ins.mask;
                    if bits >> shift != delta {
                        return None;
                    }
                    flip(a, bits)
                }
            }
            Op::Binary(op @ (BinOp::RotL | BinOp::RotR), a, b)
                if matches!(p.ops[b].op, Op::Constant(_)) =>
            {
                let inverse = if op == BinOp::RotL {
                    BinOp::RotR
                } else {
                    BinOp::RotL
                };
                flip(a, binary(inverse, delta, values[b], ins.width) & ins.mask)
            }
            Op::Binary(op @ (BinOp::And | BinOp::Or), a, b) => {
                // Only flip bits that reach the output with the sibling held fixed.
                // This also follows a shift/OR rotation when the changed bits lie in one arm.
                for (child, other) in [(a, b), (b, a)] {
                    let blocked = if op == BinOp::And {
                        !values[other]
                    } else {
                        values[other]
                    };
                    if delta & blocked == 0
                        && !matches!(p.ops[child].op, Op::Constant(_))
                        && let Some(patch) = flip(child, delta).invert(p, values, fuel)
                    {
                        return Some(patch);
                    }
                }
                return None;
            }
            _ => return None,
        };
        next.invert(p, values, fuel)
    }
}

// The bounds are inclusive in the unsigned order after flipping `sign` (the
// sign bit for signed comparisons, zero otherwise). Only required comparisons
// belong here; comparisons inside negated conjunctions are not requirements.
pub(super) struct Interval {
    slot: usize,
    sign: u64,
    low: u64,
    high: u64,
    free: u64,
}

pub(super) fn intervals(p: &Program, terms: &[(usize, bool)]) -> Vec<Interval> {
    let mut result: Vec<Interval> = Vec::new();
    for &(i, want) in terms {
        let Op::Compare(op, a, b, width) = p.ops[i].op else {
            continue;
        };
        let sign = match op {
            CmpOp::Ult | CmpOp::Ule => 0,
            CmpOp::Slt | CmpOp::Sle => 1 << (width - 1),
            _ => continue,
        };
        let Some(Target { slot, value }) = Target::literal(p, a, b) else {
            continue;
        };
        let edge = value ^ sign;
        // x < c and !(c <= x) both impose a strict upper bound.
        let upper = (slot == a) == want;
        let strict = matches!(op, CmpOp::Ult | CmpOp::Slt) == want;
        let mask = p.ops[slot].mask;
        let (low, high) = if upper {
            let Some(high) = edge.checked_sub(u64::from(strict)) else {
                continue;
            };
            (0, high)
        } else {
            let Some(low) = edge.checked_add(u64::from(strict)) else {
                continue;
            };
            (low, mask)
        };
        if let Some(prev) = result.iter_mut().find(|r| r.slot == slot && r.sign == sign) {
            prev.low = prev.low.max(low);
            prev.high = prev.high.min(high);
        } else {
            let free = match p.ops[slot].op {
                Op::Symbol(s) => p.symbols[s].free,
                Op::Binary(op @ (BinOp::And | BinOp::Or), a, b) => {
                    Target::literal(p, a, b).map_or(mask, |t| {
                        if op == BinOp::And {
                            t.value
                        } else {
                            !t.value & mask
                        }
                    })
                }
                Op::Zext(a) => p.ops[a].mask,
                _ => mask,
            };
            result.push(Interval {
                slot,
                sign,
                low,
                high,
                free,
            });
        }
    }
    result.retain(|r| r.low <= r.high);
    result
}

// Least value >= bound whose fixed bits agree with the lane. At the highest
// fixed-bit mismatch we either already round up, or must carry into the
// nearest higher changeable zero bit. All lower changeable bits can be zero.
fn ceil_masked(bound: u64, lane: u64, free: u64) -> Option<u64> {
    let mismatch = (lane ^ bound) & !free;
    if mismatch == 0 {
        return Some(bound);
    }
    let through = u64::MAX >> mismatch.leading_zeros();
    let fixed = lane & !free;
    if (lane & through) > (bound & through) {
        Some((bound & free & !through) | fixed)
    } else {
        let higher = free & !bound & !through;
        if higher == 0 {
            return None;
        }
        let bump = higher.isolate_lowest_one();
        Some((bound & free & !(bump - 1)) | bump | fixed)
    }
}

impl Interval {
    pub(super) fn two_sided(&self, p: &Program) -> bool {
        self.low != 0 && self.high != p.ops[self.slot].mask
    }

    // If the word hides an addend with unit coefficient, moving that one
    // input by this distance can put the original word inside its interval.
    pub(super) fn offset(&self, values: &[u64]) -> Option<u64> {
        Some(self.target(values)?.value.wrapping_sub(values[self.slot]))
    }
    fn target(&self, values: &[u64]) -> Option<Target> {
        let lane = values[self.slot] ^ self.sign;
        let word = if lane < self.low {
            ceil_masked(self.low, lane, self.free)?
        } else if lane > self.high {
            // Complement reverses unsigned order; rounding up there is rounding down here.
            !ceil_masked(!self.high, !lane, self.free)?
        } else {
            return None;
        };
        (self.low..=self.high).contains(&word).then_some(Target {
            slot: self.slot,
            value: word ^ self.sign,
        })
    }
}

pub(super) enum Requirement {
    Value(Target),
    Equal(usize, usize),
}

/// Comparison labels like `(x ^ y) + c == 0` and `(y ^ z) == k` have to
/// be reached together. A component records each symbol's XOR distance
/// from an arbitrary anchor. These are sample proposals only, so contradictory
/// cycles can simply leave a label unsatisfied.
#[derive(Default)]
pub(super) struct XorLabels {
    groups: Vec<Vec<(usize, u64)>>,
}

impl XorLabels {
    pub(super) fn is_empty(&self) -> bool {
        self.groups.is_empty()
    }

    pub(super) fn collect(p: &Program, targets: impl Iterator<Item = Target>) -> Self {
        let mut labels = Self::default();
        let mut fuel = 192;
        let mut pending = Vec::new();
        for target in targets.take(64) {
            pending.push(target);
            while let Some(Target { slot, value }) = pending.pop() {
                if fuel == 0 {
                    return labels;
                }
                fuel -= 1;
                let ins = &p.ops[slot];
                let Op::Binary(op, a, b) = ins.op else {
                    continue;
                };
                if op == BinOp::Or && value == 0 {
                    pending.extend([a, b].map(|slot| Target { slot, value: 0 }));
                } else if let Some(t) = Target::literal(p, a, b) {
                    let value = match op {
                        BinOp::Add => value.wrapping_sub(t.value),
                        BinOp::Xor => value ^ t.value,
                        BinOp::Sub if a == t.slot => value.wrapping_add(t.value),
                        BinOp::Sub => t.value.wrapping_sub(value),
                        _ => continue,
                    };
                    pending.push(Target {
                        slot: t.slot,
                        value: value & ins.mask,
                    });
                } else if op == BinOp::Xor
                    && let (Op::Symbol(x), Op::Symbol(y)) = (&p.ops[a].op, &p.ops[b].op)
                    && x != y
                {
                    labels.link(*x, *y, value);
                }
            }
        }
        labels
    }

    fn link(&mut self, x: usize, y: usize, delta: u64) {
        let find = |s| {
            self.groups
                .iter()
                .enumerate()
                .find_map(|(i, group)| group.iter().find(|&&(k, _)| k == s).map(|&(_, v)| (i, v)))
        };
        match (find(x), find(y)) {
            (None, None) => self.groups.push(vec![(x, 0), (y, delta)]),
            (Some((i, d)), None) => self.groups[i].push((y, delta ^ d)),
            (None, Some((i, d))) => self.groups[i].push((x, delta ^ d)),
            (Some((i, a)), Some((j, b))) if i != j => {
                let more = self.groups.swap_remove(i.max(j));
                self.groups[i.min(j)].extend(more.into_iter().map(|(s, d)| (s, d ^ delta ^ a ^ b)));
            }
            _ => {}
        }
    }

    pub(super) fn seed(&self, p: &Program, assignment: &mut [u64], lane: Option<usize>) {
        for (i, group) in self.groups.iter().enumerate() {
            // Try each internal switch separately before combining them.
            if let Some(n) = lane
                && n % self.groups.len() != i
            {
                continue;
            }
            let mut base = assignment[group[0].0];
            for &(s, d) in group {
                let sym = &p.symbols[s];
                base = (base & sym.free) | ((sym.ones ^ d) & !sym.free);
            }
            for &(s, d) in group {
                let sym = &p.symbols[s];
                assignment[s] = sym.ones | ((base ^ d) & sym.free);
            }
        }
    }
}

impl Requirement {
    fn repair(&self, p: &Program, values: &[u64], fuel: &mut u8) -> Option<(usize, u64)> {
        match *self {
            Self::Value(t) => t.invert(p, values, fuel),
            Self::Equal(a, b) => {
                // Prefer a directly writable word to the inverse of a derived one.
                let (a, b) = if matches!(p.ops[b].op, Op::Symbol(_)) {
                    (b, a)
                } else {
                    (a, b)
                };
                Target {
                    slot: a,
                    value: values[b],
                }
                .invert(p, values, fuel)
                .or_else(|| {
                    Target {
                        slot: b,
                        value: values[a],
                    }
                    .invert(p, values, fuel)
                })
            }
        }
    }
}

/// Two correlated points for a required relation between nonliteral words. An
/// ordering can keep a useful small seed from being legal; distinct inputs can
/// have equal images under a conditional remapping.
pub(super) enum BoundaryPair {
    Ordered {
        lo: usize,
        hi: usize,
        gap: u64,
        sign: u64,
    },
    Remap {
        edge: Target,
        image: usize,
        peer: usize,
    },
}

impl BoundaryPair {
    pub(super) fn find(p: &Program, terms: &[(usize, bool)]) -> Option<Self> {
        let projection = |i: usize| match p.ops[i].op {
            Op::Symbol(_) => true,
            Op::Extract(a, _) => matches!(p.ops[a].op, Op::Symbol(_)),
            _ => false,
        };
        let (op, a, b, width, want) = terms.iter().find_map(|&(i, want)| {
            let Op::Compare(op, a, b, width) = p.ops[i].op else {
                return None;
            };
            if matches!(p.ops[a].op, Op::Constant(_)) || matches!(p.ops[b].op, Op::Constant(_)) {
                return None;
            }
            let usable = match op {
                CmpOp::Eq | CmpOp::Ne => {
                    (op == CmpOp::Ne) == want && projection(a) && projection(b)
                }
                _ => projection(a) || projection(b),
            };
            usable.then_some((op, a, b, width, want))
        })?;
        if !matches!(op, CmpOp::Eq | CmpOp::Ne) {
            let (lo, hi) = if want { (a, b) } else { (b, a) };
            let gap = u64::from(matches!(op, CmpOp::Ult | CmpOp::Slt) == want);
            let sign = if matches!(op, CmpOp::Slt | CmpOp::Sle) {
                1 << (width - 1)
            } else {
                0
            };
            return Some(Self::Ordered { lo, hi, gap, sign });
        }
        // For x != y, look for select(x < k, x, f(x)) (either polarity).
        // At the first boundary value taking the other arm, try y = f(x).
        p.ops.iter().enumerate().find_map(|(image, i)| {
            let Op::Select(c, t, e) = i.op else {
                return None;
            };
            let Op::Compare(op @ (CmpOp::Ult | CmpOp::Ule), l, r, _) = p.ops[c].op else {
                return None;
            };
            let mut edge = Target::literal(p, l, r)?;
            let raw = edge.slot;
            if (raw != t && raw != e) || (raw != a && raw != b) {
                return None;
            }
            // At equality Ule takes the true arm; Ult takes the false one.
            // If that's the identity arm, step across the boundary.
            if (op == CmpOp::Ule) == (raw == t) {
                edge.value = if (raw == l) == (raw == t) {
                    edge.value
                        .checked_add(1)
                        .filter(|v| *v <= p.ops[raw].mask)?
                } else {
                    edge.value.checked_sub(1)?
                };
            }
            Some(Self::Remap {
                edge,
                image,
                peer: if raw == a { b } else { a },
            })
        })
    }

    pub(super) fn point(
        &self,
        p: &Program,
        values: &[u64],
        assignment: &mut [u64],
        first: bool,
    ) -> Option<(usize, u64)> {
        match *self {
            Self::Ordered { .. } if first => {
                for (v, s) in assignment.iter_mut().zip(&p.symbols) {
                    *v = s.ones | (1 & s.free);
                }
                None
            }
            Self::Ordered { lo, hi, gap, sign } => {
                let (low, high) = (values[lo] ^ sign, values[hi] ^ sign);
                low.checked_add(gap)
                    .filter(|&v| v <= p.ops[hi].mask)
                    .and_then(|v| {
                        Target {
                            slot: hi,
                            value: v ^ sign,
                        }
                        .invert(p, values, &mut 16)
                    })
                    .or_else(|| {
                        Target {
                            slot: lo,
                            value: high.checked_sub(gap)? ^ sign,
                        }
                        .invert(p, values, &mut 16)
                    })
            }
            Self::Remap { edge, .. } if first => edge.invert(p, values, &mut 16),
            Self::Remap { image, peer, .. } => Target {
                slot: peer,
                value: values[image],
            }
            .invert(p, values, &mut 16),
        }
    }
}

pub(super) fn propose(
    p: &Program,
    values: &[u64],
    required: &[Requirement],
    ranges: &[Interval],
    cases: &[Target],
    round: usize,
) -> Option<(usize, u64)> {
    let mut fuel = 32;
    // Equality first, then a required interval. Internal case labels are a fallback:
    // they may select a different branch without improving the required conjuncts.
    fn candidates<T>(pool: &[T], round: usize) -> impl Iterator<Item = &T> {
        (0..pool.len().min(8)).map(move |off| &pool[(round + off) % pool.len()])
    }
    if let Some(patch) = candidates(required, round).find_map(|t| t.repair(p, values, &mut fuel)) {
        return Some(patch);
    }
    let mut weighted = None;
    for r in candidates(ranges, round) {
        if let Some(t) = r.target(values) {
            if let Some(patch) = t.invert(p, values, &mut fuel) {
                return Some(patch);
            }
            if r.sign == 0 && weighted.is_none() {
                weighted = Some(r);
            }
        }
    }
    weighted
        .and_then(|r| super::weighted::propose(p, values, r.slot, r.low, r.high, round))
        .or_else(|| candidates(cases, round).find_map(|&t| t.invert(p, values, &mut fuel)))
}

#[cfg(test)]
mod tests {
    use super::ceil_masked;

    #[test]
    fn masked_ceiling_matches_small_domains() {
        for free in 0..16u64 {
            for lane in 0..16 {
                for bound in 0..16 {
                    let expected = (bound..16).find(|&v| (v ^ lane) & !free == 0);
                    assert_eq!(ceil_masked(bound, lane, free), expected);
                }
            }
        }
        assert_eq!(ceil_masked(u64::MAX, 0, !1), None);
        assert_eq!(ceil_masked(1 << 63, u64::MAX, 0), Some(u64::MAX));
    }

    #[test]
    fn boundary_pairs_reach_legal_correlated_words() {
        use super::{BoundaryPair, Program};
        use crate::{Context, ParseOptions};

        for (relation, goal) in [
            ("x:64 + 11 <u y:64", "flag:8 == 1"),
            (
                "trunc<16>(x:32) != y:16",
                "let a = trunc<16>(x:32); let b = y:16; \
                 select(a <u 500, a, a - 27) == select(b <u 500, b, b - 27)",
            ),
            (
                "x:16 != y:16",
                "select(500:16 <=u x:16, x, x + 23) == select(500:16 <=u y:16, y, y + 23)",
            ),
        ] {
            let mut cx = Context::new();
            let q = cx.parse(goal, &ParseOptions::default()).unwrap();
            let r = cx.parse(relation, &ParseOptions::default()).unwrap();
            let (p, _) = Program::lower(&mut cx, q.index(), &[r.index()], 128).unwrap();
            let pair = BoundaryPair::find(&p, &[(p.constraints[0], true)]).unwrap();
            let mut words = vec![0; p.symbols.len()];
            let mut values = vec![0; p.ops.len()];
            p.evaluate_with(|s| words[s], &mut values);
            for first in [true, false] {
                if let Some((s, v)) = pair.point(&p, &values, &mut words, first) {
                    words[s] = v;
                }
                p.evaluate_with(|s| words[s], &mut values);
            }
            assert_eq!((values[p.goal], values[p.constraints[0]]), (1, 1));
        }
    }
}
