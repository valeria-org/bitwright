//! Factor replacement for signed products and chains longer than the
//! polynomial expansion supports. Every equality is used at its own width.
use super::{CLAUSES, Context, MAX_EQUATIONS, OpCode, Trial, bit};
use crate::hash::IdMap;

// Entries count unpaired occurrences: positive on the left, negative on
// the right. Removing equal factors from the goal strengthens the proof
// obligation. Neither side of a premise is ever canceled.
#[derive(Default)]
struct Difference {
    factors: IdMap<u32, i16>,
    negated: bool,
}

impl Difference {
    fn shift(&mut self, id: u32, amount: i16) {
        let n = self.factors.entry(id).or_default();
        *n += amount;
        if *n == 0 {
            self.factors.remove(&id);
        }
    }

    fn side(&self, pair: [u32; 2]) -> Option<i16> {
        let [a, b] = pair;
        let x = *self.factors.get(&a)?;
        let y = *self.factors.get(&b)?;
        (x.signum() == y.signum() && (a != b || x.unsigned_abs() >= 2)).then(|| x.signum())
    }

    fn solved(&self) -> bool {
        !self.negated && self.factors.is_empty()
    }
}

#[derive(Clone, Copy)]
struct Link {
    left: [u32; 2],
    right: [u32; 2],
    negative: bool,
}

impl Link {
    // At most an outer sign and one sign per factor. Shared factors
    // need a more general proof, since removing them may lose solutions.
    fn read(cx: &Context, id: u32) -> Option<Self> {
        let eq = cx.node(id);
        let mut negative = false;
        let mut peel = |i| {
            let n = cx.node(i);
            if n.op == OpCode::Neg {
                negative ^= true;
                n.a
            } else {
                i
            }
        };
        let mut pair = |i| {
            let n = cx.node(peel(i));
            if n.op != OpCode::Mul {
                return None;
            }
            let ids = [peel(n.a), peel(n.b)];
            ids.iter()
                .all(|&id| cx.node(id).op == OpCode::Sym)
                .then_some(ids)
        };
        let left = pair(eq.a)?;
        let right = pair(eq.b)?;
        if left.iter().any(|id| right.contains(id)) {
            return None;
        }
        Some(Self {
            left,
            right,
            negative,
        })
    }
}

impl Trial {
    fn read_product(
        &mut self,
        cx: &Context,
        root: u32,
        side: i16,
        out: &mut Difference,
    ) -> Option<usize> {
        let mut stack = vec![root];
        let mut degree = 0;
        while let Some(i) = stack.pop() {
            self.charge(1)?;
            let n = cx.node(i);
            match n.op {
                OpCode::Mul => {
                    self.charge(1)?;
                    stack.extend([n.a, n.b]);
                }
                OpCode::Neg => {
                    self.charge(1)?;
                    out.negated ^= true;
                    stack.push(n.a);
                }
                _ => {
                    degree += 1;
                    if degree > CLAUSES {
                        return None;
                    }
                    out.shift(i, side);
                }
            }
        }
        Some(degree)
    }

    pub(super) fn substitute_products(
        &mut self,
        cx: &Context,
        ids: &[u32],
        ops: u128,
    ) -> Option<Vec<usize>> {
        if self.left == 0 || !self.goals.is_power_of_two() {
            return None;
        }
        let goal = cx.node(ids[self.goals.trailing_zeros() as usize]);
        let a = cx.meta[goal.a as usize];
        let b = cx.meta[goal.b as usize];
        // An ordinary n-link chain has a product of n+1 factors at each
        // endpoint. A signed chain can need this path even when short.
        let signed = ops & bit(OpCode::Neg) != 0;
        let min_tree = if signed { 5 } else { 2 * MAX_EQUATIONS + 3 };
        let product = bit(OpCode::Sym) | bit(OpCode::Mul) | bit(OpCode::Neg);
        if a.tree.min(b.tree) < min_tree
            || a.tree.max(b.tree) > 4 * CLAUSES as u32
            || (a.ops | b.ops) & !product != 0
        {
            return None;
        }

        // Fixed-depth classification, at most two signed pairs per
        // equation. Declined shapes keep ordinary polynomial treatment.
        let mut links = [None; CLAUSES];
        let mut pending = 0u16;
        for (i, &id) in ids.iter().enumerate() {
            let n = cx.node(id);
            if n.op == OpCode::Eq && cx.wid(n.a) == cx.wid(goal.a) {
                links[i] = Some(Link::read(cx, id)?);
                pending |= 1 << i;
            }
        }
        if pending.count_ones() < 2 {
            return None;
        }
        // Six signed term nodes and four index insertions per link.
        self.charge(ids.len() + 10 * pending.count_ones() as usize)?;
        let mut d = Difference::default();
        let a = self.read_product(cx, goal.a, 1, &mut d)?;
        let b = self.read_product(cx, goal.b, -1, &mut d)?;
        if a != b || d.solved() {
            return None;
        }
        let mut owners = IdMap::<u32, u16>::default();
        for (i, link) in links.iter().enumerate() {
            if let Some(link) = link {
                for id in link.left.into_iter().chain(link.right) {
                    *owners.entry(id).or_default() |= 1 << i;
                }
            }
        }
        let mut used = self.goals;
        while pending != 0 {
            let i = pending.trailing_zeros() as usize;
            pending &= pending - 1;
            let link = links[i]?;
            for (from, to) in [(link.left, link.right), (link.right, link.left)] {
                self.charge(2)?;
                let Some(side) = d.side(from) else {
                    continue;
                };
                self.charge(7)?;
                used |= 1 << i;
                for id in from {
                    d.shift(id, -side);
                }
                for id in to {
                    d.shift(id, side);
                    // Only added factors can enable an earlier failed link.
                    pending |= owners[&id] & !used;
                }
                d.negated ^= link.negative;
                if d.solved() {
                    return Some((0..ids.len()).filter(|k| used & (1 << k) != 0).collect());
                }
                break;
            }
        }
        None
    }
}
