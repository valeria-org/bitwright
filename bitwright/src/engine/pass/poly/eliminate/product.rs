//! Factor replacement for signed products and chains longer than the
//! polynomial expansion supports. Every equality is used at its own width.
mod mixed;

use super::{CLAUSES, Context, DEPTH, MAX_EQUATIONS, MAX_LEAVES, OpCode, Trial, bit};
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
    // Strip at most one sign from the product and each of its factors.
    // The opaque-factor planner must see the original children first.
    fn signed_pair(
        cx: &Context,
        root: u32,
        negative: &mut bool,
        accepts: impl FnOnce([u32; 2]) -> bool,
    ) -> Option<[u32; 2]> {
        let mut peel = |id| {
            let n = cx.node(id);
            if n.op == OpCode::Neg {
                *negative ^= true;
                n.a
            } else {
                id
            }
        };
        let n = cx.node(peel(root));
        if n.op != OpCode::Mul || !accepts([n.a, n.b]) {
            return None;
        }
        Some([peel(n.a), peel(n.b)])
    }

    fn read(cx: &Context, id: u32) -> Option<Self> {
        let eq = cx.node(id);
        let mut negative = false;
        let mut pair = |i| {
            let ids = Self::signed_pair(cx, i, &mut negative, |_| true)?;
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

struct Products {
    target: u32,
    links: [Option<Link>; CLAUSES],
    pending: u16,
}

impl Products {
    fn read(cx: &Context, ids: &[u32], goals: u16, ops: u128) -> Option<Self> {
        if !goals.is_power_of_two() {
            return None;
        }
        Self::for_target(cx, ids, ids[goals.trailing_zeros() as usize], ops)
    }

    fn for_target(cx: &Context, ids: &[u32], target: u32, ops: u128) -> Option<Self> {
        let goal = cx.node(target);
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
        Some(Self {
            target,
            links,
            pending,
        })
    }

    // The polynomial reader treats signs and depth-limited products as
    // opaque atoms. A factor on only one side of the goal needs a premise
    // containing that atom: otherwise setting it to zero and every other
    // formal atom to one satisfies the chosen rows but separates the sides.
    // This excludes an ordinary proof, never a concrete solution.
    fn beyond_polynomial(&self, cx: &Context, ids: &[u32]) -> bool {
        // A bounded header probe only. No polynomial, coefficient,
        // heap allocation or search branch is evaluated here.
        fn collect(
            cx: &Context,
            id: u32,
            depth: u8,
            side: u8,
            atoms: &mut [(u32, u8, u16)],
        ) -> Option<()> {
            let n = cx.node(id);
            if depth > 0 && n.op == OpCode::Mul {
                collect(cx, n.a, depth - 1, side, atoms)?;
                return collect(cx, n.b, depth - 1, side, atoms);
            }
            let slot = atoms.iter_mut().find(|e| e.1 == 0 || e.0 == id)?;
            slot.0 = id;
            slot.1 |= side;
            Some(())
        }
        let goal = cx.node(self.target);
        let mut atoms = [(0u32, 0u8, 0u16); MAX_LEAVES];
        if collect(cx, goal.a, DEPTH, 1, &mut atoms).is_none()
            || collect(cx, goal.b, DEPTH, 2, &mut atoms).is_none()
        {
            // The ordinary reader cannot construct this goal.
            return true;
        }
        for (i, &id) in ids.iter().enumerate() {
            if self.pending & (1 << i) == 0 {
                continue;
            }
            let mut mark = |key| {
                if let Some((_, _, owners)) = atoms.iter_mut().find(|e| e.0 == key) {
                    *owners |= 1 << i;
                }
            };
            let eq = cx.node(id);
            for root in [eq.a, eq.b] {
                let n = cx.node(root);
                if n.op == OpCode::Mul {
                    // Link::read accepted only signed symbols here.
                    mark(n.a);
                    mark(n.b);
                } else {
                    mark(root);
                }
            }
        }
        let mut required = 0u16;
        let mut occupied = 0;
        for &(_, sides, owners) in &atoms {
            if sides == 0 {
                break;
            }
            occupied += 1;
            if sides == 3 {
                continue;
            }
            if owners == 0 {
                return true;
            }
            if owners.is_power_of_two() {
                required |= owners;
            }
        }
        let count = required.count_ones();
        if count > MAX_EQUATIONS {
            return true;
        }
        // Each required row has at most four atoms and at least one
        // belongs to the goal. Skip the scan if even the worst case fits.
        if occupied + 3 * count as usize <= MAX_LEAVES {
            return false;
        }
        // Both searches retain the goal and every chosen row in one
        // leaf table on a successful path. Only forced rows count here.
        while required != 0 {
            let eq = cx.node(ids[required.trailing_zeros() as usize]);
            for id in [eq.a, eq.b] {
                if collect(cx, id, DEPTH, 3, &mut atoms).is_none() {
                    return true;
                }
            }
            required &= required - 1;
        }
        false
    }
}

impl Trial {
    fn read_product(
        &mut self,
        cx: &Context,
        root: u32,
        side: i16,
        degree_limit: usize,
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
                    if degree > degree_limit {
                        return None;
                    }
                    out.shift(i, side);
                }
            }
        }
        Some(degree)
    }

    pub(super) fn search_with_products(
        &mut self,
        cx: &Context,
        ids: &[u32],
        ops: u128,
    ) -> Option<Vec<usize>> {
        if self.left == 0 {
            return None;
        }
        let Some(plan) = Products::read(cx, ids, self.goals, ops) else {
            if ops & bit(OpCode::Neg) != 0
                && let Some(proof) = mixed::Plan::read(cx, ids, self.goals)
            {
                return proof.prove(self, cx, ids);
            }
            return self.search(cx, ids);
        };
        // Preserve the original search and cost whenever it can close
        // this goal. Only its unused allowance is available on a miss.
        let setup = ids.len() + 10 * plan.pending.count_ones() as usize;
        if self.left < setup as u64 || !plan.beyond_polynomial(cx, ids) {
            let result = self.search(cx, ids);
            if result.is_some() || self.exhausted || self.left == 0 || self.goals == 0 {
                return result;
            }
        }
        let used = self.replace_products(cx, plan, setup, CLAUSES)?;
        Some((0..ids.len()).filter(|k| used & (1 << k) != 0).collect())
    }

    /// Keep a full mask of product premises and index the one goal
    /// separately. No other trial can address this many assertions.
    pub(super) fn full_products(
        &mut self,
        cx: &Context,
        ids: &[u32],
        goal: usize,
        ops: u128,
    ) -> Option<Vec<usize>> {
        debug_assert_eq!(ids.len(), CLAUSES + 1);
        debug_assert_eq!(self.goals, 0);
        let setup = ids.len() + 10 * CLAUSES;
        if self.left < setup as u64 {
            return None;
        }
        let mut premises = [0; CLAUSES];
        premises[..goal].copy_from_slice(&ids[..goal]);
        premises[goal..].copy_from_slice(&ids[goal + 1..]);
        let plan = Products::for_target(cx, &premises, ids[goal], ops)?;
        if plan.pending != u16::MAX {
            return None;
        }
        let used = self.replace_products(cx, plan, setup, CLAUSES + 1)?;
        // Restore the original order, including a possible final goal.
        let mut core = vec![goal];
        for i in 0..CLAUSES {
            if used & (1 << i) != 0 {
                core.push(i + usize::from(i >= goal));
            }
        }
        core.sort_unstable();
        Some(core)
    }

    fn replace_products(
        &mut self,
        cx: &Context,
        plan: Products,
        setup: usize,
        degree_limit: usize,
    ) -> Option<u16> {
        let Products {
            target,
            links,
            mut pending,
        } = plan;
        let goal = cx.node(target);
        // Six signed term nodes and four index insertions per link.
        self.charge(setup)?;
        let mut d = Difference::default();
        let a = self.read_product(cx, goal.a, 1, degree_limit, &mut d)?;
        let b = self.read_product(cx, goal.b, -1, degree_limit, &mut d)?;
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
                    return Some(used);
                }
                break;
            }
        }
        None
    }
}
