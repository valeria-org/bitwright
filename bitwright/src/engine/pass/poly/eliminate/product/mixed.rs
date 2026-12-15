//! Rewrite whole pairs over opaque word factors. Keep both multiplicities:
//! a common factor of a premise cannot be canceled, even when it also
//! appears on both sides of the goal.
use super::{CLAUSES, Context, DEPTH, Link, OpCode, Trial};
use crate::hash::IdMap;

fn zero(cx: &Context, id: u32) -> bool {
    cx.const_val(id).is_some_and(|v| v.is_zero())
}

#[derive(Default)]
struct Factor {
    count: [i16; 2],
    owners: u16,
}

#[derive(Default)]
struct Factors {
    entries: IdMap<u32, Factor>,
    different: i16,
    unowned: i16,
    negative: bool,
    has_zero: bool,
}

impl Factors {
    fn adjust(&mut self, id: u32, side: usize, delta: i16) {
        let f = self.entries.entry(id).or_default();
        let c = &mut f.count;
        let before = i16::from(c[0] == c[1]);
        c[side] += delta;
        debug_assert!(c[side] >= 0);
        let change = before - i16::from(c[0] == c[1]);
        self.different += change;
        if f.owners == 0 {
            self.unowned += change;
        }
    }

    fn side(&self, [a, b]: [u32; 2]) -> Option<usize> {
        let x = self.entries.get(&a)?.count;
        let y = self.entries.get(&b)?.count;
        (0..2).find(|&side| x[side] > i16::from(a == b) && y[side] > 0)
    }

    fn read(&mut self, trial: &mut Trial, cx: &Context, root: u32, side: usize) -> Option<usize> {
        if zero(cx, root) {
            self.has_zero = true;
            return Some(0);
        }
        let mut stack = vec![root];
        let mut degree = 0;
        while let Some(id) = stack.pop() {
            trial.charge(1)?;
            let n = cx.node(id);
            if n.op == OpCode::Neg {
                trial.charge(1)?;
                self.negative ^= true;
                stack.push(n.a);
            } else if n.op == OpCode::Mul && self.entries.get(&id).is_none_or(|e| e.owners == 0) {
                trial.charge(1)?;
                stack.extend([n.a, n.b]);
            } else {
                degree += 1;
                if degree > CLAUSES {
                    return None;
                }
                self.adjust(id, side, 1);
            }
        }
        Some(degree)
    }
}

// In the ordinary polynomial reader, give the selected raw Neg atom
// value one and all other formal atoms zero. A product with a symbol
// or a depth-limited product factor then vanishes.
fn vanishes(cx: &Context, id: u32, depth: u8) -> bool {
    let n = cx.node(id);
    n.op == OpCode::Sym
        || zero(cx, id)
        || n.op == OpCode::Mul
            && (depth == 0 || vanishes(cx, n.a, depth - 1) || vanishes(cx, n.b, depth - 1))
}

pub(super) struct Plan {
    links: [Option<Link>; CLAUSES],
    pending: u16,
}

impl Plan {
    pub(super) fn read(cx: &Context, ids: &[u32], goals: u16) -> Option<Self> {
        if !goals.is_power_of_two() {
            return None;
        }
        let g = cx.node(ids[goals.trailing_zeros() as usize]);
        let (free, other) = if cx.node(g.a).op == OpCode::Neg {
            (g.a, g.b)
        } else {
            (g.b, g.a)
        };
        let n = cx.node(free);
        if n.op != OpCode::Neg
            || cx.node(n.a).op != OpCode::Mul
            || cx.meta[free as usize]
                .tree
                .max(cx.meta[other as usize].tree)
                > 4 * CLAUSES as u32
            || !vanishes(cx, other, DEPTH)
        {
            return None;
        }

        let mut links = [None; CLAUSES];
        let mut pending = 0u16;
        for (i, &id) in ids.iter().enumerate() {
            let eq = cx.node(id);
            if eq.op != OpCode::Eq || cx.wid(eq.a) != cx.wid(g.a) {
                continue;
            }
            let mut negative = false;
            let mut pair = |root| {
                // A zero side is a terminal only. An outer Neg different
                // from the free atom is itself a zero formal atom.
                if root == free {
                    return None;
                }
                if zero(cx, root) {
                    // A zero side contributes no factors, so this marker
                    // is never a source. Rewriting into it ends the proof.
                    return Some([root, root]);
                }
                Link::signed_pair(cx, root, &mut negative, |ids| {
                    ids.iter().any(|&id| cx.node(id).op == OpCode::Sym)
                })
            };
            links[i] = Some(Link {
                left: pair(eq.a)?,
                right: pair(eq.b)?,
                negative,
            });
            pending |= 1 << i;
        }
        (pending.count_ones() >= 2).then_some(Self { links, pending })
    }

    pub(super) fn prove(self, trial: &mut Trial, cx: &Context, ids: &[u32]) -> Option<Vec<usize>> {
        let mut pending = self.pending;
        // Six term nodes and four factor insertions per link.
        trial.charge(ids.len() + 10 * pending.count_ones() as usize)?;
        let mut factors = Factors::default();
        let mut shared = 0u16;
        for (i, link) in self.links.iter().enumerate() {
            if let Some(link) = link {
                if link.left.iter().any(|id| link.right.contains(id)) {
                    shared |= 1 << i;
                }
                for id in link.left.into_iter().chain(link.right) {
                    factors.entries.entry(id).or_default().owners |= 1 << i;
                }
            }
        }
        let mut used = trial.goals;
        let goal = cx.node(ids[used.trailing_zeros() as usize]);
        let a = factors.read(trial, cx, goal.a, 0)?;
        let b = factors.read(trial, cx, goal.b, 1)?;
        // Replacing a pair cannot change the degree or the multiplicity
        // of any factor absent from all links. A zero target is terminal.
        if !factors.has_zero && (a != b || factors.unowned != 0) {
            return None;
        }
        // A shared factor missing on both sides and supplied only by
        // this link can never enable it. If that link uniquely owns
        // an unmatched goal factor, no sequence of these steps closes.
        while shared != 0 && !factors.has_zero {
            trial.charge(5)?;
            let i = shared.trailing_zeros() as usize;
            shared &= shared - 1;
            let link = self.links[i]?;
            let blocked = link.left.iter().any(|id| {
                let f = &factors.entries[id];
                link.right.contains(id) && f.owners == 1 << i && f.count == [0, 0]
            });
            if blocked
                && link.left.into_iter().chain(link.right).any(|id| {
                    let f = &factors.entries[&id];
                    f.owners == 1 << i && f.count[0] != f.count[1]
                })
            {
                return None;
            }
        }
        while pending != 0 {
            let i = pending.trailing_zeros() as usize;
            pending &= pending - 1;
            let link = self.links[i]?;
            for (from, to) in [(link.left, link.right), (link.right, link.left)] {
                trial.charge(3)?;
                let Some(side) = factors.side(from) else {
                    continue;
                };
                trial.charge(8)?;
                used |= 1 << i;
                if zero(cx, to[0]) {
                    if factors.has_zero {
                        return Some((0..ids.len()).filter(|k| used & (1 << k) != 0).collect());
                    }
                    return None;
                }
                for id in from {
                    factors.adjust(id, side, -1);
                }
                for id in to {
                    factors.adjust(id, side, 1);
                    pending |= factors.entries[&id].owners & !used;
                }
                factors.negative ^= link.negative;
                if !factors.has_zero && !factors.negative && factors.different == 0 {
                    return Some((0..ids.len()).filter(|k| used & (1 << k) != 0).collect());
                }
                break;
            }
        }
        None
    }
}
