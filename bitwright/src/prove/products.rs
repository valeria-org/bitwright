//! Lower only the part of a modular product that a comparison or slice observes.
//! These plans are local to one postorder traversal. Only complete results at
//! the original consumer enter the persistent expression-to-bits map.

use super::aig::{Aig, FALSE, L, TRUE};
use super::blast::{self, Bits};
use super::lazy::{self, Records};
use crate::expr::{Context, Node, OpCode};
use crate::facts::known::{bv_not, low_mask, trailing_zeros};
use crate::hash::IdMap;

#[derive(Clone, Copy)]
enum Demand {
    Zero { invert: bool },
    Slice { start: usize, output: usize },
}

pub(super) struct Plan {
    product: u32,
    a: u32,
    b: u32,
    end: usize,
    demand: Demand,
}

/// One entry per multi-use multiply with at least one recognized consumer.
/// A zero test can inspect the factors directly, so only slices raise `end`.
#[derive(Default)]
pub(super) struct Shared {
    uses: u32,
    end: usize,
    prefix: Option<Bits>,
}

/// The value being compared with zero, and whether to invert the zero test.
fn zero_test(cx: &Context, n: Node) -> Option<(u32, bool)> {
    let literal = |id| cx.const_val(id).and_then(|v| v.to_u64());
    match n.op {
        OpCode::Eq | OpCode::Ne => {
            let input = if literal(n.b) == Some(0) {
                n.a
            } else if literal(n.a) == Some(0) {
                n.b
            } else {
                return None;
            };
            Some((input, n.op == OpCode::Ne))
        }
        OpCode::Ult if literal(n.a) == Some(0) => Some((n.b, true)),
        OpCode::Ult if literal(n.b) == Some(1) => Some((n.a, false)),
        OpCode::Ule if literal(n.a) == Some(1) => Some((n.b, true)),
        OpCode::Ule if literal(n.b) == Some(0) => Some((n.a, false)),
        _ => None,
    }
}

/// A low mask is a truncation followed by zero extension. Gaps in the
/// observed bits would invalidate a trailing-zero test.
fn masked(cx: &Context, n: Node) -> Option<(u32, usize)> {
    let (x, mask) = if let Some(k) = cx.const_val(n.b) {
        (n.a, k)
    } else {
        (n.b, cx.const_val(n.a)?)
    };
    let bits = trailing_zeros(&bv_not(&mask));
    (bits > 0 && low_mask(mask.width(), bits) == mask).then_some((x, bits as usize))
}

impl Plan {
    /// Visit consumers first. Skip a product only after accounting for *every*
    /// use in this traversal. Wrappers on the path must be private so two
    /// tests of the same wrapper cannot both claim its edge to the product.
    pub(super) fn find(
        cx: &Context,
        n: Node,
        fanout: &IdMap<u32, u32>,
        cached: &IdMap<u32, Bits>,
        skip: &mut IdMap<u32, ()>,
        shared: &mut IdMap<u32, Shared>,
    ) -> Option<Self> {
        let output = usize::from(n.width);
        let (mut id, mut end, demand) = match n.op {
            OpCode::Extract => {
                let start = n.b as usize;
                (n.a, start + output, Demand::Slice { start, output })
            }
            OpCode::And => {
                let (x, end) = masked(cx, n)?;
                (x, end, Demand::Slice { start: 0, output })
            }
            _ => {
                let (x, invert) = zero_test(cx, n)?;
                (x, usize::from(cx.wid(x)), Demand::Zero { invert })
            }
        };
        let mut wrappers = Vec::new();
        while !cached.contains_key(&id) {
            let node = cx.node(id);
            if node.op == OpCode::Mul {
                if matches!(demand, Demand::Slice { .. }) && end >= usize::from(node.width) {
                    return None;
                }
                skip.extend(wrappers.into_iter().map(|x| (x, ())));
                let uses = fanout[&id];
                if uses == 1 {
                    skip.insert(id, ());
                } else {
                    let group = shared.entry(id).or_default();
                    group.uses += 1;
                    if matches!(demand, Demand::Slice { .. }) {
                        group.end = group.end.max(end);
                    }
                    if group.uses == uses {
                        skip.insert(id, ());
                    }
                }
                return Some(Self {
                    product: id,
                    a: node.a,
                    b: node.b,
                    end,
                    demand,
                });
            }
            if !matches!(demand, Demand::Zero { .. }) || fanout[&id] != 1 {
                break;
            }
            // Each step preserves the question "are the low end bits zero?"
            // including modular negation and the sign fill of a narrower word.
            wrappers.push(id);
            id = match node.op {
                OpCode::Zext | OpCode::Sext | OpCode::Neg => node.a,
                OpCode::Extract if node.b == 0 => node.a,
                OpCode::And => {
                    let (x, bits) = masked(cx, node)?;
                    end = end.min(bits);
                    x
                }
                _ => return None,
            };
            end = end.min(usize::from(cx.wid(id)));
        }
        None
    }

    pub(super) fn lower(
        &self,
        g: &mut Aig,
        bits: &IdMap<u32, Bits>,
        carry_save: bool,
        shared: &mut IdMap<u32, Shared>,
        mut records: Option<&mut Records>,
    ) -> Bits {
        let factors = |end: usize| (&bits[&self.a][..end], &bits[&self.b][..end]);
        let mut build = |g: &mut Aig, end| {
            let (a, b) = factors(end);
            multiply(g, a, b, carry_save, records.as_deref_mut())
        };
        // An unrecognized use forced the full product. In that case all
        // consumers read it, including tests behind skipped private wrappers.
        let full = bits.get(&self.product);
        match self.demand {
            Demand::Zero { invert } => {
                let nz = if let Some(word) = full {
                    g.or_all(&word[..self.end])
                } else {
                    let (a, b) = factors(self.end);
                    nonzero(g, a, b)
                };
                vec![nz ^ u32::from(!invert)]
            }
            Demand::Slice { start, output } => {
                // Carries can reach this slice from below, never from above.
                let mut slice = if let Some(word) = full {
                    word[start..self.end].to_vec()
                } else if let Some(group) = shared.get_mut(&self.product) {
                    let word = group.prefix.get_or_insert_with(|| build(g, group.end));
                    word[start..self.end].to_vec()
                } else {
                    let mut word = build(g, self.end);
                    if start > 0 {
                        word.copy_within(start.., 0);
                    }
                    word
                };
                slice.resize(output, FALSE);
                slice
            }
        }
    }
}

/// The word-level canonical order may reverse when two inputs are truncated.
/// Orient by the actual bit vectors so a sliced product and an explicit
/// narrow multiply share partial products, compressor rows and carries.
pub(super) fn multiply(
    g: &mut Aig,
    a: &[L],
    b: &[L],
    carry_save: bool,
    records: Option<&mut Records>,
) -> Bits {
    let (a, b) = if a <= b { (a, b) } else { (b, a) };
    lazy::product(records, g, a, b, |g, a, b| {
        if carry_save {
            blast::mul_carry_save(g, a, b)
        } else {
            blast::mul(g, a, b)
        }
    })
}

/// Removing high zeros and copies of the previous bit cannot change the
/// location of the first set bit. This also handles sign-extended operands.
fn trim(mut word: &[L]) -> &[L] {
    while word.len() > 1 {
        let i = word.len() - 1;
        if word[i] != FALSE && word[i] != word[i - 1] {
            break;
        }
        word = &word[..i];
    }
    word
}

/// The lowest one in a product is at i+j, where i and j are the positions
/// of the lowest ones in the factors. Thus a W-bit product is nonzero iff
/// *some* two set bits have indices summing to less than W. Scan one word
/// backwards while growing the qualifying prefix of the other.
fn nonzero(g: &mut Aig, a: &[L], b: &[L]) -> L {
    let low = |bits: &[L]| bits.iter().take_while(|&&l| l == FALSE).count();
    let (i, j) = (low(a), low(b));
    let w = a.len().saturating_sub(i + j);
    if w == 0 {
        return FALSE;
    }
    let a = trim(&a[i..i + w]);
    let b = trim(&b[j..j + w]);
    if a[0] == TRUE {
        return g.or_all(b);
    }
    if b[0] == TRUE {
        return g.or_all(a);
    }
    if a == b {
        return g.or_all(&a[..a.len().min(w.div_ceil(2))]);
    }
    if a.len() + b.len() <= w + 1 {
        let x = g.or_all(a);
        let y = g.or_all(b);
        return g.and(x, y);
    }
    let mut prefix = g.or_all(&a[..w - b.len()]);
    let mut result = FALSE;
    for (j, &bit) in b.iter().enumerate().rev() {
        if let Some(&next) = a.get(w - 1 - j) {
            prefix = g.or(prefix, next);
        }
        let pair = g.and(prefix, bit);
        result = g.or(result, pair);
        if result == TRUE || g.refused_gate() {
            break;
        }
    }
    result
}
