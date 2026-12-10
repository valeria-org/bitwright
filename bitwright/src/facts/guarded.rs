//! Operand bounds that hold on one path through a selector tree.

use super::backward::backward;
use super::{Context, Facts, IdMap, OpCode, TOp};
use crate::BitVec;

/// Reuse the comparison backward transfer on the path decisions, without touching the
/// context's assumption overlay. The caller only uses these facts on this same path.
/// A contradiction or work cutoff may conservatively be handled by ignoring the bounds.
pub(super) fn bounds(
    cx: &Context,
    path: &[(u32, bool)],
    facts: impl Fn(u32) -> Option<Facts>,
    left: &mut usize,
) -> Option<IdMap<u32, Facts>> {
    let mut bounds = IdMap::default();
    for &(mut id, mut truth) in path {
        loop {
            *left = left.checked_sub(1)?;
            let result = Facts::constant(&BitVec::from_bool(truth));
            bounds.insert(id, result);
            let node = cx.node(id);
            if node.op == OpCode::Not {
                id = node.a;
                truth = !truth;
                continue;
            }
            if let Some(cmp) = node.op.as_cmp() {
                let operands = [node.a, node.b];
                let current = operands.map(|c| {
                    bounds
                        .get(&c)
                        .copied()
                        .or_else(|| facts(c))
                        .or_else(|| cx.const_val(c).map(|k| Facts::constant(&k)))
                        .unwrap_or_else(|| Facts::top(cx.width_of(c)))
                });
                let refined = backward(&TOp::Cmp(cmp), &result, &[&current[0], &current[1]])?;
                for ((c, old), restriction) in operands.into_iter().zip(current).zip(refined) {
                    if let Some(f) = restriction {
                        let new = old.meet(&f)?;
                        if new != old {
                            bounds.insert(c, new);
                        }
                    }
                }
            }
            break;
        }
    }
    Some(bounds)
}
