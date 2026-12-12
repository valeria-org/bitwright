//! Proof questions for a conjunction guarded by a shared Boolean multiplier.
//! The factor can itself depend on the other inputs. Replacing every use
//! by a constant is valid on that branch, even for dependent inputs.

use super::{Context, Error, IdMap, OpCode};
use crate::{BinOp, BitVec, CmpOp, UnOp};

#[derive(Clone, Copy, Debug)]
pub(super) struct Split {
    pub(super) proofs: [u32; 2],
    factor: u32,
    body: u32,
}

/// Upper bound on the number of significant unsigned bits. A small
/// structural analysis keeps eligibility independent of the facts cache
/// and of any caller assumptions. Unhandled operations use their width.
fn significant(cx: &Context, i: u32, bits: &IdMap<u32, u16>) -> u16 {
    let n = cx.node(i);
    match n.op {
        OpCode::Zext => bits[&n.a],
        OpCode::Extract => bits[&n.a].saturating_sub(n.b as u16).min(n.width),
        OpCode::LShr => match cx.const_val(n.b).and_then(|v| v.to_u64()) {
            Some(k) => bits[&n.a].saturating_sub(k.min(u64::from(n.width)) as u16),
            None => bits[&n.a],
        },
        OpCode::And => bits[&n.a].min(bits[&n.b]),
        OpCode::Or | OpCode::Xor => bits[&n.a].max(bits[&n.b]),
        OpCode::Select => bits[&n.b].max(bits[&n.c]),
        OpCode::Const => {
            n.width - crate::facts::known::leading_zeros(&cx.const_val(i).unwrap()) as u16
        }
        _ => n.width,
    }
}

fn branch(cx: &mut Context, root: u32, factor: u32, value: u64) -> Result<(u32, u32), Error> {
    let k = cx.mk_const(&BitVec::wrapping_from_u64(cx.width_of(factor), value))?;
    let mut map = IdMap::default();
    map.insert(factor, k);
    let result = cx.substitute_ids(&[root], &map)?[0];
    Ok((result, k))
}

/// Each proof is a sufficient condition for the corresponding branch
/// of the original predicate. A counterexample to a proof question
/// cannot be used to refute the original predicate.
pub(super) fn split(cx: &mut Context, root: u32) -> Result<Option<Split>, Error> {
    let n = cx.node(root);
    if n.width != 1
        || n.op != OpCode::Not
        || cx.node(n.a).op != OpCode::And
        || cx.meta[root as usize].ops >> (OpCode::Ext1o0 as u8) != 0
        || cx.meta[root as usize].ops & (1u128 << OpCode::Mul as u8) == 0
    {
        return Ok(None);
    }
    let body = n.a;
    let mut left = 1024u32;
    let Ok(order) = cx.try_post_order_ids(&[body], |_| false, &mut || {
        left = left.checked_sub(1).ok_or(())?;
        Ok::<_, ()>(())
    }) else {
        return Ok(None);
    };
    // At most 32 distinct clauses. A repeated sub-conjunction must not
    // cause exponential expansion while flattening the DAG.
    let mut seen = IdMap::default();
    let mut stack = vec![body];
    let mut clauses = Vec::new();
    while let Some(i) = stack.pop() {
        if seen.insert(i, ()).is_some() {
            continue;
        }
        let c = cx.node(i);
        if c.op == OpCode::And {
            stack.extend([c.a, c.b]);
        } else {
            if clauses.len() == 32 {
                return Ok(None);
            }
            clauses.push(i);
        }
    }
    if clauses.len() < 4 {
        return Ok(None);
    }

    let mut bits = IdMap::default();
    let mut used = IdMap::default();
    let mut factor = None;
    for &i in &order {
        bits.insert(i, significant(cx, i, &bits));
        let m = cx.node(i);
        if m.op == OpCode::Mul && m.width > 1 {
            for f in [m.a, m.b] {
                if bits[&f] <= 1
                    && !cx.is_const(f)
                    && used.insert(f, i).is_some_and(|old| old != i)
                    && factor.is_none_or(|old| cx.order(f, old).is_lt())
                {
                    factor = Some(f);
                }
            }
        }
    }
    let Some(factor) = factor else {
        return Ok(None);
    };
    // A bit per clause, propagated from users to operands. Retain the
    // clauses mentioning the factor and any that share inputs with them.
    // Dropping other conjuncts strengthens the negated proof question.
    let mut uses = IdMap::default();
    for (j, &i) in clauses.iter().enumerate() {
        uses.insert(i, 1u32 << j);
    }
    for &i in order.iter().rev() {
        if let Some(&m) = uses.get(&i) {
            for c in cx.node(i).children() {
                *uses.entry(c).or_default() |= m;
            }
        }
    }
    let anchors = uses[&factor];
    let mut keep = anchors;
    for &i in &order {
        if cx.node(i).op == OpCode::Sym && uses[&i] & anchors != 0 {
            keep |= uses[&i];
        }
    }
    let mut kept = clauses
        .iter()
        .enumerate()
        .filter_map(|(j, &i)| (keep & (1 << j) != 0).then_some(i));
    let Some(mut core) = kept.next() else {
        return Ok(None);
    };
    for e in kept {
        core = cx.c_bin(BinOp::And, core, e)?;
    }
    let mut proofs = [0; 2];
    for (v, p) in proofs.iter_mut().enumerate() {
        let (part, _) = branch(cx, core, factor, v as u64)?;
        *p = cx.c_un(UnOp::Not, part)?;
    }
    Ok(Some(Split {
        proofs,
        factor,
        body,
    }))
}

/// A proved branch is identically true. Guard the remaining branch
/// explicitly and include every original conjunct, even those omitted
/// from the sufficient proof questions.
pub(super) fn residual(
    cx: &mut Context,
    split: Split,
    proved: [bool; 2],
) -> Result<Option<u32>, Error> {
    let value = match proved {
        [false, false] => return Ok(None),
        [true, true] => return cx.mk_const_u64(1, 1).map(Some),
        [true, false] => 1,
        [false, true] => 0,
    };
    let (body, k) = branch(cx, split.body, split.factor, value)?;
    let guard = cx.c_cmp(CmpOp::Eq, split.factor, k)?;
    let inner = cx.c_bin(BinOp::And, guard, body)?;
    cx.c_un(UnOp::Not, inner).map(Some)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Expr, SymbolKey, Width};

    fn example(cx: &mut Context, bits: u16, left: bool, right: bool) -> Result<Expr, Error> {
        let w = Width::new(129)?;
        let x = cx.symbol(0u64, Width::W8)?;
        let g = cx.symbol(1u64, Width::W1)?;
        let h = cx.symbol(2u64, Width::W1)?;
        let low = cx.extract(x, 0, Width::new(bits)?)?;
        let f = cx.zext(low, w)?;
        let a = cx.constant(&BitVec::wrapping_from_u64(w, 3))?;
        let b = cx.constant(&BitVec::wrapping_from_u64(w, 5))?;
        let zero = cx.zero(w)?;
        let u = cx.mul(f, a)?;
        let v = cx.mul(f, b)?;
        let p = cx.eq(u, if left { a } else { zero })?;
        let q = cx.eq(v, if right { b } else { zero })?;
        let pq = cx.and(p, q)?;
        let gh = cx.and(g, h)?;
        let body = cx.and(pq, gh)?;
        cx.not(body)
    }

    #[test]
    fn keep_both_disconnected_guards_in_the_residual() -> Result<(), Error> {
        let mut cx = Context::new();
        for (left, right) in [(true, true), (false, false), (true, false)] {
            let root = example(&mut cx, 1, left, right)?;
            let s = split(&mut cx, root.index())?.unwrap();
            let proved = s
                .proofs
                .map(|p| cx.const_val(p) == Some(BitVec::one(Width::W1)));
            assert_eq!(proved, [left || right, !left || !right]);
            assert_eq!(residual(&mut cx, s, [false, false])?, None);
            let id = residual(&mut cx, s, proved)?.unwrap();
            let answer = cx.handle(id);
            for value in 0..8u64 {
                let env = [
                    (
                        SymbolKey::U64(0),
                        BitVec::wrapping_from_u64(Width::W8, value & 1),
                    ),
                    (
                        SymbolKey::U64(1),
                        BitVec::wrapping_from_u64(Width::W1, value >> 1),
                    ),
                    (
                        SymbolKey::U64(2),
                        BitVec::wrapping_from_u64(Width::W1, value >> 2),
                    ),
                ];
                let vals = cx.eval(&[root, answer], &env[..])?;
                assert_eq!(vals[0], vals[1]);
            }
        }
        Ok(())
    }

    #[test]
    fn a_second_live_factor_bit_prevents_the_split() -> Result<(), Error> {
        let mut cx = Context::new();
        let root = example(&mut cx, 2, true, true)?;
        assert!(split(&mut cx, root.index())?.is_none());
        Ok(())
    }
}
