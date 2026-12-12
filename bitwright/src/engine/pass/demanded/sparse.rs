//! A whole-root pass for deep expressions with large sums of bitwise terms.
//! Each shared node is read under the union of its users' demands. A sum
//! needs only the prefix through its highest observed bit, including carries.

use super::{Counter, Fin, IdMap, PassKind, Runner, Step, Stop};
use crate::engine::dispatch::bit;
use crate::engine::pass::{bitpos_mba, linear_mba};
use crate::expr::{Context, OpCode};
use crate::facts::known::{bv_and, leading_zeros};
use crate::{BinOp, BitVec, UnOp};

pub(crate) fn worth_trying(r: &Runner<'_, '_>, cx: &Context, root: u32) -> bool {
    let meta = &cx.meta[root as usize];
    let needed = bit(OpCode::Mul) | bit(OpCode::Add) | bit(OpCode::Extract);
    meta.height >= 96
        && meta.ops & needed == needed
        && r.meter.left_in(|b| b.pass_work) >= 1 << 16
        && !r.quarantined_passes.contains(&PassKind::Demanded)
        && !r.quarantined_passes.contains(&PassKind::LinearMba)
        && r.hooks.is_none()
        && r.life.live_roots.len() == 1
}

/// Every bitwise term is a truth table for one output bit on up to six
/// word inputs, evaluated at all 64 assignments in one machine operation.
/// An opaque operand (even a non-uniform constant) is another input. No
/// independence assumption is needed since all assignments are covered.
#[derive(Default)]
struct Table {
    atoms: Vec<u32>,
    memo: IdMap<u32, u64>,
    weights: IdMap<u64, u64>,
    constant: u64,
    work: u64,
}

impl Table {
    fn boolean(&mut self, cx: &Context, i: u32, depth: usize) -> Option<u64> {
        if let Some(&v) = self.memo.get(&i) {
            return Some(v);
        }
        if depth == 0 || self.work >= 4096 {
            return None;
        }
        self.work += 1;
        let n = cx.node(i);
        let y = match n.op {
            OpCode::And => self.boolean(cx, n.a, depth - 1)? & self.boolean(cx, n.b, depth - 1)?,
            OpCode::Or => self.boolean(cx, n.a, depth - 1)? | self.boolean(cx, n.b, depth - 1)?,
            OpCode::Xor => self.boolean(cx, n.a, depth - 1)? ^ self.boolean(cx, n.b, depth - 1)?,
            OpCode::Not => !self.boolean(cx, n.a, depth - 1)?,
            _ => {
                let v = *[
                    0xaaaa_aaaa_aaaa_aaaa,
                    0xcccc_cccc_cccc_cccc,
                    0xf0f0_f0f0_f0f0_f0f0,
                    0xff00_ff00_ff00_ff00,
                    0xffff_0000_ffff_0000,
                    0xffff_ffff_0000_0000,
                ]
                .get(self.atoms.len())?;
                self.atoms.push(i);
                v
            }
        };
        self.memo.insert(i, y);
        Some(y)
    }

    /// Flatten only linear operations. A non-linear child is left opaque.
    fn read(&mut self, cx: &Context, root: u32) -> Option<()> {
        let mut stack = vec![(root, 1u64)];
        while let Some((i, scale)) = stack.pop() {
            if self.work >= 4096 {
                return None;
            }
            self.work += 1;
            let n = cx.node(i);
            match n.op {
                OpCode::Add | OpCode::Sub => {
                    stack.push((n.a, scale));
                    stack.push((
                        n.b,
                        if n.op == OpCode::Add {
                            scale
                        } else {
                            scale.wrapping_neg()
                        },
                    ));
                }
                OpCode::Neg => stack.push((n.a, scale.wrapping_neg())),
                OpCode::Mul if cx.is_const(n.b) => {
                    let k = cx.const_val(n.b)?.limbs()[0];
                    stack.push((n.a, scale.wrapping_mul(k)));
                }
                OpCode::Shl if cx.is_const(n.b) => {
                    let k = cx.const_val(n.b)?.limbs()[0];
                    if k < 64 {
                        stack.push((n.a, scale << k));
                    }
                }
                OpCode::Const => {
                    self.constant = self
                        .constant
                        .wrapping_add(scale.wrapping_mul(cx.const_val(i)?.limbs()[0]));
                }
                _ => {
                    let sig = self.boolean(cx, i, 48)?;
                    let v = self.weights.entry(sig).or_default();
                    *v = v.wrapping_add(scale);
                }
            }
        }
        Some(())
    }
}

fn weighted_sum(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    root: u32,
    m: &BitVec,
    remaining: &mut u64,
) -> Result<Option<u32>, Stop> {
    if *remaining < 4096 || cx.wid(root) > 64 {
        return Ok(None);
    }
    let mut tab = Table::default();
    let ok = tab.read(cx, root).is_some();
    *remaining -= tab.work;
    r.meter.charge(Counter::PassWork, tab.work)?;
    // A truncation and its zero extension look like a fresh atom to the
    // uniform table. Check the original bit positions before losing that
    // relation. An exact constant here can collapse the next sum during
    // this same bottom-up walk, even across intervening word arithmetic.
    // Reserve this extra work for budgets large enough to give a
    // 2,048-unit proof at most 1/128 of the configured pass work.
    if r.meter.limit.pass_work >= 1 << 18
        && tab.work >= 12
        && tab.atoms.iter().any(|&v| {
            cx.node(v).op == OpCode::Zext && cx.meta[v as usize].ops & bit(OpCode::Extract) != 0
        })
        && tab
            .atoms
            .iter()
            .any(|&v| !matches!(cx.node(v).op, OpCode::Zext | OpCode::Const))
    {
        let cfg = bitpos_mba::LinearConfig::default()
            .with_max_work((*remaining).min(2048))
            .with_max_nodes(128);
        let mut work = 0;
        let value = linear_mba::bitpos_constant(r, cx, root, &cfg, &mut work, &mut 0)?;
        *remaining -= work;
        if let Some(k) = value {
            return Ok(Some(
                r.build(cx, |cx| cx.mk_const_u64(m.width().bits(), k))?,
            ));
        }
    }
    if !ok || tab.weights.is_empty() || tab.work < 12 {
        return Ok(None);
    }
    let corners = 1usize << tab.atoms.len();
    let cost = (corners * (tab.weights.len() + tab.atoms.len())) as u64;
    if cost > *remaining {
        return Ok(None);
    }
    *remaining -= cost;
    r.meter.charge(Counter::PassWork, cost)?;
    let mut coeff = [0u64; 64];
    for (&sig, &scale) in &tab.weights {
        let mut bits = sig;
        while bits != 0 {
            let at = bits.trailing_zeros() as usize;
            if at >= corners {
                break;
            }
            coeff[at] = coeff[at].wrapping_add(scale);
            bits &= bits - 1;
        }
    }
    // Möbius inversion expresses the weight of each bit as a linear
    // combination of conjunctions. The empty conjunction is an all-ones
    // word, hence contributes minus its coefficient to the constant.
    for j in 0..tab.atoms.len() {
        for i in 0..corners {
            if i & (1 << j) != 0 {
                coeff[i] = coeff[i].wrapping_sub(coeff[i ^ (1 << j)]);
            }
        }
    }
    let width = m.width();
    let bits = u32::from(width.bits()) - leading_zeros(m);
    let mask = u64::MAX >> (64 - bits);
    let estimate: usize = coeff[1..corners]
        .iter()
        .enumerate()
        .filter(|(_, c)| **c & mask != 0)
        .map(|(i, _)| (i + 1).count_ones() as usize + 2)
        .sum();
    if estimate as u64 + 2 >= tab.work / 2 {
        return Ok(None);
    }
    let constant = tab.constant.wrapping_sub(coeff[0]) & mask;
    let mut acc = r.build(cx, |cx| cx.mk_const_u64(width.bits(), constant))?;
    for (i, &c) in coeff[..corners].iter().enumerate().skip(1) {
        let c = c & mask;
        if c == 0 {
            continue;
        }
        let mut term = tab.atoms[i.trailing_zeros() as usize];
        let mut rest = i & (i - 1);
        while rest != 0 {
            let next = tab.atoms[rest.trailing_zeros() as usize];
            term = r.build(cx, |cx| cx.c_bin(BinOp::And, term, next))?;
            rest &= rest - 1;
        }
        let scaled = r.build(cx, |cx| {
            let k = cx.mk_const_u64(width.bits(), c)?;
            cx.c_bin(BinOp::Mul, term, k)
        })?;
        acc = r.build(cx, |cx| cx.c_bin(BinOp::Add, acc, scaled))?;
    }
    Ok(Some(acc))
}

pub(crate) fn reduce(r: &mut Runner<'_, '_>, cx: &mut Context, root: u32) -> Result<Step, Stop> {
    let cap = super::super::region_cap(r).min(1024) * 8;
    let Some((order, read)) = super::demands_up_to(r, cx, root, cap as usize)? else {
        return Ok(Step::Normal(Fin::FINAL));
    };
    if order.len() < 256 {
        return Ok(Step::Normal(Fin::FINAL));
    }
    let mut nested = IdMap::default();
    for &i in &order {
        let n = cx.node(i);
        if matches!(n.op, OpCode::Add | OpCode::Sub) {
            nested.insert(n.a, ());
            nested.insert(n.b, ());
        }
    }
    r.meter.charge(Counter::PassWork, order.len() as u64 * 2)?;
    let before = cx.len() as u32;
    let mut remaining = (r.meter.left_in(|b| b.pass_work) / 6).min(1 << 15);
    let mut done = IdMap::default();
    for &i in &order {
        let Some(m) = read.get(&i) else { continue };
        let node = cx.node(i);
        if node.op.arity() == 0 {
            continue;
        }
        let mut kids = [node.a, node.b, node.c];
        let mut changed = false;
        for kid in kids.iter_mut().take(node.op.arity()) {
            if let Some(&j) = done.get(kid) {
                *kid = j;
                changed = true;
            }
        }
        let mut new = if changed {
            r.build(cx, |cx| cx.rebuild(i, kids))?
        } else {
            i
        };
        if m.is_zero() {
            new = r.build(cx, |cx| cx.mk_const(&BitVec::zero(m.width())))?;
        } else if matches!(node.op, OpCode::Add | OpCode::Sub)
            && !nested.contains_key(&i)
            && matches!(cx.node(new).op, OpCode::Add | OpCode::Sub)
            && let Some(s) = weighted_sum(r, cx, new, m, &mut remaining)?
        {
            new = s;
        } else if matches!(node.op, OpCode::And | OpCode::Or | OpCode::Xor)
            && let Some(k) = cx.const_val(node.b)
        {
            let child = kids[0];
            let hit = bv_and(m, &k);
            match node.op {
                OpCode::And if hit == *m => new = child,
                OpCode::Or | OpCode::Xor if hit.is_zero() => new = child,
                OpCode::Xor if hit == *m => new = r.build(cx, |cx| cx.c_un(UnOp::Not, child))?,
                OpCode::Or if hit == *m => new = node.b,
                OpCode::And if hit.is_zero() => {
                    new = r.build(cx, |cx| cx.mk_const(&BitVec::zero(m.width())))?
                }
                _ => {}
            }
        }
        if new != i {
            done.insert(i, new);
        }
    }
    let Some(&out) = done.get(&root) else {
        super::super::discard(r, cx, before);
        return Ok(Step::Normal(Fin::FINAL));
    };
    // The single-root gate means nothing else can keep a shared term alive.
    // We already know the exact original size, so charge and compare the
    // candidate once for the entire stage, even on a cached DAG-size hit.
    let cap = order.len() as u32 - 1;
    r.meter.charge(Counter::PassWork, order.len() as u64)?;
    if r.rewritten.contains_key(&(out, root))
        || !matches!(
            cx.dag_size_ids(&[out], cap, &mut || Ok::<_, Stop>(()))?,
            crate::Bounded::Exact(_)
        )
    {
        super::super::discard(r, cx, before);
        return Ok(Step::Normal(Fin::FINAL));
    }
    super::super::discard_but(r, cx, before, out);
    super::super::accept_candidate(r, cx, PassKind::Demanded, root, out, before, Fin::FINAL)
}
