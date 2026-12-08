//! Compiled probe evaluator, DAG inspection, and bit-affine shape analysis for [`crate::recover`].

use crate::error::Error;
use crate::expr::{Context, Expr, Node, OpCode};
use crate::facts::Assumptions;
use crate::hash::IdMap;
use crate::value::narrow;
use crate::{BitVec, FnEnv, SymbolKey, Width};

/// A 64-bit deterministic pseudo-random word (SplitMix64-style).
#[inline]
pub(crate) fn mix(a: u64, b: u64) -> u64 {
    let mut z = a
        .wrapping_mul(0x9e37_79b9_7f4a_7c15)
        .wrapping_add(b.wrapping_mul(0xbf58_476d_1ce4_e5b9))
        .wrapping_add(0x94d0_49bb_1331_11eb);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Low-`bits` bitmask for `bits <= 64` (returns `0` for `bits == 0`).
#[inline]
pub(crate) fn mask(bits: u32) -> u64 {
    if bits == 0 {
        0
    } else if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    }
}

/// Multiplicative inverse of an odd `a` modulo `2^64`.
#[inline]
pub(crate) fn inverse_odd(a: u64) -> u64 {
    debug_assert!(a & 1 == 1);
    let mut x = a;
    for _ in 0..6 {
        x = x.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(x)));
    }
    x
}

/// Resize `expr` to `to` via `trunc` or `zext` (or return unchanged when widths match).
pub(crate) fn resize_expr(cx: &mut Context, expr: Expr, to: Width) -> Result<Expr, Error> {
    let from = cx.width(expr)?;
    match from.bits().cmp(&to.bits()) {
        std::cmp::Ordering::Equal => Ok(expr),
        std::cmp::Ordering::Greater => cx.trunc(expr, to),
        std::cmp::Ordering::Less => cx.zext(expr, to),
    }
}

/// Metadata for one leaf input symbol of the target expression.
#[derive(Clone, Debug)]
pub(crate) struct InputVar {
    pub id: u32,
    pub expr: Expr,
    pub key: SymbolKey,
    pub width: Width,
    /// Sampled width (`width.bits().min(64)`).
    pub in_bits: u32,
    /// Bits allowed to vary (known-zero and known-one bits cleared).
    pub free_mask: u64,
    /// Bits fixed to 1 by declared or assumed `KnownBits`.
    pub fixed_ones: u64,
    /// Low-`in_bits` mask of bits that may ever be 1 (`free_mask | fixed_ones`).
    pub domain_mask: u64,
}

#[derive(Clone, Copy)]
enum ProgOp {
    Const(u128),
    Input(u16),
    Node(Node),
}

struct WordProg {
    ops: Vec<ProgOp>,
    widths: Vec<u16>,
    root_slot: usize,
    /// Map from arena node id -> slot index, for evaluating arbitrary internal nodes (`Range`).
    slots: IdMap<u32, usize>,
    regs: Vec<u128>,
}

impl WordProg {
    fn try_compile(cx: &Context, order: &[u32], sym_to_idx: &IdMap<u32, u16>) -> Option<Self> {
        let mut ops = Vec::with_capacity(order.len());
        let mut widths = Vec::with_capacity(order.len());
        let mut slots = IdMap::default();
        slots.reserve(order.len());
        for &id in order {
            let mut node = cx.node(id);
            if node.width > 128
                || node.op.is_fp()
                || node.op.is_arr()
                || node.op.as_ext().is_some()
                || node
                    .op
                    .as_bin()
                    .is_some_and(|op| !narrow::bin_supported(op, node.width))
            {
                return None;
            }
            let op = match node.op {
                OpCode::Const => ProgOp::Const(cx.const_val(id)?.to_u128()?),
                OpCode::Sym => ProgOp::Input(*sym_to_idx.get(&id)?),
                _ => {
                    let arity = node.op.arity();
                    if arity > 0 {
                        node.a = *slots.get(&node.a)? as u32;
                    }
                    if arity > 1 {
                        node.b = *slots.get(&node.b)? as u32;
                    }
                    if arity > 2 {
                        node.c = *slots.get(&node.c)? as u32;
                    }
                    ProgOp::Node(node)
                }
            };
            let idx = ops.len();
            slots.insert(id, idx);
            widths.push(node.width);
            ops.push(op);
        }
        let root_slot = ops.len().checked_sub(1)?;
        let regs = vec![0u128; ops.len()];
        Some(WordProg {
            ops,
            widths,
            root_slot,
            slots,
            regs,
        })
    }

    #[inline]
    fn run(&mut self, point: &[u64]) -> u64 {
        for i in 0..self.ops.len() {
            let v = match self.ops[i] {
                ProgOp::Const(c) => c,
                ProgOp::Input(idx) => {
                    let w = self.widths[i];
                    u128::from(point[idx as usize]) & narrow::mask(w)
                }
                ProgOp::Node(n) => {
                    let a = self.regs[n.a as usize];
                    match n.op {
                        OpCode::Zext => a,
                        OpCode::Sext => {
                            let wa = self.widths[n.a as usize];
                            (narrow::signed(a, wa) as u128) & narrow::mask(n.width)
                        }
                        OpCode::Extract => (a >> n.b) & narrow::mask(n.width),
                        OpCode::Concat => {
                            let b = self.regs[n.b as usize];
                            let wb = self.widths[n.b as usize];
                            (a << wb) | b
                        }
                        OpCode::Select => {
                            if a != 0 {
                                self.regs[n.b as usize]
                            } else {
                                self.regs[n.c as usize]
                            }
                        }
                        op => {
                            if let Some(u) = op.as_un() {
                                narrow::un(u, n.width, a)
                            } else if let Some(b) = op.as_bin() {
                                narrow::bin(b, n.width, a, self.regs[n.b as usize])
                            } else {
                                let wa = self.widths[n.a as usize];
                                u128::from(narrow::cmp(
                                    op.as_cmp().expect("cmp op"),
                                    wa,
                                    a,
                                    self.regs[n.b as usize],
                                ))
                            }
                        }
                    }
                }
            };
            self.regs[i] = v;
        }
        self.regs[self.root_slot] as u64
    }
}

/// Prepared probe context for black-box / grey-box recovery of a single expression.
pub(crate) struct Probe {
    pub root: Expr,
    pub root_id: u32,
    pub root_width: Width,
    pub root_bits: u32,
    pub root_mask: u64,
    pub order: Vec<u32>,
    pub inputs: Vec<InputVar>,
    pub any_input_gt_64: bool,
    pub has_mul: bool,
    /// True when `assumptions` is absent or consists solely of `KnownBits` on symbols
    /// (zero relational / range / compound predicate constraints).
    pub is_pure_known_bits: bool,
    pub evals_used: usize,
    evals_budget: usize,
    prog: Option<WordProg>,
}

impl Probe {
    /// Inspect `root` and compile a probe evaluator if `root` is within node/var/width bounds.
    /// Returns `Ok(None)` when `root` is ineligible (too large, too many inputs, arrays/FP/ext,
    /// or `root_width > 64`).
    pub(crate) fn build(
        cx: &mut Context,
        root: Expr,
        assumptions: Option<&Assumptions>,
        max_nodes: usize,
        max_vars: usize,
        max_evals: usize,
    ) -> Result<Option<Self>, Error> {
        let root_id = cx.id(root)?;
        let root_width = cx.width(root)?;
        let root_bits = u32::from(root_width.bits());
        if root_bits == 0 || root_bits > 64 {
            return Ok(None);
        }
        if cx.has_arrays(root_id) {
            return Ok(None);
        }

        // Collect topological post-order capped at `max_nodes`.
        let mut order = Vec::new();
        let mut seen = IdMap::<u32, u8>::default();
        let mut stack = vec![(root_id, false)];
        let mut sym_ids = Vec::new();
        let mut has_mul = false;

        while let Some((id, visited)) = stack.pop() {
            if visited {
                if seen.get(&id).copied() == Some(1) {
                    seen.insert(id, 2);
                    order.push(id);
                    if order.len() > max_nodes {
                        return Ok(None);
                    }
                }
                continue;
            }
            if seen.contains_key(&id) {
                continue;
            }
            let n = cx.node(id);
            if n.op.is_fp() || n.op.is_arr() || n.op.as_ext().is_some() {
                return Ok(None);
            }
            if n.op == OpCode::Mul {
                let is_shift_const = |cid: u32| -> bool {
                    cx.const_val(cid).and_then(|v| v.to_u64()).is_some_and(|k| {
                        let m = mask(u32::from(n.width).min(64));
                        (k & m).is_power_of_two() || (k.wrapping_neg() & m).is_power_of_two()
                    })
                };
                if !is_shift_const(n.a) && !is_shift_const(n.b) {
                    has_mul = true;
                }
            }
            if n.op == OpCode::Sym {
                sym_ids.push(id);
                if sym_ids.len() > max_vars {
                    return Ok(None);
                }
            }
            seen.insert(id, 1);
            stack.push((id, true));
            for c in n.children() {
                if !seen.contains_key(&c) {
                    stack.push((c, false));
                }
            }
        }

        // Deterministic symbol order.
        sym_ids.sort_by(|&a, &b| cx.order(a, b));
        sym_ids.dedup();
        if sym_ids.len() > max_vars {
            return Ok(None);
        }

        let mut sym_to_idx = IdMap::default();
        for (idx, &id) in sym_ids.iter().enumerate() {
            sym_to_idx.insert(id, idx as u16);
        }

        // Determine whether `assumptions` contains anything beyond pure `KnownBits` on symbols.
        let mut is_pure_known_bits = true;
        if let Some(a) = assumptions
            && !a.is_empty()
        {
            for (_, expr, facts) in a.constraints() {
                let Ok(eid) = cx.id(expr) else {
                    is_pure_known_bits = false;
                    break;
                };
                if cx.node(eid).op != OpCode::Sym {
                    is_pure_known_bits = false;
                    break;
                }
                let kb = facts.known();
                // Check whether `facts` adds any unsigned/signed range restriction beyond `kb`.
                let kb_facts = crate::Facts::from_known(kb);
                if facts != kb_facts {
                    is_pure_known_bits = false;
                    break;
                }
            }
        }

        let mut inputs = Vec::with_capacity(sym_ids.len());
        let mut any_input_gt_64 = false;
        for &id in &sym_ids {
            let expr = cx.handle(id);
            let width = cx.width(expr)?;
            let sym_idx = cx.node(id).a;
            let key = cx.symbols.entries[sym_idx as usize].key.clone();
            if width.bits() > 64 {
                any_input_gt_64 = true;
            }
            let in_bits = u32::from(width.bits()).min(64);
            let full = mask(in_bits);
            let (kz, ko) = if let Some(a) = assumptions {
                match cx.facts_under(expr, a)? {
                    Some((f, _)) => (
                        f.known().known_zero().limbs()[0] & full,
                        f.known().known_one().limbs()[0] & full,
                    ),
                    None => return Ok(None), // Infeasible assumptions.
                }
            } else {
                let f = cx.facts(expr)?;
                (
                    f.known().known_zero().limbs()[0] & full,
                    f.known().known_one().limbs()[0] & full,
                )
            };
            let free_mask = full & !(kz | ko);
            let fixed_ones = ko & full;
            inputs.push(InputVar {
                id,
                expr,
                key,
                width,
                in_bits,
                free_mask,
                fixed_ones,
                domain_mask: (free_mask | fixed_ones) & full,
            });
        }

        let prog = WordProg::try_compile(cx, &order, &sym_to_idx);

        Ok(Some(Probe {
            root,
            root_id,
            root_width,
            root_bits,
            root_mask: mask(root_bits),
            order,
            inputs,
            any_input_gt_64,
            has_mul,
            is_pure_known_bits,
            evals_used: 0,
            evals_budget: max_evals,
            prog,
        }))
    }

    #[inline]
    pub(crate) fn n_inputs(&self) -> usize {
        self.inputs.len()
    }

    /// True if all inputs have `fixed_ones == 0` (so `0` is a legal input point).
    #[inline]
    pub(crate) fn zero_is_legal(&self) -> bool {
        self.inputs.iter().all(|v| v.fixed_ones == 0)
    }

    /// Base point where every free bit is 0 and every known-1 bit is 1.
    pub(crate) fn base_zero_point(&self) -> Vec<u64> {
        self.inputs.iter().map(|v| v.fixed_ones).collect()
    }

    /// Project a raw value into input `i`'s legal `KnownBits` domain.
    #[inline]
    pub(crate) fn project(&self, i: usize, raw: u64) -> u64 {
        let v = &self.inputs[i];
        (raw & v.free_mask) | v.fixed_ones
    }

    /// Deterministic legal point drawn from `(seed, salt)`.
    pub(crate) fn sample_point(&self, seed: u64, salt: u64) -> Vec<u64> {
        (0..self.inputs.len())
            .map(|i| self.project(i, mix(seed, salt.wrapping_add(i as u64))))
            .collect()
    }

    /// Evaluate the root at `point` (low 64 bits of each input), returning `None` if evaluation
    /// budget is exhausted or evaluation fails.
    pub(crate) fn eval(&mut self, cx: &mut Context, point: &[u64]) -> Option<u64> {
        if self.evals_used >= self.evals_budget {
            return None;
        }
        self.evals_used += 1;
        if let Some(prog) = &mut self.prog {
            return Some(prog.run(point) & self.root_mask);
        }
        let inputs = &self.inputs;
        let env = FnEnv(|key: &SymbolKey, w: Width| {
            inputs
                .iter()
                .enumerate()
                .find(|(_, iv)| &iv.key == key && iv.width == w)
                .map(|(i, _)| BitVec::wrapping_from_u64(w, point[i]))
        });
        cx.eval(&[self.root], &env)
            .ok()?
            .first()
            .map(|bv| bv.limbs()[0] & self.root_mask)
    }

    /// Evaluate a list of internal arena nodes (all inside `self.order`) at `point`.
    pub(crate) fn eval_node_ids(
        &mut self,
        cx: &mut Context,
        node_ids: &[u32],
        point: &[u64],
    ) -> Option<Vec<u64>> {
        if self.evals_used >= self.evals_budget {
            return None;
        }
        self.evals_used += 1;
        if let Some(prog) = &mut self.prog {
            prog.run(point);
            let mut out = Vec::with_capacity(node_ids.len());
            for &nid in node_ids {
                let &slot = prog.slots.get(&nid)?;
                let m = mask(u32::from(prog.widths[slot]).min(64));
                out.push((prog.regs[slot] as u64) & m);
            }
            return Some(out);
        }
        let exprs: Vec<Expr> = node_ids.iter().map(|&id| cx.handle(id)).collect();
        let inputs = &self.inputs;
        let env = FnEnv(|key: &SymbolKey, w: Width| {
            inputs
                .iter()
                .enumerate()
                .find(|(_, iv)| &iv.key == key && iv.width == w)
                .map(|(i, _)| BitVec::wrapping_from_u64(w, point[i]))
        });
        let vals = cx.eval(&exprs, &env).ok()?;
        Some(
            vals.iter()
                .map(|bv| bv.limbs()[0] & mask(u32::from(bv.width().bits()).min(64)))
                .collect(),
        )
    }
}

/// Bit-affine shape of a DAG node (ported from `vulture`'s `ir_affine::shapes`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shape {
    Const,
    /// Each bit is a constant or a single input bit (possibly complemented).
    Bits,
    /// Low `m` bits are `k + Σ w_j * bit_j (mod 2^m)`.
    Affine(u32),
}

/// Returns `true` when `root` is provably an affine function of its input bits across its full
/// width (`<= 64` bits), meaning agreement on `base_zero_point` plus every single free unit bit
/// vector constitutes an exact whole-domain proof without SAT.
pub(crate) fn is_affine_in_bits(cx: &Context, root_id: u32, max_nodes: usize) -> bool {
    let root_w = u32::from(cx.wid(root_id));
    if root_w == 0 || root_w > 64 {
        return false;
    }
    let mut order = Vec::new();
    let mut seen = IdMap::<u32, u8>::default();
    let mut stack = vec![(root_id, false)];
    while let Some((id, visited)) = stack.pop() {
        if visited {
            if seen.get(&id).copied() == Some(1) {
                seen.insert(id, 2);
                order.push(id);
                if order.len() > max_nodes {
                    return false;
                }
            }
            continue;
        }
        if seen.contains_key(&id) {
            continue;
        }
        seen.insert(id, 1);
        stack.push((id, true));
        for c in cx.node(id).children() {
            if !seen.contains_key(&c) {
                stack.push((c, false));
            }
        }
    }

    let mut shapes = IdMap::<u32, Shape>::default();
    shapes.reserve(order.len());
    for id in order {
        let n = cx.node(id);
        let w = u32::from(n.width);
        if w == 0 || w > 128 {
            return false;
        }
        let shape = match n.op {
            OpCode::Const => Some(Shape::Const),
            OpCode::Sym => Some(Shape::Bits),
            _ => {
                let mut args = [(Shape::Const, 0u32); 3];
                let arity = n.op.arity();
                if arity > 3 {
                    return false;
                }
                let mut child_ids = [0u32; 3];
                if arity > 0 {
                    child_ids[0] = n.a;
                }
                if arity > 1 {
                    child_ids[1] = n.b;
                }
                if arity > 2 {
                    child_ids[2] = n.c;
                }
                for i in 0..arity {
                    let Some(&s) = shapes.get(&child_ids[i]) else {
                        return false;
                    };
                    args[i] = (s, u32::from(cx.wid(child_ids[i])));
                }
                let xs = &args[..arity];
                let consts = xs.iter().filter(|s| s.0 == Shape::Const).count();
                if consts == xs.len() {
                    Some(Shape::Const)
                } else {
                    let varying = xs.iter().map(|s| s.0).find(|&s| s != Shape::Const);
                    let konst_u64 = |cid: u32| cx.const_val(cid).and_then(|v| v.to_u64());
                    let k = match n.op {
                        OpCode::Shl | OpCode::LShr | OpCode::AShr => {
                            if arity >= 2 {
                                konst_u64(child_ids[1])
                            } else {
                                None
                            }
                        }
                        _ => (0..arity).find_map(|i| konst_u64(child_ids[i])),
                    };
                    let low = |&(s, aw): &(Shape, u32)| match s {
                        Shape::Affine(m) => m,
                        Shape::Bits | Shape::Const => aw,
                    };
                    let below = |m: u32, k: Option<u64>, f: fn(u64) -> u32| {
                        (w <= 64)
                            .then(|| k.map(|kv| Shape::Affine(m.min(f(kv & mask(w))))))
                            .flatten()
                    };
                    match (n.op, varying) {
                        (OpCode::Not, Some(Shape::Affine(m))) => Some(Shape::Affine(m.min(w))),
                        (OpCode::Not, s) => s,
                        (OpCode::Extract, Some(Shape::Bits)) => Some(Shape::Bits),
                        (OpCode::Extract, Some(Shape::Affine(m))) if n.b == 0 => {
                            Some(Shape::Affine(m.min(w)))
                        }
                        (OpCode::Zext | OpCode::Sext, Some(Shape::Bits)) => Some(Shape::Bits),
                        (OpCode::Zext | OpCode::Sext, Some(Shape::Affine(m))) => {
                            Some(Shape::Affine(m))
                        }
                        (OpCode::Shl, Some(Shape::Bits)) if k.is_some() => Some(Shape::Bits),
                        (OpCode::Shl, Some(Shape::Affine(m))) => k
                            .and_then(|s| u32::try_from(s).ok())
                            .filter(|&s| s < w)
                            .map(|s| Shape::Affine((m + s).min(w))),
                        (OpCode::LShr | OpCode::AShr, Some(Shape::Bits)) if k.is_some() => {
                            Some(Shape::Bits)
                        }
                        (OpCode::Neg | OpCode::Add | OpCode::Sub, _) => {
                            xs.iter().map(low).min().map(|m| Shape::Affine(m.min(w)))
                        }
                        (OpCode::Mul, _) if consts == 1 => {
                            xs.iter().map(low).min().map(|m| Shape::Affine(m.min(w)))
                        }
                        (OpCode::And | OpCode::Or | OpCode::Xor, Some(Shape::Bits))
                            if consts == 1 =>
                        {
                            Some(Shape::Bits)
                        }
                        (OpCode::And, Some(Shape::Affine(m))) if consts == 1 => {
                            below(m, k, u64::trailing_ones)
                        }
                        (OpCode::Or | OpCode::Xor, Some(Shape::Affine(m))) if consts == 1 => {
                            below(m, k, u64::trailing_zeros)
                        }
                        (OpCode::Concat, _)
                            if arity == 2
                                && matches!(xs[0].0, Shape::Bits | Shape::Const)
                                && matches!(xs[1].0, Shape::Bits | Shape::Const) =>
                        {
                            Some(Shape::Bits)
                        }
                        (OpCode::Bswap | OpCode::BitRev, Some(Shape::Bits)) => Some(Shape::Bits),
                        (OpCode::RotL | OpCode::RotR, Some(Shape::Bits))
                            if arity >= 2 && konst_u64(child_ids[1]).is_some() =>
                        {
                            Some(Shape::Bits)
                        }
                        _ => None,
                    }
                }
            }
        };
        let Some(shape) = shape else {
            return false;
        };
        shapes.insert(id, shape);
    }

    match shapes.get(&root_id) {
        Some(Shape::Const | Shape::Bits) => true,
        Some(&Shape::Affine(m)) => m >= root_w,
        None => false,
    }
}
