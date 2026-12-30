//! Search on bounded, machine-word integer DAGs. Complete ordered input enumeration can
//! prove a predicate; unsupported graphs and partial samples retain the bit-blast/SAT path.

use super::{Config, Model, SampleMode, sample, small_sample};
use crate::threads::Threads;
use crate::{
    Assumptions, BinOp, BitVec, CmpOp, Context, SymbolKey, UnOp, Width,
    expr::OpCode,
    fp::{FpFormat, FpOp, RoundingMode, node::Desc as FpDesc},
    hash::IdMap,
};

const MAX_NODES: usize = 4096;
const POST_SIMP_MAX_NODES: usize = 32_768;
const EARLY_ENUM_MAX_NODES: usize = 1 << 16;
const EARLY_ENUM_MAX_EVALS: u64 = 1 << 22;

#[derive(Clone, Copy)]
enum SlicePiece {
    Zero(u16),
    Slice(u32, u16, u16),
}

fn collect_wide_slice(
    cx: &Context,
    src: u32,
    lo: u32,
    len: u16,
    depth: u8,
    pieces: &mut Vec<SlicePiece>,
) -> bool {
    if len == 0 {
        return true;
    }
    if depth == 0 || pieces.len() >= 16 {
        return false;
    }
    let sn = cx.node(src);
    match sn.op {
        OpCode::Concat => {
            let w_lo = u32::from(cx.wid(sn.b));
            if lo >= w_lo {
                collect_wide_slice(cx, sn.a, lo - w_lo, len, depth - 1, pieces)
            } else if lo + u32::from(len) <= w_lo {
                collect_wide_slice(cx, sn.b, lo, len, depth - 1, pieces)
            } else {
                let len_lo = (w_lo - lo) as u16;
                let len_hi = len - len_lo;
                collect_wide_slice(cx, sn.b, lo, len_lo, depth - 1, pieces)
                    && collect_wide_slice(cx, sn.a, 0, len_hi, depth - 1, pieces)
            }
        }
        OpCode::Extract => collect_wide_slice(cx, sn.a, sn.b + lo, len, depth - 1, pieces),
        OpCode::LShr | OpCode::Shl => {
            // A word extracted across a shifted concatenation can straddle
            // either end. Emit pieces in order from low to high bits.
            let Some(amount) = cx.const_val(sn.b) else {
                return false;
            };
            let width = u32::from(sn.width);
            let shift = amount.to_u64().unwrap_or(u64::MAX).min(u64::from(width)) as u32;
            if sn.op == OpCode::Shl {
                let zeros = shift.saturating_sub(lo).min(u32::from(len)) as u16;
                if zeros != 0 {
                    pieces.push(SlicePiece::Zero(zeros));
                }
                collect_wide_slice(
                    cx,
                    sn.a,
                    lo.saturating_sub(shift),
                    len - zeros,
                    depth - 1,
                    pieces,
                )
            } else {
                let start = lo + shift;
                let used = width.saturating_sub(start).min(u32::from(len)) as u16;
                if !collect_wide_slice(cx, sn.a, start, used, depth - 1, pieces) {
                    return false;
                }
                if used != len {
                    pieces.push(SlicePiece::Zero(len - used));
                }
                true
            }
        }
        OpCode::Zext => {
            let w_in = u32::from(cx.wid(sn.a));
            if lo >= w_in {
                pieces.push(SlicePiece::Zero(len));
                true
            } else if lo + u32::from(len) <= w_in {
                collect_wide_slice(cx, sn.a, lo, len, depth - 1, pieces)
            } else {
                let len_lo = (w_in - lo) as u16;
                let ok = collect_wide_slice(cx, sn.a, lo, len_lo, depth - 1, pieces);
                pieces.push(SlicePiece::Zero(len - len_lo));
                ok
            }
        }
        _ => {
            if sn.width > 64 || lo + u32::from(len) > u32::from(sn.width) {
                return false;
            }
            pieces.push(SlicePiece::Slice(src, lo as u16, len));
            true
        }
    }
}

mod exhaust;
mod guard;
mod weighted;
pub(super) use exhaust::stripes_with;

pub(super) struct Trial {
    pub samples: u64,
    pub model: Option<Model>,
    pub complete: bool,
}

enum Op {
    Constant(u64),
    Symbol(usize),
    Unary(UnOp, usize),
    Binary(BinOp, usize, usize),
    Compare(CmpOp, usize, usize, u16),
    Zext(usize),
    Sext(usize, u16),
    Extract(usize, u16),
    Concat(usize, usize, u16),
    Select(usize, usize, usize),
    MixerRound(usize, u64),
    MixerUnround(usize, u64),
    Fp(FpDesc, [usize; 3], u8, u16),
}

struct Instruction {
    op: Op,
    width: u16,
    mask: u64,
}

struct Symbol {
    key: SymbolKey,
    width: Width,
    ones: u64,
    free: u64,
    pruned: u64,
    unknown: Vec<(u16, u32)>,
    fp_format: Option<FpFormat>,
}

struct Program {
    ops: Vec<Instruction>,
    symbols: Vec<Symbol>,
    inputs: u32,
    goal: usize,
    constraints: Vec<usize>,
    word_groups: Vec<Vec<u32>>,
}

fn mask(width: u16) -> u64 {
    u64::MAX >> (64 - width)
}

fn signed(value: u64, width: u16) -> i64 {
    if value >> (width - 1) & 1 != 0 {
        (value | !mask(width)) as i64
    } else {
        value as i64
    }
}

/// How a 1-bit value is true over the bits of its inputs it reads (see [`guard_truth`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum GuardTruth {
    /// At no assignment (`false`) or at every one (`true`).
    Constant(bool),
    /// At exactly one assignment (`true`), or at every one but one (`false`): that assignment,
    /// as each symbol whose bits are read with those bits and their values there.
    Point(bool, Vec<(SymbolKey, u64, u64)>),
}

/// What the 1-bit `goal` is over every assignment of the bits `read` gives of each symbol
/// (a symbol it gives none of is read whole; its other bits are taken as the declared ones,
/// else 0, so `read` must cover every bit `goal` depends on), with the cost: assignments inspected
/// times the program's instructions. The outer `None` means no census ran; the inner `None`
/// means it ran and ruled out both a constant and a point.
pub(crate) fn guard_truth(
    cx: &mut Context,
    goal: u32,
    read: &dyn Fn(&SymbolKey) -> Option<u64>,
    max_inputs: u8,
    work: u64,
) -> Option<(Option<GuardTruth>, u64)> {
    if cx.wid(goal) != 1 {
        return None;
    }
    let (mut program, _) = Program::lower(cx, goal, &[], MAX_NODES)?;
    for symbol in &mut program.symbols {
        if let Some(m) = read(&symbol.key) {
            symbol.free &= m;
        }
    }
    program.number_inputs();
    if program.inputs > u32::from(max_inputs) {
        return None;
    }
    let cost = (1u64 << program.inputs).saturating_mul(program.ops.len().max(1) as u64);
    if cost > work {
        return None;
    }
    let census = program.census(max_inputs)?;
    let point = |index: u64, holds: bool| {
        let values = program.assignment(index);
        let fields = (program.symbols.iter().zip(values))
            .filter(|(s, _)| s.free != 0)
            .map(|(s, v)| (s.key.clone(), s.free, v & s.free))
            .collect();
        GuardTruth::Point(holds, fields)
    };
    let cost = (census.trues + census.falses) * program.ops.len() as u64;
    let truth = match census {
        exhaust::Census { trues: 0, .. } => GuardTruth::Constant(false),
        exhaust::Census { falses: 0, .. } => GuardTruth::Constant(true),
        exhaust::Census {
            trues: 1,
            first_true,
            ..
        } => point(first_true, true),
        exhaust::Census {
            falses: 1,
            first_false,
            ..
        } => point(first_false, false),
        _ => return Some((None, cost)),
    };
    Some((Some(truth), cost))
}

impl Program {
    #[cfg(test)]
    fn compile(
        cx: &mut Context,
        goal: u32,
        constraints: &[u32],
        assumptions: Option<&Assumptions>,
    ) -> Option<Self> {
        Self::compile_with_limit(cx, goal, constraints, assumptions, MAX_NODES)
    }

    fn compile_with_limit(
        cx: &mut Context,
        goal: u32,
        constraints: &[u32],
        assumptions: Option<&Assumptions>,
        limit: usize,
    ) -> Option<Self> {
        let (mut program, slots) = Self::lower(cx, goal, constraints, limit)?;
        if assumptions.is_some() || !program.constraints.is_empty() {
            program.fix_scoped_bits(assumptions, &slots, limit)?;
        }
        program.prune_demanded_bits();
        program.number_inputs();
        Some(program)
    }

    /// Reverse-topological backward demanded-bits pass over `self.ops`, clearing free bits of
    /// symbols that cannot affect `self.goal` or any constraint in `self.constraints`.
    /// Must run AFTER `fix_scoped_bits` and BEFORE `number_inputs`.
    fn prune_demanded_bits(&mut self) {
        let len = self.ops.len();
        if len == 0 || self.symbols.is_empty() {
            return;
        }
        let mut dem = vec![0u64; len];
        dem[self.goal] = self.ops[self.goal].mask;
        for &c in &self.constraints {
            dem[c] |= self.ops[c].mask;
        }
        let mut sym_dem = vec![0u64; self.symbols.len()];
        for i in (0..len).rev() {
            let dn = dem[i] & self.ops[i].mask;
            if dn == 0 {
                continue;
            }
            let w = self.ops[i].width;
            let op_mask = self.ops[i].mask;
            match self.ops[i].op {
                Op::Constant(_) => {}
                Op::Symbol(s) => sym_dem[s] |= dn,
                Op::Unary(UnOp::Not, a) => dem[a] |= dn,
                Op::Unary(UnOp::Neg, a) => dem[a] |= low_prefix_u64(dn) & op_mask,
                Op::Unary(UnOp::Bswap, a) if w.is_multiple_of(8) => {
                    dem[a] |= (dn.swap_bytes() >> (64 - u32::from(w))) & self.ops[a].mask;
                }
                Op::Unary(UnOp::BitRev, a) => {
                    dem[a] |= (dn.reverse_bits() >> (64 - u32::from(w))) & self.ops[a].mask;
                }
                Op::Unary(_, a) => dem[a] |= self.ops[a].mask,
                Op::Binary(BinOp::Xor, a, b) => {
                    dem[a] |= dn;
                    dem[b] |= dn;
                }
                Op::Binary(BinOp::And, a, b) => match (&self.ops[a].op, &self.ops[b].op) {
                    (Op::Constant(c), _) => dem[b] |= dn & *c,
                    (_, Op::Constant(c)) => dem[a] |= dn & *c,
                    _ => {
                        dem[a] |= dn;
                        dem[b] |= dn;
                    }
                },
                Op::Binary(BinOp::Or, a, b) => match (&self.ops[a].op, &self.ops[b].op) {
                    (Op::Constant(c), _) => dem[b] |= dn & !*c,
                    (_, Op::Constant(c)) => dem[a] |= dn & !*c,
                    _ => {
                        dem[a] |= dn;
                        dem[b] |= dn;
                    }
                },
                Op::Binary(BinOp::Add | BinOp::Sub, a, b) => {
                    let lo = low_prefix_u64(dn) & op_mask;
                    dem[a] |= lo;
                    dem[b] |= lo;
                }
                Op::Binary(BinOp::Mul, a, b) => {
                    let top = 64 - dn.leading_zeros();
                    match (&self.ops[a].op, &self.ops[b].op) {
                        (Op::Constant(c), _) => {
                            let cv = *c & op_mask;
                            if cv != 0 {
                                let tz = cv.trailing_zeros();
                                if tz < top {
                                    dem[b] |= mask((top - tz) as u16) & self.ops[b].mask;
                                }
                            }
                        }
                        (_, Op::Constant(c)) => {
                            let cv = *c & op_mask;
                            if cv != 0 {
                                let tz = cv.trailing_zeros();
                                if tz < top {
                                    dem[a] |= mask((top - tz) as u16) & self.ops[a].mask;
                                }
                            }
                        }
                        _ => {
                            let lo = low_prefix_u64(dn) & op_mask;
                            dem[a] |= lo;
                            dem[b] |= lo;
                        }
                    }
                }
                Op::Binary(BinOp::Shl, a, b) => {
                    if let Op::Constant(s) = self.ops[b].op {
                        if s < u64::from(w) {
                            dem[a] |= (dn >> s) & self.ops[a].mask;
                        }
                    } else {
                        dem[a] |= self.ops[a].mask;
                        dem[b] |= self.ops[b].mask;
                    }
                }
                Op::Binary(BinOp::LShr, a, b) => {
                    if let Op::Constant(s) = self.ops[b].op {
                        if s < u64::from(w) {
                            dem[a] |= (dn << s) & self.ops[a].mask;
                        }
                    } else {
                        dem[a] |= self.ops[a].mask;
                        dem[b] |= self.ops[b].mask;
                    }
                }
                Op::Binary(BinOp::AShr, a, b) => {
                    if let Op::Constant(s) = self.ops[b].op {
                        let am = self.ops[a].mask;
                        if s == 0 {
                            dem[a] |= dn & am;
                        } else if s >= u64::from(w) {
                            dem[a] |= (1u64 << (w - 1)) & am;
                        } else {
                            let sign = if (dn >> (u64::from(w) - s)) != 0 {
                                1u64 << (w - 1)
                            } else {
                                0
                            };
                            dem[a] |= ((dn << s) | sign) & am;
                        }
                    } else {
                        dem[a] |= self.ops[a].mask;
                        dem[b] |= self.ops[b].mask;
                    }
                }
                Op::Binary(BinOp::RotL | BinOp::RotR, a, b) => {
                    if let Op::Constant(s) = self.ops[b].op {
                        let r = (s % u64::from(w)) as u32;
                        let am = self.ops[a].mask;
                        if r == 0 {
                            dem[a] |= dn & am;
                        } else if matches!(self.ops[i].op, Op::Binary(BinOp::RotL, _, _)) {
                            dem[a] |= ((dn >> r) | (dn << (u32::from(w) - r))) & am;
                        } else {
                            dem[a] |= ((dn << r) | (dn >> (u32::from(w) - r))) & am;
                        }
                    } else {
                        dem[a] |= self.ops[a].mask;
                        dem[b] |= self.ops[b].mask;
                    }
                }
                Op::Binary(BinOp::Pdep, a, b) => {
                    if let Op::Constant(m) = self.ops[b].op {
                        dem[a] |= binary(BinOp::Pext, dn, m, w) & self.ops[a].mask;
                    } else {
                        dem[a] |= self.ops[a].mask;
                        dem[b] |= self.ops[b].mask;
                    }
                }
                Op::Binary(BinOp::Pext, a, b) => {
                    if let Op::Constant(m) = self.ops[b].op {
                        dem[a] |= binary(BinOp::Pdep, dn, m, w) & self.ops[a].mask;
                    } else {
                        dem[a] |= self.ops[a].mask;
                        dem[b] |= self.ops[b].mask;
                    }
                }
                Op::Binary(_, a, b) => {
                    dem[a] |= self.ops[a].mask;
                    dem[b] |= self.ops[b].mask;
                }
                Op::Compare(_, a, b, _) => {
                    dem[a] |= self.ops[a].mask;
                    dem[b] |= self.ops[b].mask;
                }
                Op::Zext(a) => dem[a] |= dn & self.ops[a].mask,
                Op::Sext(a, wa) => {
                    let am = self.ops[a].mask;
                    let sign = if (dn & !am) != 0 { 1u64 << (wa - 1) } else { 0 };
                    dem[a] |= (dn & am) | sign;
                }
                Op::Extract(a, lo) => {
                    if lo < 64 {
                        dem[a] |= (dn << lo) & self.ops[a].mask;
                    }
                }
                Op::Concat(hi, lo, lw) => {
                    dem[lo] |= dn & self.ops[lo].mask;
                    if lw < 64 {
                        dem[hi] |= (dn >> lw) & self.ops[hi].mask;
                    }
                }
                Op::Select(c, t, e) => {
                    dem[c] |= 1;
                    dem[t] |= dn;
                    dem[e] |= dn;
                }
                Op::MixerRound(a, _) | Op::MixerUnround(a, _) => dem[a] |= self.ops[a].mask,
                Op::Fp(_, args, arity, _) => {
                    for &arg in args.iter().take(usize::from(arity)) {
                        dem[arg] |= self.ops[arg].mask;
                    }
                }
            }
        }
        for (sym, dm) in self.symbols.iter_mut().zip(sym_dem) {
            sym.pruned = sym.free & !dm;
            sym.free &= dm;
        }
    }

    /// Gives each free bit of each symbol its coordinate in an assignment index.
    fn number_inputs(&mut self) {
        // Coordinate streams are used by ordered and bit-sliced sampling, never by
        // guard sampling, which supplies one complete word per symbol.
        for symbol in &mut self.symbols {
            let mut free = symbol.free;
            symbol.unknown.reserve_exact(free.count_ones() as usize);
            while free != 0 {
                symbol
                    .unknown
                    .push((free.trailing_zeros() as u16, self.inputs));
                self.inputs += 1;
                free &= free - 1;
            }
        }
    }

    fn lower(
        cx: &mut Context,
        goal: u32,
        constraints: &[u32],
        limit: usize,
    ) -> Option<(Self, IdMap<u32, usize>)> {
        let mut visited = 0usize;
        let mut seen: IdMap<u32, ()> = IdMap::default();
        let mut wide_extracts: IdMap<u32, Vec<SlicePiece>> = IdMap::default();
        let mut order: Vec<u32> = Vec::new();
        let mut stack: Vec<(u32, bool)> = Vec::new();
        for &c in constraints.iter().rev() {
            stack.push((c, false));
        }
        stack.push((goal, false));
        while let Some((id, expanded)) = stack.pop() {
            if expanded {
                order.push(id);
                continue;
            }
            if seen.contains_key(&id) {
                continue;
            }
            if visited >= limit {
                return None;
            }
            visited += 1;
            let node = cx.node(id);
            if node.width > 64 {
                return None;
            }
            seen.insert(id, ());
            stack.push((id, true));
            if node.op == OpCode::Extract && cx.wid(node.a) > 64 {
                let mut pieces = Vec::new();
                if !collect_wide_slice(cx, node.a, node.b, node.width, 16, &mut pieces)
                    || pieces.is_empty()
                {
                    return None;
                }
                for p in pieces.iter().rev() {
                    if let SlicePiece::Slice(leaf, _, _) = *p
                        && !seen.contains_key(&leaf)
                    {
                        stack.push((leaf, false));
                    }
                }
                wide_extracts.insert(id, pieces);
                continue;
            }
            let mut kids = [0u32; 3];
            let mut klen = 0usize;
            for c in node.children() {
                kids[klen] = c;
                klen += 1;
            }
            for &c in kids[..klen].iter().rev() {
                if !seen.contains_key(&c) {
                    stack.push((c, false));
                }
            }
        }
        let mut slots = IdMap::default();
        let mut ops = Vec::with_capacity(order.len());
        let mut symbols = Vec::new();
        for id in order {
            let node = cx.node(id);
            let width = node.width;
            if width > 64 {
                return None;
            }
            if let Some(pieces) = wide_extracts.get(&id) {
                let mut acc: Option<(usize, u16)> = None;
                for &piece in pieces {
                    let (part_slot, part_w) = match piece {
                        SlicePiece::Zero(pw) => {
                            let s = ops.len();
                            ops.push(Instruction {
                                op: Op::Constant(0),
                                width: pw,
                                mask: mask(pw),
                            });
                            (s, pw)
                        }
                        SlicePiece::Slice(leaf, sub_lo, sub_len) => {
                            let leaf_slot = slots[&leaf];
                            if sub_lo == 0 && sub_len == cx.wid(leaf) {
                                (leaf_slot, sub_len)
                            } else {
                                let s = ops.len();
                                ops.push(Instruction {
                                    op: Op::Extract(leaf_slot, sub_lo),
                                    width: sub_len,
                                    mask: mask(sub_len),
                                });
                                (s, sub_len)
                            }
                        }
                    };
                    acc = Some(match acc {
                        None => (part_slot, part_w),
                        Some((lo_slot, lo_w)) => {
                            let cw = lo_w + part_w;
                            let s = ops.len();
                            ops.push(Instruction {
                                op: Op::Concat(part_slot, lo_slot, lo_w),
                                width: cw,
                                mask: mask(cw),
                            });
                            (s, cw)
                        }
                    });
                }
                let (final_slot, _) = acc?;
                slots.insert(id, final_slot);
                continue;
            }
            let op = match node.op {
                OpCode::Const => Op::Constant(cx.const_val(id)?.to_u64()?),
                OpCode::Sym => {
                    let symbol_id = cx.symbol_id(cx.handle(id)).ok()??;
                    let key = cx.symbol_key(symbol_id)?.clone();
                    let (ones, zeros) = cx.declared_at(id).map_or((0, 0), |k| {
                        (
                            k.known_one().to_u64().unwrap(),
                            k.known_zero().to_u64().unwrap(),
                        )
                    });
                    let slot = symbols.len();
                    symbols.push(Symbol {
                        key,
                        width: cx.width_of(id),
                        ones,
                        free: mask(width) & !(ones | zeros),
                        pruned: 0,
                        unknown: Vec::new(),
                        fp_format: None,
                    });
                    Op::Symbol(slot)
                }
                OpCode::Zext => Op::Zext(slots[&node.a]),
                OpCode::Sext => Op::Sext(slots[&node.a], cx.wid(node.a)),
                OpCode::Extract => Op::Extract(slots[&node.a], node.b as u16),
                OpCode::Concat => Op::Concat(slots[&node.a], slots[&node.b], cx.wid(node.b)),
                OpCode::Select => Op::Select(slots[&node.a], slots[&node.b], slots[&node.c]),
                other => {
                    if let Some(op) = other.as_un() {
                        Op::Unary(op, slots[&node.a])
                    } else if let Some(op) = other.as_bin() {
                        Op::Binary(op, slots[&node.a], slots[&node.b])
                    } else if let Some((_, 0)) = other.as_ext() {
                        let ext_op = cx.registry.as_deref()?.op_at(node.aux)?;
                        let mut kids = node.children();
                        let arg_x = kids.next()?;
                        let arg_k = kids.next()?;
                        let key = (cx.wid(arg_k) == 64)
                            .then(|| cx.const_val(arg_k)?.to_u64())
                            .flatten()?;
                        match super::mixer::BuiltinMixer::of(ext_op)? {
                            super::mixer::BuiltinMixer::Round => Op::MixerRound(slots[&arg_x], key),
                            super::mixer::BuiltinMixer::Unround if key & 1 == 1 => {
                                Op::MixerUnround(slots[&arg_x], key)
                            }
                            _ => return None,
                        }
                    } else if let Some(d) = cx.fp_desc(id) {
                        let mut arg_slots = [0usize; 3];
                        let mut arity = 0u8;
                        let mut in0_w = 0u16;
                        for c in node.children() {
                            if arity == 0 {
                                in0_w = cx.wid(c);
                            }
                            arg_slots[usize::from(arity)] = slots[&c];
                            arity += 1;
                        }
                        if !matches!(d.op, FpOp::FromSInt(_) | FpOp::FromUInt(_)) {
                            let fw = d.format.width().bits();
                            for &aslot in &arg_slots[..usize::from(arity)] {
                                let base = match ops[aslot].op {
                                    Op::Symbol(s) => Some(s),
                                    Op::Binary(BinOp::Xor | BinOp::And, a, b) => {
                                        match (&ops[a].op, &ops[b].op) {
                                            (Op::Symbol(s), Op::Constant(_))
                                            | (Op::Constant(_), Op::Symbol(s)) => Some(*s),
                                            _ => None,
                                        }
                                    }
                                    _ => None,
                                };
                                if let Some(s) = base
                                    && symbols[s].width.bits() == fw
                                    && symbols[s].fp_format.is_none()
                                {
                                    symbols[s].fp_format = Some(d.format);
                                }
                            }
                        }
                        Op::Fp(d, arg_slots, arity, in0_w)
                    } else {
                        Op::Compare(
                            other.as_cmp()?,
                            slots[&node.a],
                            slots[&node.b],
                            cx.wid(node.a),
                        )
                    }
                }
            };
            slots.insert(id, ops.len());
            ops.push(Instruction {
                op,
                width,
                mask: mask(width),
            });
        }
        let program = Self {
            ops,
            symbols,
            inputs: 0,
            goal: slots[&goal],
            constraints: constraints.iter().map(|id| slots[id]).collect(),
            word_groups: Vec::new(),
        };
        Some((program, slots))
    }

    // Use only exact original seed masks through pure wiring. In particular, do not read
    // an assumption overlay cached under older declarations or spend additional fact work.
    // All original constraints still filter assignments and participate in model replay.
    fn fix_scoped_bits(
        &mut self,
        assumptions: Option<&Assumptions>,
        slots: &IdMap<u32, usize>,
        limit: usize,
    ) -> Option<()> {
        if assumptions.is_some_and(|a| a.len() > limit) {
            return None;
        }
        let mut pending: Vec<(usize, u64, u64)> = self
            .constraints
            .iter()
            .map(|&slot| (slot, 1u64, 1u64))
            .collect();
        if let Some(assumptions) = assumptions {
            for (_, expression, facts) in assumptions.constraints() {
                let known = facts.known();
                if known.width().bits() <= 64
                    && !known.known().is_zero()
                    && let Some(&slot) = slots.get(&expression.index())
                {
                    pending.push((slot, known.known().to_u64()?, known.known_one().to_u64()?));
                }
            }
        }
        let mut fixed = vec![(0u64, 0u64); self.symbols.len()];
        let mut seen = IdMap::<usize, (u64, u64)>::default();
        let mut remaining = limit;
        while let Some((slot, mut known, mut ones)) = pending.pop() {
            if remaining == 0 {
                return None;
            }
            remaining -= 1;
            known &= self.ops[slot].mask;
            ones &= known;
            if known == 0 {
                continue;
            }
            let entry = seen.entry(slot).or_default();
            if (entry.0 & known & (entry.1 ^ ones)) != 0 {
                return None;
            }
            let added = known & !entry.0;
            entry.0 |= known;
            entry.1 |= ones;
            known = added;
            ones &= added;
            if known == 0 {
                continue;
            }
            match self.ops[slot].op {
                Op::Constant(value) => {
                    if value & known != ones {
                        return None;
                    }
                }
                Op::Symbol(symbol) => {
                    fixed[symbol].0 |= known;
                    fixed[symbol].1 |= ones;
                }
                Op::Zext(child) => {
                    if ones & !self.ops[child].mask != 0 {
                        return None;
                    }
                    pending.push((child, known, ones));
                }
                Op::Sext(child, width) => {
                    let upper = known & !self.ops[child].mask;
                    let mut low_known = known & self.ops[child].mask;
                    let mut low_ones = ones & low_known;
                    if upper != 0 {
                        let sign = 1u64 << (width - 1);
                        let sign_one = if ones & upper == 0 {
                            false
                        } else if ones & upper == upper {
                            true
                        } else {
                            return None;
                        };
                        if low_known & sign != 0 && (low_ones & sign != 0) != sign_one {
                            return None;
                        }
                        low_known |= sign;
                        if sign_one {
                            low_ones |= sign;
                        }
                    }
                    pending.push((child, low_known, low_ones));
                }
                Op::Extract(child, lo) => pending.push((child, known << lo, ones << lo)),
                Op::Concat(high, low, bits) => {
                    pending.push((low, known & self.ops[low].mask, ones & self.ops[low].mask));
                    pending.push((high, known >> bits, ones >> bits));
                }
                Op::Unary(UnOp::Not, child) => pending.push((child, known, known ^ ones)),
                Op::Compare(op @ (CmpOp::Eq | CmpOp::Ne), a, b, _)
                    if known == 1 && ((op == CmpOp::Eq) == (ones == 1)) =>
                {
                    if let Op::Constant(val) = self.ops[b].op {
                        let m = self.ops[a].mask;
                        pending.push((a, m, val & m));
                    } else if let Op::Constant(val) = self.ops[a].op {
                        let m = self.ops[b].mask;
                        pending.push((b, m, val & m));
                    }
                }
                Op::Binary(BinOp::And, a, b) => {
                    if ones != 0 {
                        pending.push((a, ones, ones));
                        pending.push((b, ones, ones));
                    }
                    if let Op::Constant(c) = self.ops[b].op {
                        if (known & !c & ones) != 0 {
                            return None;
                        }
                        let m = known & c;
                        if m != 0 {
                            pending.push((a, m, ones & m));
                        }
                    } else if let Op::Constant(c) = self.ops[a].op {
                        if (known & !c & ones) != 0 {
                            return None;
                        }
                        let m = known & c;
                        if m != 0 {
                            pending.push((b, m, ones & m));
                        }
                    }
                }
                Op::Binary(BinOp::Or, a, b) => {
                    let zeros = known & !ones;
                    if zeros != 0 {
                        pending.push((a, zeros, 0));
                        pending.push((b, zeros, 0));
                    }
                    if let Op::Constant(c) = self.ops[b].op {
                        if (known & c & !ones) != 0 {
                            return None;
                        }
                        let m = known & !c;
                        if m != 0 {
                            pending.push((a, m, ones & m));
                        }
                    } else if let Op::Constant(c) = self.ops[a].op {
                        if (known & c & !ones) != 0 {
                            return None;
                        }
                        let m = known & !c;
                        if m != 0 {
                            pending.push((b, m, ones & m));
                        }
                    }
                }
                Op::Binary(BinOp::Xor, a, b) => {
                    if let Op::Constant(c) = self.ops[b].op {
                        pending.push((a, known, (ones ^ c) & known));
                    } else if let Op::Constant(c) = self.ops[a].op {
                        pending.push((b, known, (ones ^ c) & known));
                    }
                }
                // Other operations can lose the source-bit relationship. Ignoring their
                // known bits overapproximates legal inputs, never omits one.
                _ => {}
            }
        }
        for (symbol, &(known, ones)) in self.symbols.iter_mut().zip(&fixed) {
            let global = mask(symbol.width.bits()) & !symbol.free;
            if global & known & (symbol.ones ^ ones) != 0 {
                return None;
            }
            symbol.ones |= ones;
            symbol.free &= !known;
        }
        Some(())
    }

    fn symbol_value(symbol: &Symbol, inputs: &[u64], lane: u32) -> u64 {
        symbol
            .unknown
            .iter()
            .fold(symbol.ones, |value, &(bit, input)| {
                value | (((inputs[input as usize] >> lane) & 1) << bit)
            })
    }

    /// Small quadratic predicates have rare counterexamples just below the
    /// threshold where squaring becomes zero. Try every nonempty subset of
    /// the inputs at 2^floor((W-1)/2), the rest at zero. Change only free
    /// wires in the first random batch. These points can only yield a model
    /// through the usual constraint checks and replay on the original goal.
    fn square_boundaries(&self, inputs: &mut [u64]) {
        if !(2..=3).contains(&self.symbols.len())
            || self.ops.len() > 32
            || !matches!(
                self.ops[self.goal].op,
                Op::Compare(CmpOp::Eq | CmpOp::Ne, ..)
            )
        {
            return;
        }
        // A sparse square can only hit the top one or two bits. Limit
        // these probes to zero tests and preserve ordinary random lanes
        // for comparisons against unrelated constants. An extract can make
        // the observed word narrower than the multiplication itself.
        let Some(width) = self.ops.iter().find_map(|i| {
            let Op::Compare(CmpOp::Eq | CmpOp::Ne, a, b, w) = i.op else {
                return None;
            };
            if w < 2 || !matches!(self.ops[b].op, Op::Constant(0)) {
                return None;
            }
            let a = match self.ops[a].op {
                Op::Extract(base, 0) => base,
                _ => a,
            };
            matches!(
                self.ops[a].op,
                Op::Binary(BinOp::Add | BinOp::Sub | BinOp::Xor | BinOp::Mul, ..)
            )
            .then_some(w)
        }) else {
            return;
        };
        let boundary = (width - 1) / 2;
        if !self.symbols.iter().any(|s| s.free & (1 << boundary) != 0)
            || !self
                .ops
                .iter()
                .any(|i| matches!(i.op, Op::Binary(BinOp::Mul, a, b) if a == b))
        {
            return;
        }
        // The three columns enumerate an input cube in lanes 41..47
        // (41..43 for two symbols). The all-zero lane already exists.
        let lanes = if self.symbols.len() == 2 {
            0x0eu64
        } else {
            0xfe
        };
        for (symbol, column) in self.symbols.iter().zip([0xaau64, 0xcc, 0xf0]) {
            for &(bit, wire) in &symbol.unknown {
                let v = if bit == boundary { column } else { 0 };
                let word = &mut inputs[wire as usize];
                *word = (*word & !(lanes << 40)) | ((v & lanes) << 40);
            }
        }
    }

    // Wide random counts usually shift the operand away. For a count
    // computed by another shift, probe a small count paired with a bit
    // just below the cutoff, and with a high bit lost by the inner
    // shift. Only free input wires change. A candidate still has to
    // pass all assumptions and the ordinary model replay.
    fn nested_shift_boundaries(&self, inputs: &mut [u64]) {
        let [a, b] = self.symbols.as_slice() else {
            return;
        };
        if a.width != b.width
            || a.width.bits() < 4
            || self.ops.len() > 32
            || !self.ops.iter().any(|i| {
                matches!(i.op,Op::Binary(BinOp::LShr|BinOp::AShr,_,n)
                if matches!(self.ops[n].op,Op::Binary(BinOp::Shl,..)))
            })
        {
            return;
        }
        let width = a.width.bits();
        let top = 1u64 << (width - 1);
        for k in 1u16..=4 {
            let count = k << k;
            let near = 1u64 << (count.min(width) - 1);
            let u = u64::from(k);
            for (j, pair) in [[u, near], [near, u], [u, top | 1], [top | 1, u]]
                .into_iter()
                .enumerate()
            {
                let lane = 1u64 << (48 + usize::from(k - 1) * 4 + j);
                for (symbol, v) in [a, b].into_iter().zip(pair) {
                    for &(bit, wire) in &symbol.unknown {
                        let word = &mut inputs[wire as usize];
                        *word = (*word & !lane) | if v & (1 << bit) != 0 { lane } else { 0 };
                    }
                }
            }
        }
    }

    // Reorder sampling coordinates, never symbols or expression values. A wire identifies
    // one original unknown bit. Repeated/overlapping words share that same coordinate.
    fn prioritize_words(&mut self) {
        let mut wires: Vec<Option<Vec<Option<u32>>>> = Vec::with_capacity(self.ops.len());
        let mut groups = Vec::new();
        for (slot, instruction) in self.ops.iter().enumerate() {
            let word = match instruction.op {
                Op::Constant(_) => Some(vec![None; usize::from(instruction.width)]),
                Op::Symbol(symbol) => {
                    let mut bits = vec![None; usize::from(instruction.width)];
                    for &(bit, input) in &self.symbols[symbol].unknown {
                        bits[usize::from(bit)] = Some(input);
                    }
                    let inputs: Vec<_> = bits.iter().flatten().copied().collect();
                    if !inputs.is_empty() {
                        groups.push((instruction.width, 1, slot, inputs));
                    }
                    Some(bits)
                }
                Op::Zext(a) | Op::Sext(a, _) => wires[a].as_ref().map(|bits| {
                    let mut word = bits.clone();
                    let fill = if matches!(instruction.op, Op::Sext(..)) {
                        bits.last().copied().flatten()
                    } else {
                        None
                    };
                    word.resize(usize::from(instruction.width), fill);
                    word
                }),
                Op::Extract(a, lo) => wires[a].as_ref().map(|bits| {
                    bits[usize::from(lo)..usize::from(lo + instruction.width)].to_vec()
                }),
                Op::Concat(a, b, _) => match (&wires[a], &wires[b]) {
                    (Some(high), Some(low)) => {
                        let mut bits = low.clone();
                        bits.extend_from_slice(high);
                        let inputs: Vec<_> = bits.iter().flatten().copied().collect();
                        if !inputs.is_empty() {
                            groups.push((instruction.width, 0, slot, inputs));
                        }
                        Some(bits)
                    }
                    _ => None,
                },
                _ => None,
            };
            wires.push(word);
        }
        // Prefer maximal words, including standalone symbols. At equal width a reconstructed
        // word precedes its backing symbol; traversal order breaks remaining ties. Smaller
        // overlapping words add only coordinates that the larger word did not contain.
        groups.sort_unstable_by_key(|(width, kind, slot, _)| {
            (core::cmp::Reverse(*width), *kind, *slot)
        });
        let mut seen = vec![false; self.inputs as usize];
        let mut order = Vec::with_capacity(self.inputs as usize);
        for (_, _, _, group) in groups {
            let adds_inputs = group.iter().any(|&input| !seen[input as usize]);
            if adds_inputs {
                let mut unique = Vec::new();
                for &input in &group {
                    if !unique.contains(&input) {
                        unique.push(input);
                    }
                }
                self.word_groups.push(unique);
            }
            for input in group {
                if !seen[input as usize] {
                    seen[input as usize] = true;
                    order.push(input);
                }
            }
        }
        for (input, found) in seen.iter().enumerate() {
            if !found {
                order.push(input as u32);
            }
        }
        let mut rank = vec![0; self.inputs as usize];
        for (index, input) in order.into_iter().enumerate() {
            rank[input as usize] = index as u32;
        }
        for symbol in &mut self.symbols {
            for (_, input) in &mut symbol.unknown {
                *input = rank[*input as usize];
            }
        }
        for group in &mut self.word_groups {
            for input in group {
                *input = rank[*input as usize];
            }
        }
    }

    fn streams(&self) -> Vec<Vec<Option<u32>>> {
        let global: Vec<_> = (0..self.inputs).map(|i| (i < 32).then_some(i)).collect();
        let mut streams = vec![global];
        if self.word_groups.len() < 2 {
            return streams;
        }
        // At most eight word probes plus the original joint stream and a diagonal stream.
        // A fixed overall sample allowance is shared between them, not multiplied by them.
        for group in self.word_groups.iter().take(8) {
            let mut mapping = vec![None; self.inputs as usize];
            for (bit, &input) in group.iter().enumerate() {
                if bit < 32 {
                    mapping[input as usize] = Some(bit as u32);
                }
            }
            if !streams.contains(&mapping) {
                streams.push(mapping);
            }
        }
        let mut diagonal = vec![None; self.inputs as usize];
        let mut assigned = vec![false; self.inputs as usize];
        for group in &self.word_groups {
            for (bit, &input) in group.iter().enumerate() {
                if !assigned[input as usize] {
                    assigned[input as usize] = true;
                    if bit < 32 {
                        diagonal[input as usize] = Some(bit as u32);
                    }
                }
            }
        }
        if !streams.contains(&diagonal) {
            streams.push(diagonal);
        }
        streams
    }

    fn evaluate(&self, inputs: &[u64], lane: u32, values: &mut [u64]) {
        self.evaluate_with(
            |s| Self::symbol_value(&self.symbols[s], inputs, lane),
            values,
        );
    }

    fn evaluate_with(&self, symbol: impl Fn(usize) -> u64, values: &mut [u64]) {
        for (i, instruction) in self.ops.iter().enumerate() {
            let width = instruction.width;
            values[i] = match instruction.op {
                Op::Constant(value) => value,
                Op::Symbol(slot) => symbol(slot),
                Op::Unary(op, a) => {
                    let a = values[a];
                    match op {
                        UnOp::Not => !a,
                        UnOp::Neg => a.wrapping_neg(),
                        UnOp::Popcnt => u64::from(a.count_ones()),
                        UnOp::Clz => u64::from(a.leading_zeros() - (64 - u32::from(width))),
                        UnOp::Ctz => u64::from(a.trailing_zeros().min(u32::from(width))),
                        UnOp::Bswap => a.swap_bytes() >> (64 - width),
                        UnOp::BitRev => a.reverse_bits() >> (64 - width),
                    }
                }
                Op::Binary(op, a, b) => binary(op, values[a], values[b], width),
                Op::Compare(op, a, b, w) => u64::from(match op {
                    CmpOp::Eq => values[a] == values[b],
                    CmpOp::Ne => values[a] != values[b],
                    CmpOp::Ult => values[a] < values[b],
                    CmpOp::Ule => values[a] <= values[b],
                    CmpOp::Slt => signed(values[a], w) < signed(values[b], w),
                    CmpOp::Sle => signed(values[a], w) <= signed(values[b], w),
                }),
                Op::Zext(a) => values[a],
                Op::Sext(a, w) => signed(values[a], w) as u64,
                Op::Extract(a, lo) => values[a] >> lo,
                Op::Concat(a, b, low) => (values[a] << low) | values[b],
                Op::Select(c, t, e) => values[if values[c] != 0 { t } else { e }],
                Op::MixerRound(a, key) => super::mixer::eval_round(values[a], key),
                Op::MixerUnround(a, key) => super::mixer::invert_round(values[a], key).unwrap_or(0),
                Op::Fp(d, args, arity, in0_w) => {
                    let av = [values[args[0]], values[args[1]], values[args[2]]];
                    eval_fp_u64(d, av, arity, in0_w)
                }
            } & instruction.mask;
        }
    }
}

pub(super) fn eval_fp_u64(d: FpDesc, args: [u64; 3], arity: u8, in0_w: u16) -> u64 {
    let f = d.format;
    // Fast native IEEE-754 hardware path for RNE binary32 / binary64 arithmetic & comparisons.
    if f == FpFormat::F32 {
        let nan_bits = u64::from(0x7fc0_0000u32);
        let a = f32::from_bits(args[0] as u32);
        let b = f32::from_bits(args[1] as u32);
        let pack = |v: f32| {
            if v.is_nan() {
                nan_bits
            } else {
                u64::from(v.to_bits())
            }
        };
        match d.op {
            FpOp::Add(RoundingMode::Rne) => return pack(a + b),
            FpOp::Mul(RoundingMode::Rne) => return pack(a * b),
            FpOp::Div(RoundingMode::Rne) => return pack(a / b),
            FpOp::Sqrt(RoundingMode::Rne) => return pack(a.sqrt()),
            FpOp::Eq => return u64::from(a == b),
            FpOp::Lt => return u64::from(a < b),
            FpOp::Le => return u64::from(a <= b),
            _ => {}
        }
    } else if f == FpFormat::F64 {
        let nan_bits = 0x7ff8_0000_0000_0000u64;
        let a = f64::from_bits(args[0]);
        let b = f64::from_bits(args[1]);
        let pack = |v: f64| if v.is_nan() { nan_bits } else { v.to_bits() };
        match d.op {
            FpOp::Add(RoundingMode::Rne) => return pack(a + b),
            FpOp::Mul(RoundingMode::Rne) => return pack(a * b),
            FpOp::Div(RoundingMode::Rne) => return pack(a / b),
            FpOp::Sqrt(RoundingMode::Rne) => return pack(a.sqrt()),
            FpOp::Eq => return u64::from(a == b),
            FpOp::Lt => return u64::from(a < b),
            FpOp::Le => return u64::from(a <= b),
            _ => {}
        }
    }
    let fw = f.width();
    let mut bvs = [BitVec::zero(Width::W1); 3];
    for (k, slot) in bvs.iter_mut().take(usize::from(arity)).enumerate() {
        let w = if k == 0 && matches!(d.op, FpOp::FromSInt(_) | FpOp::FromUInt(_)) {
            Width::new(in0_w).unwrap_or(fw)
        } else {
            fw
        };
        *slot = BitVec::wrapping_from_u64(w, args[k]);
    }
    crate::fp::eval(&d, &bvs[..usize::from(arity)])
        .to_u64()
        .unwrap_or(0)
}

fn binary(op: BinOp, a: u64, b: u64, w: u16) -> u64 {
    match op {
        BinOp::Add => a.wrapping_add(b),
        BinOp::Sub => a.wrapping_sub(b),
        BinOp::Mul => a.wrapping_mul(b),
        BinOp::UMulHi => ((u128::from(a) * u128::from(b)) >> w) as u64,
        BinOp::SMulHi => ((i128::from(signed(a, w)) * i128::from(signed(b, w))) >> w) as u64,
        BinOp::UDiv => a.checked_div(b).unwrap_or(u64::MAX),
        BinOp::URem => a.checked_rem(b).unwrap_or(a),
        BinOp::SDiv => {
            if b == 0 {
                if signed(a, w) < 0 { 1 } else { u64::MAX }
            } else {
                signed(a, w).wrapping_div(signed(b, w)) as u64
            }
        }
        BinOp::SRem => {
            if b == 0 {
                a
            } else {
                signed(a, w).wrapping_rem(signed(b, w)) as u64
            }
        }
        BinOp::And => a & b,
        BinOp::Or => a | b,
        BinOp::Xor => a ^ b,
        BinOp::Shl => {
            if b >= u64::from(w) {
                0
            } else {
                a << b
            }
        }
        BinOp::LShr => {
            if b >= u64::from(w) {
                0
            } else {
                a >> b
            }
        }
        BinOp::AShr => (signed(a, w) >> b.min(u64::from(w - 1))) as u64,
        BinOp::RotL | BinOp::RotR => {
            let n = b % u64::from(w);
            if n == 0 {
                a
            } else if op == BinOp::RotL {
                (a << n) | (a >> (u64::from(w) - n))
            } else {
                (a >> n) | (a << (u64::from(w) - n))
            }
        }
        BinOp::Pdep | BinOp::Pext => {
            let mut m = b;
            let mut out = 0;
            let mut bit = 0;
            while m != 0 {
                let low = m.isolate_lowest_one();
                if op == BinOp::Pdep {
                    if a >> bit & 1 != 0 {
                        out |= low;
                    }
                } else if a & low != 0 {
                    out |= 1 << bit;
                }
                bit += 1;
                m &= m - 1;
            }
            out
        }
    }
}

/// Counterexamples lie between two literal bounds on the same computed word.
/// Inspect only the Boolean spine and the two comparisons, not the word's DAG.
pub(super) fn excludes_interval(cx: &Context, goal: u32) -> bool {
    let n = cx.node(goal);
    let (pair, want) = match n.op {
        OpCode::Not if cx.node(n.a).op == OpCode::And => (cx.node(n.a), true),
        OpCode::Or => (n, false),
        _ => return false,
    };
    let bound = |i| {
        let n = cx.node(i);
        let (n, want) = if n.op == OpCode::Not {
            (cx.node(n.a), !want)
        } else {
            (n, want)
        };
        let signed = match n.op {
            OpCode::Ult | OpCode::Ule => false,
            OpCode::Slt | OpCode::Sle => true,
            _ => return None,
        };
        let (word, upper) = if cx.node(n.a).op == OpCode::Const {
            (n.b, !want)
        } else if cx.node(n.b).op == OpCode::Const {
            (n.a, want)
        } else {
            return None;
        };
        (!matches!(cx.node(word).op, OpCode::Sym | OpCode::Const) && cx.wid(word) <= 64)
            .then_some((word, signed, upper))
    };
    matches!((bound(pair.a), bound(pair.b)),
        (Some((a, sa, hi)), Some((b, sb, lo))) if a == b && sa == sb && hi != lo)
}

pub(super) fn try_sample(
    cx: &mut Context,
    goal: u32,
    constraints: &[u32],
    assumptions: Option<&Assumptions>,
    cfg: &Config,
) -> Option<Trial> {
    try_sample_with_limit(cx, goal, constraints, assumptions, cfg, MAX_NODES, 0)
}

pub(super) fn try_sample_post_simplify(
    cx: &mut Context,
    goal: u32,
    constraints: &[u32],
    assumptions: Option<&Assumptions>,
    cfg: &Config,
) -> Option<Trial> {
    let allow_cone_heuristics =
        !cfg.word_sampling && cfg.sample_mode == SampleMode::Random && !cfg.certificate;
    try_sample_with_limit(
        cx,
        goal,
        constraints,
        assumptions,
        cfg,
        POST_SIMP_MAX_NODES,
        if allow_cone_heuristics { u64::MAX } else { 0 },
    )
}

fn low_prefix_u64(m: u64) -> u64 {
    if m == 0 {
        0
    } else {
        u64::MAX >> m.leading_zeros()
    }
}

type ConePin = (usize, u64, Vec<u64>);

/// Evaluates any required conjunct `(slot, want)` whose demanded support inside `p` depends on at
/// most 10 free bits of a single symbol (`<= 1024` points) and zero free bits of all other symbols.
fn analyze_small_cones(
    p: &Program,
    terms: &[(usize, bool)],
    mut eval_work: u64,
) -> (Option<u64>, Vec<ConePin>) {
    let mut pins: Vec<ConePin> = Vec::new();
    let mut dem: IdMap<usize, u64> = IdMap::default();
    let mut cone: Vec<usize> = Vec::new();
    let mut vals: Vec<u64> = Vec::new();
    let mut overlap_work = 4096;

    for &(slot, want) in terms.iter().take(24) {
        dem.clear();
        cone.clear();
        let init_m = p.ops[slot].mask;
        if init_m == 0 {
            continue;
        }
        dem.insert(slot, init_m);
        // Walk backwards through `slot`'s cone by Collecting reachable op indices (`child < parent`).
        let mut stack = vec![slot];
        let mut too_big = false;
        while let Some(u) = stack.pop() {
            if cone.contains(&u) {
                continue;
            }
            if cone.len() >= 256 {
                too_big = true;
                break;
            }
            cone.push(u);
            match p.ops[u].op {
                Op::Constant(_) | Op::Symbol(_) => {}
                Op::Unary(_, a)
                | Op::Zext(a)
                | Op::Sext(a, _)
                | Op::Extract(a, _)
                | Op::MixerRound(a, _)
                | Op::MixerUnround(a, _) => stack.push(a),
                Op::Binary(_, a, b) | Op::Compare(_, a, b, _) | Op::Concat(a, b, _) => {
                    stack.extend([a, b]);
                }
                Op::Select(c, t, e) => stack.extend([c, t, e]),
                Op::Fp(_, args, arity, _) => {
                    stack.extend_from_slice(&args[..usize::from(arity)]);
                }
            }
        }
        if too_big {
            continue;
        }
        cone.sort_unstable();
        for &u in cone.iter().rev() {
            let m = dem.get(&u).copied().unwrap_or(0) & p.ops[u].mask;
            if m == 0 {
                continue;
            }
            let mut add_dem = |ch: usize, cm: u64| {
                let masked = cm & p.ops[ch].mask;
                if masked != 0 {
                    *dem.entry(ch).or_default() |= masked;
                }
            };
            match p.ops[u].op {
                Op::Constant(_) | Op::Symbol(_) => {}
                Op::Unary(UnOp::Not, a) => add_dem(a, m),
                Op::Unary(UnOp::Neg, a) => add_dem(a, low_prefix_u64(m)),
                Op::Unary(_, a) | Op::MixerRound(a, _) | Op::MixerUnround(a, _) => {
                    add_dem(a, p.ops[a].mask);
                }
                Op::Zext(a) => add_dem(a, m),
                Op::Sext(a, w) => {
                    let mut ma = m & p.ops[a].mask;
                    if m & !p.ops[a].mask != 0 {
                        ma |= 1u64 << (w - 1);
                    }
                    add_dem(a, ma);
                }
                Op::Extract(a, lo) => {
                    if lo < 64 {
                        add_dem(a, m << lo);
                    } else {
                        add_dem(a, p.ops[a].mask);
                    }
                }
                Op::Concat(hi, lo, lb) => {
                    add_dem(lo, m);
                    if lb < 64 {
                        add_dem(hi, m >> lb);
                    }
                }
                Op::Binary(BinOp::And, a, b) => match (&p.ops[a].op, &p.ops[b].op) {
                    (_, &Op::Constant(c)) => add_dem(a, m & c),
                    (&Op::Constant(c), _) => add_dem(b, m & c),
                    _ => {
                        add_dem(a, m);
                        add_dem(b, m);
                    }
                },
                Op::Binary(BinOp::Or, a, b) => match (&p.ops[a].op, &p.ops[b].op) {
                    (_, &Op::Constant(c)) => add_dem(a, m & !c),
                    (&Op::Constant(c), _) => add_dem(b, m & !c),
                    _ => {
                        add_dem(a, m);
                        add_dem(b, m);
                    }
                },
                Op::Binary(BinOp::Xor, a, b) => {
                    add_dem(a, m);
                    add_dem(b, m);
                }
                Op::Binary(BinOp::Add | BinOp::Sub | BinOp::Mul, a, b) => {
                    let lp = low_prefix_u64(m);
                    add_dem(a, lp);
                    add_dem(b, lp);
                }
                Op::Binary(BinOp::Shl, a, b) => {
                    if let Op::Constant(k) = p.ops[b].op {
                        if k < 64 {
                            add_dem(a, m >> k);
                        }
                    } else {
                        add_dem(a, p.ops[a].mask);
                        add_dem(b, p.ops[b].mask);
                    }
                }
                Op::Binary(BinOp::LShr, a, b) => {
                    if let Op::Constant(k) = p.ops[b].op {
                        if k < 64 {
                            add_dem(a, m << k);
                        }
                    } else {
                        add_dem(a, p.ops[a].mask);
                        add_dem(b, p.ops[b].mask);
                    }
                }
                Op::Binary(_, a, b) | Op::Compare(_, a, b, _) => {
                    add_dem(a, p.ops[a].mask);
                    add_dem(b, p.ops[b].mask);
                }
                Op::Select(c, t, e) => {
                    add_dem(c, 1);
                    add_dem(t, m);
                    add_dem(e, m);
                }
                Op::Fp(_, args, arity, _) => {
                    for &a in &args[..usize::from(arity)] {
                        add_dem(a, p.ops[a].mask);
                    }
                }
            }
        }

        let mut active_sym: Option<(usize, u64)> = None;
        let mut multi_sym = false;
        for &u in &cone {
            if let Op::Symbol(s) = p.ops[u].op {
                let eff = dem.get(&u).copied().unwrap_or(0) & p.symbols[s].free;
                if eff != 0 {
                    match active_sym {
                        None => active_sym = Some((s, eff)),
                        Some((prev_s, prev_eff)) if prev_s == s => {
                            active_sym = Some((s, prev_eff | eff));
                        }
                        Some(_) => {
                            multi_sym = true;
                            break;
                        }
                    }
                }
            }
        }
        if multi_sym {
            continue;
        }
        let Some((sym_idx, eff_free)) = active_sym else {
            continue;
        };
        let k = eff_free.count_ones();
        if !(1..=10).contains(&k) {
            continue;
        }
        let prior = pins
            .iter_mut()
            .find(|(s, m, _)| *s == sym_idx && *m & eff_free != 0);
        let total_pts = 1u64 << k;
        let work = if let Some((_, mask, patterns)) = prior.as_deref() {
            // Filtering is exact only when the old support contains every free
            // bit read here. Never form a Cartesian product on partial overlaps.
            let work = patterns.len() * cone.len();
            if eff_free & !mask != 0 || work > overlap_work {
                continue;
            }
            overlap_work -= work;
            work as u64
        } else {
            total_pts * cone.len() as u64
        };
        let Some(remaining) = eval_work.checked_sub(work) else {
            continue;
        };
        eval_work = remaining;
        if vals.len() < slot + 1 {
            vals.resize(slot + 1, 0);
        }
        let base_ones = p.symbols[sym_idx].ones;
        let mut accepts = |patch: u64| {
            let sym_val = base_ones | patch;
            for &u in &cone {
                let ins = &p.ops[u];
                let w = ins.width;
                vals[u] = match ins.op {
                    Op::Constant(v) => v,
                    Op::Symbol(s) => {
                        if s == sym_idx {
                            sym_val
                        } else {
                            p.symbols[s].ones
                        }
                    }
                    Op::Unary(op, a) => match op {
                        UnOp::Not => !vals[a],
                        UnOp::Neg => vals[a].wrapping_neg(),
                        UnOp::Popcnt => u64::from(vals[a].count_ones()),
                        UnOp::Clz => u64::from(vals[a].leading_zeros() - (64 - u32::from(w))),
                        UnOp::Ctz => u64::from(vals[a].trailing_zeros().min(u32::from(w))),
                        UnOp::Bswap => vals[a].swap_bytes() >> (64 - w),
                        UnOp::BitRev => vals[a].reverse_bits() >> (64 - w),
                    },
                    Op::Binary(op, a, b) => binary(op, vals[a], vals[b], w),
                    Op::Compare(op, a, b, cw) => u64::from(match op {
                        CmpOp::Eq => vals[a] == vals[b],
                        CmpOp::Ne => vals[a] != vals[b],
                        CmpOp::Ult => vals[a] < vals[b],
                        CmpOp::Ule => vals[a] <= vals[b],
                        CmpOp::Slt => signed(vals[a], cw) < signed(vals[b], cw),
                        CmpOp::Sle => signed(vals[a], cw) <= signed(vals[b], cw),
                    }),
                    Op::Zext(a) => vals[a],
                    Op::Sext(a, sw) => signed(vals[a], sw) as u64,
                    Op::Extract(a, lo) => vals[a] >> lo,
                    Op::Concat(a, b, low) => (vals[a] << low) | vals[b],
                    Op::Select(c, t, e) => vals[if vals[c] != 0 { t } else { e }],
                    Op::MixerRound(a, key) => super::mixer::eval_round(vals[a], key),
                    Op::MixerUnround(a, key) => {
                        super::mixer::invert_round(vals[a], key).unwrap_or(0)
                    }
                    Op::Fp(d, args, arity, in0_w) => {
                        let av = [vals[args[0]], vals[args[1]], vals[args[2]]];
                        eval_fp_u64(d, av, arity, in0_w)
                    }
                } & ins.mask;
            }
            (vals[slot] != 0) == want
        };
        if let Some((_, mask, patterns)) = prior {
            patterns.retain(|&patch| accepts(patch));
            if patterns.is_empty() {
                return (Some(1 << mask.count_ones()), Vec::new());
            }
            continue;
        }
        let mut found = Vec::new();
        let mut patch = 0u64;
        loop {
            if accepts(patch) {
                found.push(patch);
            }
            if patch == eff_free {
                break;
            }
            // Increment the selected bits as a packed integer, in the same
            // ascending assignment order regardless of the gaps in the mask.
            patch = patch.wrapping_sub(eff_free) & eff_free;
        }
        if found.is_empty() {
            return (Some(total_pts), pins);
        }
        if found.len() != total_pts as usize {
            pins.push((sym_idx, eff_free, found));
        }
    }
    (None, pins)
}

fn collect_required_program_conjuncts(p: &Program) -> Vec<(usize, bool)> {
    let mut out = Vec::new();
    let mut stack: Vec<(usize, bool)> = Vec::new();
    for &c in &p.constraints {
        stack.push((c, true));
    }
    stack.push((p.goal, false));
    for _ in 0..128 {
        let Some((u, want)) = stack.pop() else { break };
        match p.ops[u].op {
            Op::Unary(UnOp::Not, a) => stack.push((a, !want)),
            Op::Binary(BinOp::And, a, b) if want => stack.extend([(a, true), (b, true)]),
            Op::Binary(BinOp::Or, a, b) if !want => stack.extend([(a, false), (b, false)]),
            _ => {
                if !out.contains(&(u, want)) {
                    out.push((u, want));
                }
            }
        }
    }
    out
}

pub(super) fn try_sample_with_limit(
    cx: &mut Context,
    goal: u32,
    constraints: &[u32],
    assumptions: Option<&Assumptions>,
    cfg: &Config,
    limit: usize,
    cone_work: u64,
) -> Option<Trial> {
    let mut program = Program::compile_with_limit(cx, goal, constraints, assumptions, limit)?;
    let (unsat_pts, cone_pins) = if cone_work != 0 {
        let req_terms = collect_required_program_conjuncts(&program);
        analyze_small_cones(&program, &req_terms, cone_work)
    } else {
        (None, Vec::new())
    };
    if let Some(pts) = unsat_pts
        && pts <= u64::from(cfg.samples)
    {
        return Some(Trial {
            samples: 64,
            model: None,
            complete: true,
        });
    }
    if cfg.sample_mode == SampleMode::Words {
        program.prioritize_words();
    }
    let mut values = vec![0; program.ops.len()];
    Some(sample_compiled(
        &program,
        cfg.sample_mode,
        cfg.samples,
        cx.meta[goal as usize].ops & (1 << OpCode::Select as u8) != 0,
        &cone_pins,
        &mut values,
    ))
}

fn sample_compiled(
    program: &Program,
    mode: SampleMode,
    samples: u32,
    has_select: bool,
    cone_pins: &[ConePin],
    values: &mut [u64],
) -> Trial {
    let mut inputs = vec![0; program.inputs as usize];
    let mut count = 0;
    let streams = if mode == SampleMode::Words {
        program.streams()
    } else {
        Vec::new()
    };
    for batch in 0..samples.div_ceil(64) {
        let signed_edges = batch == 0 && mode == SampleMode::Random;
        for (k, word) in inputs.iter_mut().enumerate() {
            *word = match mode {
                SampleMode::Random if signed_edges => (sample(0, k as u32) & !0b1100) | 8,
                SampleMode::Random => sample(batch, k as u32),
                SampleMode::Small => small_sample(batch, k as u32),
                SampleMode::Words => {
                    let round = batch / (streams.len() as u32);
                    let mapping = &streams[batch as usize % streams.len()];
                    mapping[k].map_or(0, |bit| small_sample(round, bit))
                }
            };
        }
        if signed_edges {
            // Lanes 2/3 start at zero/ones for each free bit. Flip only free sign
            // bits to cover the signed extrema of each symbol's declared domain.
            // number_inputs stores the free bits in ascending order.
            for s in &program.symbols {
                if let Some(&(bit, wire)) = s.unknown.last()
                    && bit + 1 == s.width.bits()
                {
                    inputs[wire as usize] ^= 0b1100;
                }
            }
            // Seed lanes 8..40 with IEEE-754 special values (zeros, ±1, ±2, ±0.5, ±∞, qNaN,
            // sNaN, subnormals, min_normal, max_finite) for symbols feeding FP ops.
            if program.symbols.iter().any(|s| s.fp_format.is_some()) {
                for (si, s) in program.symbols.iter().enumerate() {
                    let Some(fmt) = s.fp_format else { continue };
                    let specials: Vec<u64> = fmt
                        .special_values()
                        .into_iter()
                        .filter_map(|v| v.to_u64())
                        .collect();
                    if specials.is_empty() {
                        continue;
                    }
                    let n = specials.len();
                    for &(bit, wire) in &s.unknown {
                        let word = &mut inputs[wire as usize];
                        for lane in 8u32..40 {
                            let idx = match lane {
                                8..26 => (lane as usize - 8) % n,
                                _ => {
                                    // Pairwise mixes across distinct symbols (e.g. -0.0 vs +0.0, ∞ vs 0).
                                    ((lane as usize - 26) * (si + 1) + si * 7) % n
                                }
                            };
                            let val_bit = (specials[idx] >> bit) & 1;
                            *word = (*word & !(1u64 << lane)) | (val_bit << lane);
                        }
                    }
                }
            } else {
                program.square_boundaries(&mut inputs);
                program.nested_shift_boundaries(&mut inputs);
            }
            // A selector can take its fallback when *all* words are at their signed
            // extrema. Try the selected payload at an endpoint with independent
            // selector inputs, using four lanes of the same random batch.
            if matches!(
                program.ops[program.goal].op,
                Op::Compare(CmpOp::Slt | CmpOp::Sle, ..)
            ) && has_select
                && let Some((t, e)) =
                    program.ops[..=program.goal]
                        .iter()
                        .rev()
                        .find_map(|ins| match ins.op {
                            Op::Select(_, t, e) => Some((t, e)),
                            _ => None,
                        })
            {
                for arm in [t, e] {
                    if let Op::Symbol(i) = program.ops[arm].op {
                        let s = &program.symbols[i];
                        for &(bit, wire) in &s.unknown {
                            let endpoints = if bit + 1 == s.width.bits() {
                                0x50
                            } else {
                                0xa0
                            };
                            let word = &mut inputs[wire as usize];
                            *word = (*word & !0xf0) | endpoints;
                        }
                    }
                }
            }
        }
        // Charge a batch as in the circuit sampler, but the scalar interpreter
        // can stop at its first legal witness instead of evaluating later lanes.
        count += 64;
        let witness = (0..64).find(|&lane| {
            if !cone_pins.is_empty() && (batch > 0 || lane >= 2) {
                program.evaluate_with(
                    |s| {
                        let mut v = Program::symbol_value(&program.symbols[s], &inputs, lane);
                        for &(ps, pm, ref pats) in cone_pins {
                            if ps == s {
                                let idx = (batch as usize * 64 + lane as usize) % pats.len();
                                v = (v & !pm) | pats[idx];
                            }
                        }
                        v
                    },
                    values,
                );
            } else {
                program.evaluate(&inputs, lane, values);
            }
            values[program.goal] == 0 && program.constraints.iter().all(|&c| values[c] != 0)
        });
        if let Some(lane) = witness {
            let model = program
                .symbols
                .iter()
                .enumerate()
                .map(|(si, s)| {
                    let mut v = Program::symbol_value(s, &inputs, lane);
                    if !cone_pins.is_empty() && (batch > 0 || lane >= 2) {
                        for &(ps, pm, ref pats) in cone_pins {
                            if ps == si {
                                let idx = (batch as usize * 64 + lane as usize) % pats.len();
                                v = (v & !pm) | pats[idx];
                            }
                        }
                    }
                    (s.key.clone(), BitVec::from_u64(s.width, v).unwrap())
                })
                .collect();
            return Trial {
                samples: count,
                model: Some(model),
                complete: false,
            };
        }
        // Only the joint ordered stream visits every assignment. Individual and diagonal
        // word streams cannot certify a Cartesian product, even when each word was exhausted.
        // Joint word mappings fix coordinates >= 32 at zero. Conservatively keep both
        // ordered modes on the circuit path when the domain has 32 or more unknown bits.
        let joint_batches = match mode {
            SampleMode::Small => u64::from(batch) + 1,
            SampleMode::Words if (batch as usize).is_multiple_of(streams.len()) => {
                u64::from(batch / streams.len() as u32) + 1
            }
            _ => 0,
        };
        if program.inputs < 32 && joint_batches * 64 >= (1u64 << program.inputs) {
            return Trial {
                samples: count,
                model: None,
                complete: true,
            };
        }
    }
    Trial {
        samples: count,
        model: None,
        complete: false,
    }
}

/// A uniform random word essentially never equals a specific 64-bit case label.
/// Start with a comparison-directed batch. A bounded predicate can spend one
/// further batch on ordinary free coordinates. Neither kind of miss is a proof.
pub(super) fn guard_samples(
    cx: &mut Context,
    root: u32,
    budget: u32,
) -> Option<(u64, Option<Model>)> {
    // A short select chain can return its fallback on almost every random input,
    // even when a few simultaneous tag equalities reach a different word.
    let n = cx.node(root);
    let mut selected_equality =
        n.op == OpCode::Eq && [n.a, n.b].iter().any(|&i| cx.node(i).op == OpCode::Select);
    let single_word_target =
        matches!(n.op, OpCode::Eq | OpCode::Ne) && n.op == OpCode::Ne && cx.wid(n.a) >= 8;
    let conjunctive = n.op == OpCode::Or || (n.op == OpCode::Not && cx.node(n.a).op == OpCode::And);
    let tall = cx.height(cx.handle(root)).ok()? >= 32;
    // A compact equality can hide a payload behind a product of wide
    // XOR tests. The root is neither a select nor an implication. Try
    // targeted lanes only if lowering finds an actual correlated label.
    let switches_in_word = n.op == OpCode::Eq && cx.wid(n.a) >= 8 && {
        let ops = cx.meta[n.a as usize].ops | cx.meta[n.b as usize].ops;
        let has = |op| ops & (1u128 << op as u8) != 0;
        has(OpCode::Xor) && (has(OpCode::Eq) || has(OpCode::Ne))
    };
    if !selected_equality && !single_word_target && !conjunctive && !tall && !switches_in_word {
        return None;
    }
    // A short implication can contain a full-width equality whose required
    // value is another lane word, not a constant label. Inspect its Boolean
    // spine before deciding whether to compile the word program.
    let mut terms = Vec::new();
    let mut stack = vec![(root, false)];
    let mut word_guard = false;
    let mut bounds = 0;
    let mut offset_bits = Vec::new();
    for _ in 0..128 {
        let Some((i, want)) = stack.pop() else { break };
        let n = cx.node(i);
        match n.op {
            OpCode::Not => stack.push((n.a, !want)),
            OpCode::And if want => stack.extend([(n.a, true), (n.b, true)]),
            OpCode::Or if !want => stack.extend([(n.a, false), (n.b, false)]),
            _ => {
                selected_equality |= !want
                    && n.op == OpCode::Eq
                    && [n.a, n.b].iter().any(|&k| cx.node(k).op == OpCode::Select);
                word_guard |= matches!(n.op, OpCode::Eq | OpCode::Ne)
                    && (n.op == OpCode::Eq) == want
                    && cx.wid(n.a) >= 8;
                bounds += usize::from(
                    matches!(n.op, OpCode::Ult | OpCode::Ule | OpCode::Slt | OpCode::Sle)
                        && (cx.const_val(n.a).is_some() || cx.const_val(n.b).is_some()),
                );
                if n.op == OpCode::Extract && n.width == 1 && n.b < 64 && offset_bits.len() < 16 {
                    let src = cx.node(n.a);
                    if src.op == OpCode::Add
                        && cx.node(src.a).op == OpCode::Sym
                        && let Some(bias) = cx.const_val(src.b).and_then(|v| v.to_u64())
                    {
                        let bit = 1u64 << n.b;
                        offset_bits.push((src.a as usize, bit, bias, if want { bit } else { 0 }));
                    }
                }
                terms.push((i as usize, want));
            }
        }
    }
    let guarded = (word_guard && (terms.len() > 1 || single_word_target)) || offset_bits.len() >= 2;
    if !selected_equality && !guarded && bounds < 2 && !tall && !switches_in_word {
        return None;
    }
    let limit = if tall || selected_equality {
        32_768
    } else if switches_in_word {
        256
    } else {
        127
    };
    let (mut p, slots) = Program::lower(cx, root, &[], limit)?;
    offset_bits.sort_unstable_by_key(|&(_, bit, _, _)| bit);
    for (s, ..) in &mut offset_bits {
        let Op::Symbol(symbol) = p.ops[slots[&(*s as u32)]].op else {
            return None;
        };
        *s = symbol;
    }
    let compact_guard =
        (guarded || bounds >= 2) && p.ops.len() < 128 && (terms.len() > 1 || p.ops.len() >= 12);
    let needs_switch = !selected_equality && !compact_guard && (!tall || p.ops.len() < 128);
    if needs_switch && !switches_in_word {
        return None;
    }
    let mut labels = vec![Vec::new(); p.symbols.len()];
    let mut cases = Vec::new();
    for ins in &p.ops {
        let Op::Compare(op, a, b, _) = ins.op else {
            continue;
        };
        let Some(target) = guard::Target::literal(&p, a, b) else {
            continue;
        };
        // A low-word case label is a useful full-word seed too (high bits zero).
        // Keep the projected comparison as an inversion target on other lanes.
        let label = match p.ops[target.slot].op {
            Op::Symbol(s) => Some(s),
            Op::Extract(base, 0) if matches!(op, CmpOp::Eq | CmpOp::Ne) => match p.ops[base].op {
                Op::Symbol(s) => Some(s),
                _ => None,
            },
            _ => None,
        };
        if let Some(s) = label
            && labels[s].len() < 8
            && !labels[s].contains(&target.value)
        {
            labels[s].push(target.value);
        }
        if !matches!(p.ops[target.slot].op, Op::Symbol(_))
            && matches!(op, CmpOp::Eq | CmpOp::Ne)
            && cases.len() < 64
        {
            cases.push(target);
        }
    }
    let switches = guard::XorLabels::collect(&p, cases.iter().copied());
    if needs_switch && switches.is_empty() {
        return None;
    }
    let mut mixer_seed: Vec<(usize, u64)> = Vec::new();
    if super::mixer::may_contain_mixer(cx, root) {
        for (sym_key, bv) in super::mixer::candidate_symbol_patches(cx, root) {
            if let Some(val) = bv.to_u64()
                && let Some(slot) = p.symbols.iter().position(|s| s.key == sym_key)
            {
                if labels[slot].len() < 8 && !labels[slot].contains(&val) {
                    labels[slot].push(val);
                }
                if !mixer_seed.iter().any(|&(s, _)| s == slot) {
                    mixer_seed.push((slot, val));
                }
            }
        }
    }
    if selected_equality
        && p.ops.len() < 128
        && labels.iter().all(Vec::is_empty)
        && cases.is_empty()
    {
        return None;
    }
    let mut values = vec![0; p.ops.len()];
    let mut assignment = vec![0; p.symbols.len()];
    // If the original question is an implication, keep assignments close to
    // satisfying its counterexample conjuncts. Ranking never decides the result.
    let mut fields = Vec::new();
    let mut bit_pins: Vec<(usize, u64, u64)> = Vec::new();
    for (i, want) in &mut terms {
        let node = *i as u32;
        *i = slots[&node];
        if *want
            && cx.node(node).op == OpCode::Eq
            && fields.len() < 8
            && let Some(f) = crate::expr::field::field(cx, node)
            && (1..=64).contains(&f.mask.count_ones())
            && let Some(&slot) = slots.get(&f.base)
            && let Op::Symbol(s) = p.ops[slot].op
        {
            fields.push((s, f));
        } else if bit_pins.len() < 16 {
            let nd = cx.node(node);
            if nd.op == OpCode::Sym
                && nd.width == 1
                && let Op::Symbol(s) = p.ops[*i].op
            {
                bit_pins.push((s, 1, u64::from(*want)));
            } else if nd.op == OpCode::Extract
                && nd.width == 1
                && nd.b < 64
                && let Some(&base_slot) = slots.get(&nd.a)
                && let Op::Symbol(s) = p.ops[base_slot].op
            {
                let bit = nd.b;
                bit_pins.push((s, 1u64 << bit, u64::from(*want) << bit));
            } else if let Op::Compare(op @ (CmpOp::Eq | CmpOp::Ne), a, b, _) = p.ops[*i].op
                && (op == CmpOp::Eq) == *want
                && let Some(target) = guard::Target::literal(&p, a, b)
                && let Op::Concat(hi, lo, lo_bits) = p.ops[target.slot].op
            {
                let sym_slice = |slot: usize| -> Option<(usize, u16)> {
                    match p.ops[slot].op {
                        Op::Symbol(s) => Some((s, 0)),
                        Op::Extract(base, off) => match p.ops[base].op {
                            Op::Symbol(s) => Some((s, off)),
                            _ => None,
                        },
                        _ => None,
                    }
                };
                if let Some((s_lo, off_lo)) = sym_slice(lo) {
                    let m = p.ops[lo].mask;
                    bit_pins.push((s_lo, m << off_lo, (target.value & m) << off_lo));
                }
                if let Some((s_hi, off_hi)) = sym_slice(hi) {
                    let m = p.ops[hi].mask;
                    bit_pins.push((s_hi, m << off_hi, ((target.value >> lo_bits) & m) << off_hi));
                }
            }
        }
    }
    let required: Vec<_> = terms
        .iter()
        .filter_map(|&(i, want)| match p.ops[i].op {
            Op::Compare(op @ (CmpOp::Eq | CmpOp::Ne), a, b, _) if (op == CmpOp::Eq) == want => {
                Some(
                    guard::Target::literal(&p, a, b)
                        .map_or(guard::Requirement::Equal(a, b), guard::Requirement::Value),
                )
            }
            Op::Compare(..) => None,
            _ if compact_guard => Some(guard::Requirement::Value(guard::Target {
                slot: i,
                value: u64::from(want),
            })),
            _ => None,
        })
        .collect();
    let ranges = guard::intervals(&p, &terms);
    let pins = guard::XorLabels::collect(
        &p,
        required.iter().filter_map(|r| match r {
            guard::Requirement::Value(target) => Some(*target),
            guard::Requirement::Equal(..) => None,
        }),
    );
    let (_, cone_pins) = analyze_small_cones(&p, &terms, u64::MAX);
    let mut best = assignment.clone();
    let mut distance = u32::MAX;
    let mut offset = None;
    let field_constrained = !fields.is_empty() || !bit_pins.is_empty() || !cone_pins.is_empty();
    let mut boundary = None;
    for lane in 0..64 {
        // A known field has a constructive inverse. Vary its free bits on
        // fresh lanes instead of repairing unrelated internal case labels.
        let field_lane = field_constrained && terms.len() > 1 && (8..48).contains(&lane);
        // Try the structural inverse and weighted terms first. Later lanes
        // can repair one hidden addend, each from the same legal zero seed.
        let coordinate = (lane as usize).checked_sub(32).and_then(|i| {
            let (d, both_signs): (u64, bool) = offset?;
            let (s, delta) = if both_signs {
                (
                    i / 2,
                    if i.is_multiple_of(2) {
                        d
                    } else {
                        d.wrapping_neg()
                    },
                )
            } else {
                (i, d)
            };
            (s < p.symbols.len()).then_some((s, delta))
        });
        // Spend the last two lanes of a missed implication on a correlated pair.
        // No proposal is an answer until the whole original predicate fails.
        if lane == 62 && terms.len() > 1 {
            boundary = guard::BoundaryPair::find(&p, &terms);
        }
        let patch = if let Some(pair) = &boundary {
            pair.point(&p, &values, &mut assignment, lane == 62)
        } else if let Some((s, delta)) = coordinate {
            for (v, sym) in assignment.iter_mut().zip(&p.symbols) {
                *v = sym.ones;
            }
            let sym = &p.symbols[s];
            Some((s, sym.ones | (sym.ones.wrapping_add(delta) & sym.free)))
        } else if compact_guard && lane >= 2 && lane % 8 != 0 {
            // Keep a repaired conjunct when repairing the next one; independent
            // wide constraints are unlikely to hold on the same fresh random lane.
            guard::propose(&p, &values, &required, &ranges, &cases, lane as usize)
        } else if !compact_guard
            && !field_lane
            && lane >= 8
            && lane & 3 < 2
            && (!required.is_empty() || !cases.is_empty() || !ranges.is_empty())
        {
            let round = (lane / 4 * 2 + lane % 4) as usize;
            guard::propose(&p, &values, &required, &ranges, &cases, round)
        } else {
            None
        };
        if let Some((s, v)) = patch {
            assignment[s] = v;
        } else if boundary.is_none() && !mixer_seed.is_empty() && (lane == 2 || lane == 3) {
            let fill = if lane == 2 { 0 } else { u64::MAX };
            for (i, val) in assignment.iter_mut().enumerate() {
                *val = p.symbols[i].ones | (fill & p.symbols[i].free);
            }
            for &(s, mv) in &mixer_seed {
                let sym = &p.symbols[s];
                assignment[s] = sym.ones | (mv & sym.free);
            }
        } else if boundary.is_none() {
            for (i, val) in assignment.iter_mut().enumerate() {
                let rand = sample(lane + 1, i as u32);
                if !field_lane && lane >= 32 && lane % 4 == 3 && terms.len() > 1 && rand & 3 != 0 {
                    *val = best[i];
                    continue;
                }
                let v = match lane {
                    0 => 0,
                    1 => u64::MAX,
                    // A large guard already tried the unsigned endpoints in lanes 0/1.
                    // Try the signed endpoints too, before biasing words toward labels.
                    4 | 5 if !compact_guard => {
                        let sign = 1 << (p.symbols[i].width.bits() - 1);
                        if lane == 4 { sign } else { !sign }
                    }
                    _ if !labels[i].is_empty() && rand & 7 != 0 => {
                        labels[i][(rand >> 32) as usize % labels[i].len()]
                    }
                    _ if field_lane || compact_guard => rand,
                    _ if lane & 3 == 0 => 0,
                    _ if lane & 3 == 1 => u64::MAX,
                    _ => rand,
                };
                *val = p.symbols[i].ones | (v & p.symbols[i].free);
            }
        }
        // Stay inside mandatory masked equalities while varying their free
        // bits. Do not override declarations or overwrite the extremal seeds.
        if lane >= 2 {
            for &(s, field) in &fields {
                let sym = &p.symbols[s];
                let v = field.seed(assignment[s]) & mask(sym.width.bits());
                if v & !sym.free == sym.ones {
                    assignment[s] = v;
                }
            }
            for &(s, m, val) in &bit_pins {
                let sym = &p.symbols[s];
                let v = ((assignment[s] & !m) | val) & mask(sym.width.bits());
                if v & !sym.free == sym.ones {
                    assignment[s] = v;
                }
            }
            for &(s, m, ref pats) in &cone_pins {
                let sym = &p.symbols[s];
                let pat = pats[lane as usize % pats.len()];
                let v = ((assignment[s] & !m) | pat) & mask(sym.width.bits());
                if v & !sym.free == sym.ones {
                    assignment[s] = v;
                }
            }
        }
        // Flipping bit j flips bit j of x + k and leaves every lower bit
        // unchanged. Repair low bits first, without guessing a carry or changing
        // any declared bit. Preserve half the original lanes for other repairs.
        if lane >= 32 {
            for &(s, bit, bias, target) in &offset_bits {
                let flip = (assignment[s].wrapping_add(bias) ^ target) & bit;
                assignment[s] ^= flip & p.symbols[s].free;
            }
        }
        if (8..62).contains(&lane) {
            let one_group = !(needs_switch && lane >= 48);
            switches.seed(&p, &mut assignment, one_group.then_some(lane as usize - 8));
            pins.seed(&p, &mut assignment, None);
        }
        p.evaluate_with(|s| assignment[s], &mut values);
        if lane == 0 {
            offset = match terms.as_slice() {
                // An equality can hide an additive input on either side. If its net
                // coefficient is ±1, moving just that input by the mismatch repairs
                // it. Other coefficients merely give a sample that must still replay.
                &[(i, want)] => match p.ops[i].op {
                    Op::Compare(op @ (CmpOp::Eq | CmpOp::Ne), a, b, _)
                        if (op == CmpOp::Eq) == want =>
                    {
                        Some((values[a].wrapping_sub(values[b]), true))
                    }
                    _ => None,
                },
                [_, _] if ranges.len() == 1 => ranges[0].offset(&values).map(|d| (d, false)),
                _ => None,
            };
        }
        if values[p.goal] == 0 {
            let model = p
                .symbols
                .iter()
                .zip(assignment)
                .map(|(s, v)| (s.key.clone(), BitVec::from_u64(s.width, v).unwrap()))
                .collect();
            return Some((u64::from(lane) + 1, Some(model)));
        }
        if terms.len() > 1 {
            let rank = terms
                .iter()
                .map(|&(i, want)| {
                    if (values[i] != 0) == want {
                        return 0;
                    }
                    64 + match p.ops[i].op {
                        Op::Compare(CmpOp::Eq | CmpOp::Ne, a, b, _) => {
                            (values[a] ^ values[b]).count_ones()
                        }
                        Op::Compare(CmpOp::Ult | CmpOp::Ule, a, b, _) => {
                            1 + values[a].abs_diff(values[b]).checked_ilog2().unwrap_or(0)
                        }
                        Op::Compare(CmpOp::Slt | CmpOp::Sle, a, b, w) => {
                            1 + signed(values[a], w)
                                .abs_diff(signed(values[b], w))
                                .checked_ilog2()
                                .unwrap_or(0)
                        }
                        _ => 1,
                    }
                })
                .sum();
            if rank <= distance {
                distance = rank;
                best.copy_from_slice(&assignment);
            }
        }
    }
    // Labels can steer lanes away from a nonzero masked bit or a differing
    // selected payload. Sample free coordinates before simplifying away those
    // words or separating a range's bounds. Reuse the lowered program and
    // leave a batch for the ordinary circuit on a miss.
    if budget >= 192
        && p.ops.len() <= 1024
        && (terms.len() > 2 && ranges.iter().any(|r| r.two_sided(&p))
            || n.op == OpCode::Eq
                && cx.const_val(n.b).is_some_and(|v| v.is_zero())
                && cx.node(n.a).op == OpCode::And
            || selected_equality && p.ops.len() >= 128)
    {
        p.number_inputs();
        let trial = sample_compiled(&p, SampleMode::Random, 64, false, &cone_pins, &mut values);
        return Some((64 + trial.samples, trial.model));
    }
    Some((64, None))
}

/// Full enumeration when the caller explicitly admits the input width, or when escalation's
/// work allowance covers the entire program. Incomplete coverage never yields a proof.
pub(super) fn try_enumerate(
    cx: &mut Context,
    goal: u32,
    constraints: &[u32],
    assumptions: Option<&Assumptions>,
    cfg: &Config,
    deadline: Option<crate::engine::Deadline<'_>>,
    threads: &Threads,
) -> Option<(super::Outcome, u64)> {
    let program =
        Program::compile_with_limit(cx, goal, constraints, assumptions, EARLY_ENUM_MAX_NODES)?;
    let limit = if cfg.exhaustive_inputs != 0 {
        cfg.exhaustive_inputs
    } else {
        let total = 1u64.checked_shl(program.inputs)?;
        if total > cfg.enumeration_work / program.ops.len().max(1) as u64 {
            return None;
        }
        program.inputs as u8
    };
    let (found, evaluated) = program.exhaust(limit, deadline, threads)?;
    let outcome = match found {
        exhaust::Exhausted::Holds => super::Outcome::Proved(None),
        exhaust::Exhausted::Deadline => super::Outcome::Unknown(super::Unknown::Deadline),
        exhaust::Exhausted::Fails(values) => super::Outcome::Refuted(
            program
                .symbols
                .iter()
                .zip(values)
                .map(|(s, v)| (s.key.clone(), BitVec::from_u64(s.width, v).unwrap()))
                .collect(),
        ),
    };
    Some((outcome, evaluated))
}

/// Partitions `constraints` into those transitively sharing at least one symbol with `root`
/// (`connected`) and whether any constraint was disjoint (`has_disjoint`).
fn partition_connected_constraints(
    cx: &mut Context,
    root: u32,
    constraints: &[u32],
) -> (Vec<u32>, bool) {
    if constraints.is_empty() {
        return (Vec::new(), false);
    }
    let sym_set = |cx: &mut Context, id: u32| -> Vec<crate::SymbolId> {
        cx.symbols_in(&[cx.handle(id)]).unwrap_or_default()
    };
    let mut live = sym_set(cx, root);
    let c_syms: Vec<Vec<crate::SymbolId>> = constraints.iter().map(|&c| sym_set(cx, c)).collect();
    let mut taken = vec![false; constraints.len()];
    let mut changed = true;
    while changed {
        changed = false;
        for (i, syms) in c_syms.iter().enumerate() {
            if taken[i] {
                continue;
            }
            if syms.iter().any(|s| live.contains(s)) {
                taken[i] = true;
                changed = true;
                for &s in syms {
                    if !live.contains(&s) {
                        live.push(s);
                    }
                }
            }
        }
    }
    let mut connected = Vec::new();
    let mut has_disjoint = false;
    for (i, &c) in constraints.iter().enumerate() {
        if taken[i] {
            connected.push(c);
        } else {
            has_disjoint = true;
        }
    }
    (connected, has_disjoint)
}

/// Early pre-simplification demanded-bits exhaustive evaluation for large DAGs (`<= 65,536` nodes)
/// whose total demanded free input bits are small (`<= max_bits`).
///
/// Returns the outcome, assignment count, word evaluation count, and whether constraints were
/// disjoint from the goal. When the last flag is
/// `true`, `Outcome::Proved(None)` is unconditionally sound (strengthening the antecedent preserves
/// validity), whereas `Outcome::Refuted(model)` MUST be verified against the full root.
pub(super) fn try_early_enumerate(
    cx: &mut Context,
    goal: u32,
    constraints: &[u32],
    assumptions: Option<&Assumptions>,
    cfg: &Config,
    deadline: Option<crate::engine::Deadline<'_>>,
    threads: &Threads,
) -> Option<(super::Outcome, u64, u64, bool)> {
    let max_bits = cfg
        .early_enumeration_bits
        .min(16)
        .max(cfg.exhaustive_inputs);
    if max_bits == 0 || cfg.enumeration_work == 0 {
        return None;
    }
    let (connected, has_disjoint) = partition_connected_constraints(cx, goal, constraints);
    let program =
        Program::compile_with_limit(cx, goal, &connected, assumptions, EARLY_ENUM_MAX_NODES)?;
    if program.inputs > u32::from(max_bits) {
        return None;
    }
    let total = 1u64.checked_shl(program.inputs)?;
    let max_evals = if cfg.exhaustive_inputs != 0 {
        cfg.enumeration_work
    } else {
        cfg.enumeration_work.min(EARLY_ENUM_MAX_EVALS)
    };
    if total.saturating_mul(program.ops.len().max(1) as u64) > max_evals {
        return None;
    }
    let (found, evaluated) = program.exhaust(max_bits, deadline, threads)?;
    let outcome = match found {
        exhaust::Exhausted::Holds => super::Outcome::Proved(None),
        exhaust::Exhausted::Deadline => super::Outcome::Unknown(super::Unknown::Deadline),
        exhaust::Exhausted::Fails(values) => super::Outcome::Refuted(
            program
                .symbols
                .iter()
                .zip(values)
                .map(|(s, v)| (s.key.clone(), BitVec::from_u64(s.width, v).unwrap()))
                .collect(),
        ),
    };
    let word_evaluations = evaluated.saturating_mul(program.ops.len().max(1) as u64);
    Some((outcome, evaluated, word_evaluations, has_disjoint))
}

/// Exact classification of a multi-bit expression over its demanded input bits
/// (see [`super::analyze_small_domain`]).
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum SmallDomain {
    /// No assignment of the connected demanded input bits satisfies the assumptions.
    Infeasible,
    /// Expression evaluates to a single constant on every feasible assignment.
    Constant(BitVec),
    /// Expression equals an input symbol of the same width on every feasible assignment.
    Symbol(SymbolKey),
    /// Exact sorted set of all distinct values when `<= max_values` exist.
    Values(Vec<BitVec>),
    /// Strictly more than `max_values` distinct values exist and no single symbol matches.
    Varies,
}

/// Configuration and caps for [`super::analyze_small_domain`].
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub struct SmallDomainConfig {
    /// Maximum total demanded free input bits across all symbols (hard cap `16`; default `12`).
    pub max_bits: u8,
    /// Maximum DAG nodes lowered into the word program (default `65_536`).
    pub max_nodes: u32,
    /// Maximum node evaluations `2^bits * nodes` (default `1 << 22`).
    pub max_evals: u64,
    /// Maximum distinct values collected before reporting `Varies` (default `16`).
    pub max_values: usize,
}

setters!(SmallDomainConfig {
    with_max_bits: max_bits: u8,
    with_max_nodes: max_nodes: u32,
    with_max_evals: max_evals: u64,
    with_max_values: max_values: usize,
});

impl Default for SmallDomainConfig {
    fn default() -> Self {
        SmallDomainConfig {
            max_bits: 12,
            max_nodes: EARLY_ENUM_MAX_NODES as u32,
            max_evals: EARLY_ENUM_MAX_EVALS,
            max_values: 16,
        }
    }
}

/// Evaluates `expr` exhaustively over its demanded input bits under `constraints` / `assumptions`,
/// returning `Ok(Some((domain, has_disjoint)))` when the demanded support fits within `cfg`.
pub(crate) fn analyze_small_domain_ids(
    cx: &mut Context,
    expr: u32,
    constraints: &[u32],
    assumptions: Option<&Assumptions>,
    cfg: &SmallDomainConfig,
    deadline: Option<crate::engine::Deadline<'_>>,
) -> Option<(SmallDomain, bool)> {
    let w = cx.wid(expr);
    if w == 0 || w > 64 {
        return None;
    }
    let max_bits = cfg.max_bits.min(16);
    if max_bits == 0 || cfg.max_nodes == 0 || cfg.max_evals == 0 {
        return None;
    }
    let (connected, has_disjoint) = partition_connected_constraints(cx, expr, constraints);
    let program =
        Program::compile_with_limit(cx, expr, &connected, assumptions, cfg.max_nodes as usize)?;
    if program.inputs > u32::from(max_bits) {
        return None;
    }
    let total = 1u64.checked_shl(program.inputs)?;
    if total.saturating_mul(program.ops.len().max(1) as u64) > cfg.max_evals {
        return None;
    }
    let width = Width::new(w).ok()?;
    let mut vals = vec![0u64; program.ops.len()];
    let mut distinct: Vec<u64> = Vec::new();
    let mut overflow = false;
    // Candidate symbols that could equal `expr` everywhere: same width and no non-fixed bit pruned.
    let mut same_syms: Vec<usize> = program
        .symbols
        .iter()
        .enumerate()
        .filter(|(_, s)| s.width == width && s.pruned == 0)
        .map(|(i, _)| i)
        .collect();
    let mut feasible = false;
    let mut sym_vals = vec![0u64; program.symbols.len()];
    for idx in 0..total {
        if (idx & 1023) == 0
            && let Some(d) = deadline
            && d.clock.now_ticks() >= d.at
        {
            return None;
        }
        for (si, sym) in program.symbols.iter().enumerate() {
            let mut v = sym.ones;
            for &(bit, coord) in &sym.unknown {
                if (idx >> coord) & 1 != 0 {
                    v |= 1u64 << bit;
                }
            }
            sym_vals[si] = v;
        }
        program.evaluate_with(|s| sym_vals[s], &mut vals);
        if !program.constraints.iter().all(|&c| vals[c] != 0) {
            continue;
        }
        feasible = true;
        let out = vals[program.goal];
        same_syms.retain(|&si| sym_vals[si] == out);
        if !overflow && !distinct.contains(&out) {
            if distinct.len() >= cfg.max_values {
                overflow = true;
            } else {
                distinct.push(out);
            }
        }
        if overflow && same_syms.is_empty() {
            return Some((SmallDomain::Varies, has_disjoint));
        }
    }
    if !feasible {
        return Some((SmallDomain::Infeasible, has_disjoint));
    }
    if !overflow && distinct.len() == 1 {
        return Some((
            SmallDomain::Constant(BitVec::wrapping_from_u64(width, distinct[0])),
            has_disjoint,
        ));
    }
    if let Some(&si) = same_syms.first() {
        return Some((
            SmallDomain::Symbol(program.symbols[si].key.clone()),
            has_disjoint,
        ));
    }
    if !overflow {
        distinct.sort_unstable();
        return Some((
            SmallDomain::Values(
                distinct
                    .into_iter()
                    .map(|v| BitVec::wrapping_from_u64(width, v))
                    .collect(),
            ),
            has_disjoint,
        ));
    }
    Some((SmallDomain::Varies, has_disjoint))
}

#[cfg(test)]
mod tests;
