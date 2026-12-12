//! Case splits on a condition mask (called by the linear pass): an operation that reads a
//! value gated by a 1-bit condition `c` (`sext(c)`, `-zext(c)`, `zext(c) * x`, the sign mask
//! `x >>s (W − 1)` of `x <s 0`, or a pure cone of constant-armed selects on `c`) is
//! `select(c, E1, E0)`, with `E1` and `E0` the operation evaluated under `c = 1` and `c = 0`,
//! each in xor/linear normal form. Branchless code spells choices this way: `(x ^ m) - m`
//! negates `x` when `m` is all ones (`select(c, -x, x)`), and `a ^ (a * zext(c)) ^ (b * zext(c))`
//! muxes `select(c, b, a)`. The select replaces the node only when it is smaller.

use super::{Fin, Runner, Stop, linear, xor};
use crate::BitVec;
use crate::expr::{Context, OpCode};
use crate::hash::IdMap;
use crate::ops::CmpOp;

/// Minimum `Meta::ops` bitmask required for `split` to find any candidate below `n`.
const SPLIT_GATE_OPS: u128 = (1u128 << (OpCode::Sext as u8))
    | (1u128 << (OpCode::Zext as u8))
    | (1u128 << (OpCode::AShr as u8))
    | (1u128 << (OpCode::Select as u8));

/// Whether two 1-bit conditions are equal (`Some(false)`) or logical complements (`Some(true)`),
/// including canonicalized comparison complements like `x <s 0` vs `0 <=s x` and `a <u b` vs
/// `b <=u a`.
fn cond_rel(cx: &Context, ca: u32, cb: u32) -> Option<bool> {
    if ca == cb {
        return Some(false);
    }
    if cx.are_bitwise_complements(ca, cb) {
        return Some(true);
    }
    let (wa, ba, oa) = crate::expr::field::bit_literal(cx, ca);
    let (wb, bb, ob) = crate::expr::field::bit_literal(cx, cb);
    ((wa, ba) == (wb, bb)).then_some(oa != ob)
}

#[derive(Clone, Copy)]
enum SplitKey {
    /// A 1-bit condition `c` read via `sext(c)`, `-zext(c)`, `zext(c) * x`, or constant selects.
    Cond(u32),
    /// A cone with a single constant-armed `select` on `c`: committed only if both sides fold to
    /// the same constant (`e1 == e0`).
    SingleConstCond(u32),
    /// Sign mask `x >>s (W − 1)` (`None` condition, built on demand as `x <s 0`).
    SignMask(u32),
}

/// If `n`'s bounded cone (`<= 48` nodes) is a pure function of constants and `select`s on one
/// condition `c` (up to complement), return `(c, select_count)`.
fn const_cone_cond(cx: &Context, n: u32) -> Option<(u32, usize)> {
    if cx.meta[n as usize].ops & (1u128 << (OpCode::Select as u8)) == 0 {
        return None;
    }
    let root = cx.node(n);
    if matches!(
        root.op,
        OpCode::Const | OpCode::Sym | OpCode::Zext | OpCode::Sext
    ) || (root.op == OpCode::Select && cx.is_const(root.b) && cx.is_const(root.c))
    {
        return None;
    }
    let mut cond: Option<u32> = None;
    let mut select_count = 0usize;
    let mut seen: IdMap<u32, ()> = IdMap::default();
    let mut stack = vec![n];
    while let Some(i) = stack.pop() {
        if seen.insert(i, ()).is_some() {
            continue;
        }
        if seen.len() > 48 {
            return None;
        }
        let m = cx.node(i);
        match m.op {
            OpCode::Const => {}
            OpCode::Select => {
                match cond {
                    None => cond = Some(m.a),
                    Some(c) if cond_rel(cx, m.a, c).is_some() => {}
                    Some(_) => return None,
                }
                select_count += 1;
                stack.push(m.b);
                stack.push(m.c);
            }
            OpCode::Sym => return None,
            // A total host call on a constant tuple folds just like a native
            // operator. Leave direct calls to FactFold and opaque inputs alone.
            op if op.as_ext().is_some() && (i == n || cx.is_opaque_call(i)) => return None,
            _ => {
                let mut any = false;
                for ch in m.children() {
                    any = true;
                    stack.push(ch);
                }
                if !any {
                    return None;
                }
            }
        }
    }
    cond.map(|c| (c, select_count))
}

/// Candidate condition masks or 0/1 gates among the bounded operands below `n` (up to 2).
fn masks_in(cx: &Context, n: u32) -> Vec<SplitKey> {
    if cx.meta[n as usize].ops & SPLIT_GATE_OPS == 0 {
        return Vec::new();
    }
    let mut out: Vec<SplitKey> = Vec::new();
    let push_cond = |out: &mut Vec<SplitKey>, c: u32| {
        if !out.iter().any(
            |k| matches!(k, SplitKey::Cond(x) | SplitKey::SingleConstCond(x) if cond_rel(cx, *x, c).is_some()),
        ) {
            out.push(SplitKey::Cond(c));
        }
    };
    let root = cx.node(n);
    if root.width >= 2
        && matches!(
            root.op,
            OpCode::Add | OpCode::Sub | OpCode::Xor | OpCode::Or | OpCode::And
        )
    {
        let allow_const_mul = matches!(root.op, OpCode::Xor | OpCode::Or | OpCode::And);
        let mut select_conds: Vec<(u32, u32)> = Vec::new();
        let mut seen: IdMap<u32, ()> = IdMap::default();
        let mut queue: Vec<u32> = Vec::with_capacity(24);
        for ch in root.children() {
            if seen.insert(ch, ()).is_none() {
                queue.push(ch);
            }
        }
        let mut head = 0usize;
        while head < queue.len() {
            let m = queue[head];
            head += 1;
            let node = cx.node(m);
            if node.width >= 2 {
                match node.op {
                    OpCode::Sext if cx.wid(node.a) == 1 => push_cond(&mut out, node.a),
                    OpCode::Neg => {
                        let z = cx.node(node.a);
                        if z.op == OpCode::Zext && cx.wid(z.a) == 1 {
                            push_cond(&mut out, z.a);
                        }
                    }
                    OpCode::AShr
                        if cx.const_val(node.b).and_then(|v| v.to_u64())
                            == Some(u64::from(node.width) - 1) =>
                    {
                        if !out
                            .iter()
                            .any(|k| matches!(k, SplitKey::SignMask(x) if *x == m))
                        {
                            out.push(SplitKey::SignMask(m));
                        }
                    }
                    OpCode::Mul => {
                        for (za, other) in [(node.a, node.b), (node.b, node.a)] {
                            let z = cx.node(za);
                            if (z.op == OpCode::Sext
                                || (z.op == OpCode::Zext
                                    && (allow_const_mul || !cx.is_const(other))))
                                && cx.wid(z.a) == 1
                            {
                                push_cond(&mut out, z.a);
                            } else if z.op == OpCode::AShr
                                && cx.const_val(z.b).and_then(|v| v.to_u64())
                                    == Some(u64::from(z.width) - 1)
                                && !out
                                    .iter()
                                    .any(|k| matches!(k, SplitKey::SignMask(x) if *x == za))
                            {
                                out.push(SplitKey::SignMask(za));
                            }
                        }
                    }
                    OpCode::Select => {
                        let both_const = cx.is_const(node.b) && cx.is_const(node.c);
                        let direct_const_add =
                            matches!(root.op, OpCode::Add | OpCode::Sub) && both_const;
                        let zero_arm = cx.const_val(node.b).is_some_and(|v| v.is_zero())
                            || cx.const_val(node.c).is_some_and(|v| v.is_zero());
                        if !direct_const_add {
                            let weight = if !both_const && zero_arm && allow_const_mul {
                                2
                            } else {
                                1
                            };
                            if let Some(entry) = select_conds
                                .iter_mut()
                                .find(|(c, _)| cond_rel(cx, *c, node.a).is_some())
                            {
                                entry.1 += weight;
                            } else {
                                select_conds.push((node.a, weight));
                            }
                        }
                    }
                    _ => {}
                }
            }
            if queue.len() < 24 {
                match node.op {
                    OpCode::Add
                    | OpCode::Sub
                    | OpCode::Neg
                    | OpCode::Not
                    | OpCode::Xor
                    | OpCode::Or
                    | OpCode::And => {
                        for ch in node.children() {
                            if queue.len() < 24 && seen.insert(ch, ()).is_none() {
                                queue.push(ch);
                            }
                        }
                    }
                    OpCode::Shl => {
                        if seen.insert(node.a, ()).is_none() {
                            queue.push(node.a);
                        }
                    }
                    OpCode::Select => {
                        for ch in [node.b, node.c] {
                            if queue.len() < 24 && seen.insert(ch, ()).is_none() {
                                queue.push(ch);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        select_conds.sort_by_key(|&(_, count)| core::cmp::Reverse(count));
        for (c, count) in select_conds {
            if count >= 2 {
                push_cond(&mut out, c);
            }
        }
    }
    if out.is_empty()
        && let Some((c, sel_cnt)) = const_cone_cond(cx, n)
    {
        out.push(if sel_cnt >= 2 {
            SplitKey::Cond(c)
        } else {
            SplitKey::SingleConstCond(c)
        });
    }
    out.truncate(2);
    out
}

/// Collects the bounded BFS cone (`<= 64` nodes) below `n` together with any 1-bit condition nodes
/// equivalent or complementary to `c`, plus the untouched boundary stops just outside the cone.
fn build_shallow_cone(
    cx: &Context,
    n: u32,
    key: SplitKey,
) -> (Vec<u32>, Vec<(u32, bool)>, Vec<u32>) {
    let mut matches = match key {
        SplitKey::Cond(c) | SplitKey::SingleConstCond(c) => vec![(c, false)],
        SplitKey::SignMask(_) => Vec::new(),
    };
    let is_target = |id: u32, matches: &[(u32, bool)]| match key {
        SplitKey::Cond(_) | SplitKey::SingleConstCond(_) => matches.iter().any(|&(q, _)| q == id),
        SplitKey::SignMask(m) => id == m,
    };
    let mut in_cone: IdMap<u32, ()> = IdMap::default();
    let mut queue = Vec::with_capacity(64);
    in_cone.insert(n, ());
    queue.push(n);
    let mut head = 0usize;
    while head < queue.len() {
        let u = queue[head];
        head += 1;
        for ch in cx.node(u).children() {
            if cx.is_const(ch) {
                continue;
            }
            if let SplitKey::Cond(c) | SplitKey::SingleConstCond(c) = key
                && cx.wid(ch) == 1
                && ch != c
                && !matches.iter().any(|&(q, _)| q == ch)
                && let Some(flip) = cond_rel(cx, ch, c)
            {
                matches.push((ch, flip));
            }
            if is_target(ch, &matches) || cx.is_opaque_call(ch) {
                continue;
            }
            if queue.len() < 64 && in_cone.insert(ch, ()).is_none() {
                queue.push(ch);
            }
        }
    }
    let mut stops = Vec::new();
    for &u in &queue {
        for ch in cx.node(u).children() {
            if !cx.is_const(ch) && !in_cone.contains_key(&ch) && !is_target(ch, &matches) {
                // Also record 1-bit matches under a boundary `zext`/`sext` so shallow gates on the
                // cone's rim still fold cleanly.
                let cn = cx.node(ch);
                if let SplitKey::Cond(c) | SplitKey::SingleConstCond(c) = key
                    && matches!(cn.op, OpCode::Zext | OpCode::Sext)
                    && cx.wid(cn.a) == 1
                    && let Some(flip) = cond_rel(cx, cn.a, c)
                {
                    if !matches.iter().any(|&(q, _)| q == cn.a) {
                        matches.push((cn.a, flip));
                    }
                    continue;
                }
                if !stops.contains(&ch) {
                    stops.push(ch);
                }
            }
        }
    }
    queue.sort_unstable();
    (queue, matches, stops)
}

/// Substitutes `repl` inside the precomputed topological `cone` (`<= 64` nodes), leaving every
/// deeper node outside `cone` untouched.
fn subst_shallow(
    cx: &mut Context,
    n: u32,
    cone: &[u32],
    repl: &IdMap<u32, u32>,
) -> Result<u32, crate::Error> {
    if let Some(&v) = repl.get(&n) {
        return Ok(v);
    }
    let mut mapped: IdMap<u32, u32> = IdMap::default();
    for &u in cone {
        let nd = cx.node(u);
        let mut kids = [nd.a, nd.b, nd.c];
        let mut changed = false;
        for (idx, ch) in nd.children().enumerate() {
            let nc = if let Some(&v) = repl.get(&ch) {
                v
            } else if let Some(&v) = mapped.get(&ch) {
                v
            } else {
                let cn = cx.node(ch);
                if matches!(cn.op, OpCode::Zext | OpCode::Sext)
                    && let Some(&v) = repl.get(&cn.a)
                {
                    cx.rebuild(ch, [v, cn.b, cn.c])?
                } else {
                    ch
                }
            };
            changed |= nc != ch;
            kids[idx] = nc;
        }
        let r = if changed { cx.rebuild(u, kids)? } else { u };
        mapped.insert(u, r);
    }
    Ok(mapped.get(&n).copied().unwrap_or(n))
}

fn split_on(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    key: SplitKey,
    depth: u8,
) -> Result<(u32, Vec<u32>, Fin), Stop> {
    let mut fin = Fin::FINAL;
    let (cone, matches, mut stops) = build_shallow_cone(cx, n, key);
    if cx.meta[n as usize].ops & OpCode::EXT_OPS_MASK != 0 {
        let calls = cone
            .iter()
            .filter(|&&id| cx.node(id).op.as_ext().is_some())
            .count();
        if calls > 0 {
            r.meter
                .charge(crate::engine::budget::Counter::PassWork, 2 * calls as u64)?;
        }
    }
    let fold_known = r.hooks.is_none_or(|h| h.fold_known(cx, cx.handle(n)));
    let mut arm = |r: &mut Runner<'_, '_>,
                   cx: &mut Context,
                   stops: &mut Vec<u32>,
                   want: bool|
     -> Result<u32, Stop> {
        let mut repl: IdMap<u32, u32> = IdMap::default();
        match key {
            SplitKey::Cond(_) | SplitKey::SingleConstCond(_) => {
                let t1 = r.build(cx, |cx| cx.mk_const_u64(1, 1))?;
                let f0 = r.build(cx, |cx| cx.mk_const_u64(1, 0))?;
                for &(q, flip) in &matches {
                    repl.insert(q, if want ^ flip { t1 } else { f0 });
                }
            }
            SplitKey::SignMask(m) => {
                let mw = cx.width_of(m);
                let v = if want {
                    BitVec::ones(mw)
                } else {
                    BitVec::zero(mw)
                };
                let k = r.build(cx, |cx| cx.mk_const(&v))?;
                repl.insert(m, k);
            }
        }
        let mut e = r.build(cx, |cx| subst_shallow(cx, n, &cone, &repl))?;
        if let SplitKey::Cond(c) = key
            && fold_known
            && matches!(
                cx.dag_size(&[cx.handle(e)], 96).map_err(Stop::Error)?,
                crate::expr::Bounded::Exact(_)
            )
        {
            e = r.build(cx, |cx| super::context::specialize_arm(cx, e, c, want))?;
            stops.clear();
        }
        if matches!(
            cx.node(e).op,
            OpCode::Xor | OpCode::Or | OpCode::And | OpCode::Not
        ) {
            let xf = xor::form_of(r, cx, e)?;
            fin = fin.and(xf.fin);
            if !xf.is_atom_of(e) {
                stops.clear();
                e = xor::emit(r, cx, &xf)?;
            }
        }
        if matches!(
            cx.node(e).op,
            OpCode::Add | OpCode::Sub | OpCode::Neg | OpCode::Not | OpCode::Xor | OpCode::Or
        ) {
            let form = linear::form_of(r, cx, e)?;
            fin = fin.and(form.fin);
            if !form.is_atom_of(e) {
                stops.clear();
                e = linear::emit(r, cx, &form)?;
            }
        }
        if depth < 1 && !matches!(key, SplitKey::SingleConstCond(_)) {
            for inner_key in masks_in(cx, e) {
                if matches!(inner_key, SplitKey::SingleConstCond(_)) {
                    continue;
                }
                let sub_before = cx.len() as u32;
                let (e2, _, f2) = split_on(r, cx, e, inner_key, depth + 1)?;
                let old_sz = cx.dag_size(&[cx.handle(e)], 128).map_err(Stop::Error)?;
                let new_sz = cx.dag_size(&[cx.handle(e2)], 128).map_err(Stop::Error)?;
                if let (crate::expr::Bounded::Exact(a), crate::expr::Bounded::Exact(b)) =
                    (old_sz, new_sz)
                    && b < a
                {
                    stops.clear();
                    e = e2;
                    fin = fin.and(f2);
                    break;
                }
                super::discard(r, cx, sub_before);
            }
        }
        Ok(e)
    };
    let e1 = arm(r, cx, &mut stops, true)?;
    let e0 = arm(r, cx, &mut stops, false)?;
    let c = match key {
        SplitKey::Cond(c) | SplitKey::SingleConstCond(c) => c,
        SplitKey::SignMask(m) => {
            let mw = cx.width_of(m);
            let x = cx.node(m).a;
            r.build(cx, |cx| {
                let z = cx.mk_const(&BitVec::zero(mw))?;
                cx.c_cmp(CmpOp::Slt, x, z)
            })?
        }
    };
    let s = r.build(cx, |cx| cx.c_select(c, e1, e0))?;
    Ok((s, stops, fin))
}

/// `n` split on a condition mask it reads, in xor/linear normal form per case, committed when
/// smaller.
pub(super) fn split(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
) -> Result<Option<super::Step>, Stop> {
    let keys = masks_in(cx, n);
    if keys.is_empty() {
        return Ok(None);
    }
    let mut declined = Fin::FINAL;
    for key in keys {
        let before = cx.len() as u32;
        let (e, stops, f) = split_on(r, cx, n, key, 0)?;
        if matches!(key, SplitKey::SingleConstCond(_)) && !cx.is_const(e) {
            super::discard(r, cx, before);
            continue;
        }
        match super::finish(r, cx, super::PassKind::Linear, n, e, before, &stops, f)? {
            super::Step::Normal(df) => declined = declined.and(df),
            step => return Ok(Some(step)),
        }
    }
    Ok(Some(super::Step::Normal(declined)))
}

/// The most nodes of an operation [`by_cases`] looks through for selects.
#[cfg(feature = "mba")]
const CASE_NODES: usize = 96;

/// How far below a select's side [`related`] looks for a value another side reads.
#[cfg(feature = "mba")]
const SIDE_DEPTH: u32 = 3;

/// Whether `a` and `b` read one non-constant value within [`SIDE_DEPTH`] operators of each
/// (or are it).
#[cfg(feature = "mba")]
fn related(cx: &Context, a: u32, b: u32) -> bool {
    let below = |root: u32| {
        let mut out: Vec<u32> = Vec::new();
        let mut stack = vec![(root, 0u32)];
        while let Some((i, d)) = stack.pop() {
            if cx.const_val(i).is_some() || out.contains(&i) {
                continue;
            }
            out.push(i);
            if d < SIDE_DEPTH && !cx.is_opaque_call(i) {
                stack.extend(cx.node(i).children().map(|c| (c, d + 1)));
            }
        }
        out
    };
    let seen = below(a);
    below(b).iter().any(|i| seen.contains(i))
}

/// The operation `n` that reads two or more selects on one condition `c`, written as
/// `select(c, E1, E0)`: `E1` and `E0` are `n` with every such select replaced by its side, each
/// simplified by `part` (the MBA phase). An identity written over a value that is a select
/// (`(v | k) + (v & k)`, which is `v + k`) holds on each side, and is hidden once a pass has
/// written one of its terms into the select's sides (`select(c, a & k, b & k)`): the terms then
/// read two selects no test relates. The select replaces the node only when it is smaller;
/// `None` when no pair has related arms (both arms on one side may be constants).
#[cfg(feature = "mba")]
pub(super) fn by_cases(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    part: &mut impl FnMut(&mut Runner<'_, '_>, &mut Context, u32) -> Result<Option<u32>, Stop>,
) -> Result<Option<super::Step>, Stop> {
    let node = cx.node(n);
    let inner_op = |id: u32| {
        matches!(
            cx.node(id).op,
            OpCode::Add | OpCode::Sub | OpCode::Xor | OpCode::Or | OpCode::And
        )
    };
    // Scaling by an even factor, shifting, masking, or truncating a difference can discard
    // high columns that differ before the outer wrapper.
    let wrapped = match node.op {
        OpCode::Mul => {
            cx.const_val(node.b)
                .is_some_and(|v| v.bit(0) == Some(false))
                && inner_op(node.a)
        }
        OpCode::Shl | OpCode::And => cx.node(node.b).op == OpCode::Const && inner_op(node.a),
        OpCode::Extract => node.b == 0 && inner_op(node.a),
        _ => false,
    };
    if node.width < 2 || !(wrapped || inner_op(n)) {
        return Ok(None);
    }
    // The selects below `n`, through the operators of a fragment and casts.
    let mut selects: Vec<u32> = Vec::new();
    let mut seen_mul = false;
    let mut seen: IdMap<u32, ()> = IdMap::default();
    let mut stack: Vec<u32> = node.children().collect();
    while let Some(i) = stack.pop() {
        if seen.insert(i, ()).is_some() {
            continue;
        }
        if seen.len() > CASE_NODES {
            return Ok(None);
        }
        let m = cx.node(i);
        match m.op {
            OpCode::Select => selects.push(i),
            OpCode::Add
            | OpCode::Sub
            | OpCode::Neg
            | OpCode::Not
            | OpCode::And
            | OpCode::Or
            | OpCode::Xor
            | OpCode::Mul
            | OpCode::Shl
            | OpCode::Zext
            | OpCode::Sext
            | OpCode::Extract => {
                seen_mul |= m.op == OpCode::Mul;
                stack.extend(m.children());
            }
            _ => {}
        }
    }
    let mut found = None;
    'pairs: for (i, &s) in selects.iter().enumerate() {
        let a = cx.node(s);
        for &t in &selects[i + 1..] {
            let b = cx.node(t);
            let Some(flipped) = cond_rel(cx, a.a, b.a) else {
                continue;
            };
            let (bt, be) = if flipped { (b.c, b.b) } else { (b.b, b.c) };
            let fixed_then = cx.node(a.b).op == OpCode::Const && cx.node(bt).op == OpCode::Const;
            let fixed_else = cx.node(a.c).op == OpCode::Const && cx.node(be).op == OpCode::Const;
            if (seen_mul || !(fixed_then && fixed_else))
                && (fixed_then || related(cx, a.b, bt))
                && (fixed_else || related(cx, a.c, be))
            {
                found = Some(a.a);
                break 'pairs;
            }
        }
    }
    let Some(c) = found else {
        return Ok(None);
    };
    r.meter
        .charge(crate::engine::budget::Counter::PassWork, seen.len() as u64)?;
    let before = cx.len() as u32;
    let mut side =
        |r: &mut Runner<'_, '_>, cx: &mut Context, then: bool| -> Result<Option<u32>, Stop> {
            let mut repl: IdMap<u32, u32> = IdMap::default();
            for &s in &selects {
                let m = cx.node(s);
                if let Some(flipped) = cond_rel(cx, m.a, c) {
                    repl.insert(s, if then ^ flipped { m.b } else { m.c });
                }
            }
            let e = r.build(cx, |cx| Ok(cx.substitute_visible_ids(&[n], &repl)?[0]))?;
            if cx.node(e).op == OpCode::Const {
                return Ok(Some(e));
            }
            part(r, cx, e)
        };
    // Only where each side is an identity the MBA phase reads: a split of any operation
    // over two selects, taken where it was smaller, left 38 of 140 measured questions larger
    // (the selects' sides are shared with what the rounds after would have folded).
    let Some(e1) = side(r, cx, true)? else {
        super::discard(r, cx, before);
        return Ok(None);
    };
    let Some(e0) = side(r, cx, false)? else {
        super::discard(r, cx, before);
        return Ok(None);
    };
    let e = r.build(cx, |cx| cx.c_select(c, e1, e0))?;
    // The nodes from before the rewrite that it reads.
    let mut stops = Vec::new();
    let mut seen: IdMap<u32, ()> = IdMap::default();
    let mut todo = vec![e];
    while let Some(i) = todo.pop() {
        if seen.insert(i, ()).is_some() {
            continue;
        }
        if i < before {
            stops.push(i);
        } else {
            todo.extend(cx.node(i).children());
        }
    }
    super::finish(
        r,
        cx,
        super::PassKind::Mba,
        n,
        e,
        before,
        &stops,
        Fin::FINAL,
    )
    .map(Some)
}
