//! Small numerical projections inside large assertion sets.
//!
//! Shared mode variables can tie a short arithmetic obligation to a
//! large table of unrelated constants or memory reads. Select a bounded
//! connected part using wider symbols, retaining separately any direct
//! bindings of small selectors. Every retained expression is an original
//! assertion. We only consume a refutation, so omitting edges or entire
//! assertions cannot invalidate the conclusion.

use super::{Context, Counter, Expr, IdMap, IdSet, Meter, OpCode};

fn fixed_selector(cx: &Context, id: u32) -> Option<u32> {
    let n = cx.node(id);
    if n.op != OpCode::Eq || cx.wid(n.a) > 3 {
        return None;
    }
    [(n.a, n.b), (n.b, n.a)]
        .into_iter()
        .find_map(|(x, k)| (cx.node(x).op == OpCode::Sym && cx.is_const(k)).then_some(x))
}

pub(super) fn related(cx: &Context, es: &[Expr], meter: &mut Meter<'_>) -> Option<Vec<Expr>> {
    const DIV: u128 = 1 << OpCode::FDiv as u8;
    const CAST: u128 = (1 << OpCode::FToS as u8) | (1 << OpCode::FToU as u8);
    let mut group = Vec::new();
    for (i, e) in es.iter().enumerate() {
        let ops = cx.meta[e.index() as usize].ops;
        if ops & DIV != 0 && ops & CAST != 0 && cx.node(e.index()).op != OpCode::ArrEq {
            group.push(i);
            if group.len() == 4 {
                break;
            }
        }
    }
    if group.is_empty() {
        return None;
    }
    meter.charge(Counter::PassWork, 4 * es.len() as u64).ok()?;
    let mut fixed = IdMap::default();
    let mut vars = vec![Vec::<u32>::new(); es.len()];
    let mut users = IdMap::<u32, Vec<usize>>::default();
    let mut stack = Vec::new();
    let mut seen = IdSet::default();
    let mut left = 32768u32;
    for (i, e) in es.iter().enumerate() {
        let id = e.index();
        if cx.node(id).op == OpCode::ArrEq {
            continue;
        }
        if let Some(key) = fixed_selector(cx, id) {
            fixed.entry(key).or_insert(i);
            continue;
        }
        seen.clear();
        stack.clear();
        seen.insert(id);
        stack.push(id);
        while let Some(k) = stack.pop() {
            left = left.checked_sub(1)?;
            meter.visit().ok()?;
            if seen.len() > 256 {
                break;
            }
            let n = cx.node(k);
            // The identical read is a shared word. Do not follow the
            // array history or assume that two different reads alias.
            if matches!(n.op, OpCode::Sym | OpCode::ArrSelect) {
                vars[i].push(k);
                if cx.wid(k) > 3 {
                    users.entry(k).or_default().push(i);
                }
                continue;
            }
            if n.op == OpCode::ArrEq {
                continue;
            }
            for child in n.children() {
                if !cx.is_const(child) && seen.insert(child) {
                    stack.push(child);
                }
            }
        }
    }
    let mut at = 0;
    while at < group.len() && group.len() < 28 {
        for &x in &vars[group[at]] {
            let Some(indices) = users.remove(&x) else {
                continue;
            };
            for i in indices {
                if group.len() == 28 {
                    break;
                }
                if !group.contains(&i) {
                    group.push(i)
                }
            }
        }
        at += 1;
    }
    for i in 0..group.len() {
        for x in &vars[group[i]] {
            if group.len() == 32 {
                break;
            }
            if let Some(j) = fixed.remove(x) {
                group.push(j);
            }
        }
    }
    group.sort_unstable();
    Some(group.into_iter().map(|i| es[i]).collect())
}
