//! Refute missed lookups of a value known to be present in a finite table.
//!
//! Fix an index w with table[w] = key. Each required miss table[q] != key
//! makes any entailed non-strict order between those cells strict. This
//! determines comparisons with the key that may drive later addresses.
//! A lookup equal to the witness contradicts its mandatory miss. We must
//! obtain a contradiction for every possible witness position.

use super::{BitVec, Config, Context, Counter, Expr, IdMap, IdSet, Meter, OpCode, parts};

fn read(cx: &Context, array: u32, id: u32) -> Option<u32> {
    let n = cx.node(id);
    (n.op == OpCode::ArrSelect && n.a == array).then_some(n.b)
}

/// An asserted comparison entails a non-strict edge in its own order.
/// Keep signed and unsigned facts separate.
fn edge(cx: &Context, id: u32, positive: bool) -> Option<(u32, bool, usize, usize)> {
    let n = cx.node(id);
    let signed = match n.op {
        OpCode::Ult | OpCode::Ule => false,
        OpCode::Slt | OpCode::Sle => true,
        _ => return None,
    };
    let a = cx.node(n.a);
    if a.op != OpCode::ArrSelect || cx.wid(a.b) > 8 {
        return None;
    }
    let b = read(cx, a.a, n.b)?;
    let i = cx.const_val(a.b)?.to_u64()? as usize;
    let j = cx.const_val(b)?.to_u64()? as usize;
    let (lo, hi) = if positive { (i, j) } else { (j, i) };
    Some((a.a, signed, lo, hi))
}

fn closure(graph: &[Vec<usize>], origin: usize) -> Vec<bool> {
    let mut pending = vec![origin];
    let mut seen = vec![false; graph.len()];
    seen[origin] = true;
    while let Some(i) = pending.pop() {
        for &j in &graph[i] {
            if !seen[j] {
                seen[j] = true;
                pending.push(j);
            }
        }
    }
    seen
}

struct Lookup {
    array: u32,
    signed: bool,
    key: u32,
    anchor: u32,
    misses: IdSet<u32>,
    smaller: Vec<Vec<usize>>,
    larger: Vec<Vec<usize>>,
}

impl Lookup {
    fn parse(
        cx: &Context,
        facts: &[(u32, bool)],
        cfg: &Config,
        meter: &mut Meter<'_>,
    ) -> Option<Self> {
        meter
            .charge(Counter::NodeVisits, 2 * facts.len() as u64)
            .ok()?;
        let (array, signed, _, _) = facts.iter().find_map(|&(id, p)| edge(cx, id, p))?;
        let (iw, _) = cx.array_sort_of(array)?;
        let size = 1usize << iw.bits();
        if size > cfg.max_nodes {
            return None;
        }
        meter
            .charge(Counter::PassWork, (2 * size + 4 * facts.len()) as u64)
            .ok()?;
        let mut smaller = vec![Vec::new(); size];
        let mut larger = vec![Vec::new(); size];
        // An update witnesses the presence of its last written value.
        // An asserted equality can witness membership in any table.
        let mut present = IdMap::default();
        let table = cx.node(array);
        if table.op == OpCode::ArrStore {
            present.insert(table.c, table.b);
        }
        let mut different = Vec::new();
        for &(id, positive) in facts {
            if let Some((a, s, lo, hi)) = edge(cx, id, positive)
                && a == array
                && s == signed
            {
                smaller[hi].push(lo);
                larger[lo].push(hi);
            }
            let n = cx.node(id);
            if matches!(n.op, OpCode::Eq | OpCode::Ne) {
                for (value, key) in [(n.a, n.b), (n.b, n.a)] {
                    if let Some(q) = read(cx, array, value) {
                        if (n.op == OpCode::Eq) == positive {
                            present.insert(key, q);
                        } else {
                            different.push((key, q));
                        }
                    }
                }
            }
        }
        let (key, anchor) = different.iter().find_map(|&(key, _)| {
            let at = present
                .get(&key)
                .copied()
                .or_else(|| read(cx, array, key))?;
            Some((key, at))
        })?;
        let misses = different
            .into_iter()
            .filter_map(|(k, q)| (k == key).then_some(q))
            .collect();
        Some(Self {
            array,
            signed,
            key,
            anchor,
            misses,
            smaller,
            larger,
        })
    }

    /// Use a comparison to drive later addresses only when the query
    /// requires this read to differ from the chosen key.
    fn probe(&self, cx: &Context, id: u32) -> Option<(u32, bool)> {
        let n = cx.node(id);
        if !matches!(n.op, OpCode::Eq | OpCode::Ne)
            && !matches!(
                (self.signed, n.op),
                (true, OpCode::Slt | OpCode::Sle) | (false, OpCode::Ult | OpCode::Ule)
            )
        {
            return None;
        }
        let right = n.a == self.key;
        let other = if right {
            n.b
        } else if n.b == self.key {
            n.a
        } else {
            return None;
        };
        let q = read(cx, self.array, other)?;
        self.misses.contains(&q).then_some((q, right))
    }

    fn excludes(&self, cx: &Context, terms: &[u32], pos: usize) -> bool {
        let less = closure(&self.smaller, pos);
        let more = closure(&self.larger, pos);
        let mut values = IdMap::<u32, BitVec>::default();
        for &id in terms {
            let n = cx.node(id);
            let value = if id == self.anchor {
                BitVec::wrapping_from_u64(cx.width_of(id), pos as u64)
            } else if let Some((q, right)) = self.probe(cx, id) {
                let v = match n.op {
                    OpCode::Eq => false,
                    OpCode::Ne => true,
                    _ => {
                        let Some(i) = values.get(&q).and_then(|v| v.to_u64()) else {
                            continue;
                        };
                        let i = i as usize;
                        if !less[i] && !more[i] {
                            continue;
                        }
                        // A required miss excludes a tie, so < and <= agree.
                        if right { more[i] } else { less[i] }
                    }
                };
                BitVec::from_bool(v)
            } else if n.op == OpCode::Select {
                let Some(cond) = values.get(&n.a) else {
                    continue;
                };
                let branch = if cond.is_zero() { n.c } else { n.b };
                let Some(&v) = values.get(&branch) else {
                    continue;
                };
                v
            } else {
                if n.width > 64
                    || n.op == OpCode::Sym
                    || n.op.is_arr()
                    || n.op.is_fp()
                    || n.op.as_ext().is_some()
                    || !n.children().all(|c| values.contains_key(&c))
                {
                    continue;
                }
                let Ok(v) = cx.eval_node(id, |i| values[&i], |_, _| None) else {
                    continue;
                };
                v
            };
            if self.misses.contains(&id) {
                let i = value.limbs()[0] as usize;
                if less[i] && more[i] {
                    return true;
                }
            }
            values.insert(id, value);
        }
        false
    }
}

pub(super) fn refute(
    cx: &Context,
    es: &[Expr],
    order: &[u32],
    cfg: &Config,
    meter: &mut Meter<'_>,
) -> Option<bool> {
    if order.len() > cfg.max_nodes.min(8192) || es.len() > 512 || cx.any_declared() {
        return None;
    }
    meter.charge(Counter::NodeVisits, order.len() as u64).ok()?;
    if !order.iter().any(|&id| edge(cx, id, true).is_some()) {
        return None;
    }
    let mut facts = Vec::new();
    for e in es {
        facts.extend(parts(cx, (e.index(), true), true, meter)?);
        if facts.len() > 4096 {
            return None;
        }
    }
    let lookup = Lookup::parse(cx, &facts, cfg, meter)?;
    // Only address expressions and their mandatory probe comparisons matter.
    meter.charge(Counter::NodeVisits, order.len() as u64).ok()?;
    let mut needed = lookup.misses.clone();
    let mut terms = Vec::new();
    for &id in order.iter().rev() {
        if needed.contains(&id) {
            terms.push(id);
            let n = cx.node(id);
            if id != lookup.anchor && lookup.probe(cx, id).is_none() && !n.op.is_arr() {
                needed.extend(n.children());
            }
        }
    }
    terms.reverse();
    let size = lookup.larger.len();
    // Bound both graph traversals and every node in the address expressions.
    let work = 2 * (size + facts.len()) + terms.len();
    if work * size > 1 << 20 {
        return None;
    }
    let fixed = cx.const_val(lookup.anchor);
    for pos in 0..size {
        if fixed.is_some_and(|x| x.limbs()[0] as usize != pos) {
            continue;
        }
        meter.charge(Counter::NodeVisits, terms.len() as u64).ok()?;
        meter.charge(Counter::PassWork, work as u64).ok()?;
        meter.deadline_now().ok()?;
        if !lookup.excludes(cx, &terms, pos) {
            return Some(false);
        }
    }
    meter.deadline_now().ok()?;
    Some(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        CmpOp, Error, Width,
        engine::{Budget, Clock, Deadline},
    };

    fn question(
        cx: &mut Context,
        signed: bool,
        stored: bool,
        mixed: bool,
    ) -> Result<Vec<Expr>, Error> {
        let iw = Width::new(2)?;
        let a = cx.array_symbol("input", iw, Width::W8)?;
        let k = cx.symbol("k", Width::W8)?;
        let w = cx.symbol("w", iw)?;
        let mut goals = Vec::new();
        let table = if stored {
            cx.array_store(a, w, k)?
        } else {
            let value = cx.array_select(a, w)?;
            goals.push(cx.eq(value, k)?);
            a
        };
        // Order the data at the four cells in a non-address order.
        let mut indices = Vec::new();
        let mut values = Vec::new();
        for pos in [2, 0, 3, 1] {
            let index = cx.constant(&BitVec::wrapping_from_u64(iw, pos))?;
            indices.push(index);
            values.push(cx.array_select(table, index)?);
        }
        let lt = if signed { CmpOp::Slt } else { CmpOp::Ult };
        for pair in values.windows(2) {
            let inverted = cx.cmp(lt, pair[1], pair[0])?;
            goals.push(cx.not(inverted)?);
        }
        let step = if signed != mixed {
            CmpOp::Sle
        } else {
            CmpOp::Ule
        };
        let first = values[1];
        goals.push(cx.ne(first, k)?);
        let go_right = cx.cmp(step, first, k)?;
        let at = cx.select(go_right, indices[2], indices[0])?;
        let second = cx.array_select(table, at)?;
        goals.push(cx.ne(second, k)?);
        let go_left = cx.cmp(lt, k, second)?;
        let at = cx.select(go_left, indices[0], indices[3])?;
        let third = cx.array_select(table, at)?;
        goals.push(cx.ne(third, k)?);
        Ok(goals)
    }

    fn excludes(cx: &mut Context, es: &[Expr]) -> bool {
        let ids = es.iter().map(|e| e.index()).collect::<Vec<_>>();
        let order = cx.post_order_ids(&ids);
        let mut meter = Meter::new(Budget::default(), None);
        refute(cx, es, &order, &Config::default(), &mut meter).unwrap_or(false)
    }

    #[test]
    fn adaptive_lookups_use_only_required_misses_and_one_order() -> Result<(), Error> {
        for signed in [false, true] {
            for stored in [false, true] {
                let mut cx = Context::new();
                let goals = question(&mut cx, signed, stored, false)?;
                assert!(excludes(&mut cx, &goals));
                assert!(!excludes(&mut cx, &goals[..goals.len() - 1]));
                let guard = cx.symbol("guard", Width::W1)?;
                for j in [0, goals.len() - 3] {
                    let mut optional = goals.clone();
                    optional[j] = cx.or(guard, goals[j])?;
                    assert!(!excludes(&mut cx, &optional));
                }
                let mut cx = Context::new();
                let mixed = question(&mut cx, signed, stored, true)?;
                assert!(!excludes(&mut cx, &mixed));
            }
        }
        Ok(())
    }

    #[test]
    fn incomplete_position_coverage_cannot_refute() -> Result<(), Error> {
        struct Stop;
        impl Clock for Stop {
            fn now_ticks(&self) -> u64 {
                1
            }
        }
        let mut cx = Context::new();
        let goals = question(&mut cx, false, true, false)?;
        let ids = goals.iter().map(|e| e.index()).collect::<Vec<_>>();
        let order = cx.post_order_ids(&ids);
        for (budget, deadline) in [
            (Budget::default().with_pass_work(1), None),
            (Budget::ZERO, None),
            (Budget::default(), Some(Deadline::new(&Stop, 1))),
        ] {
            let mut meter = Meter::new(budget, deadline);
            assert!(refute(&cx, &goals, &order, &Config::default(), &mut meter).is_none());
        }
        let mut meter = Meter::new(Budget::default(), None);
        let tiny = Config {
            max_nodes: 3,
            ..Config::default()
        };
        assert!(refute(&cx, &goals, &order, &tiny, &mut meter).is_none());
        Ok(())
    }
}
