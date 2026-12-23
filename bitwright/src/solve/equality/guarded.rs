//! Search for a small witness to a network of shared word definitions.
//!
//! Congruence of a family of ground applications can contribute quadratically
//! many implications. Start with independent read results. Add only the
//! implications falsified by a candidate, retaining SAT state between trials.
//! Restricting free symbols to small values may lose real solutions. Neither
//! an unsuccessful search nor a conflict in this circuit proves anything.
//! The caller replays every original expression before accepting a model.

use super::{
    BitVec, Context, Counter, Deadline, Decision, Expr, IdMap, Meter, Model, OpCode, prove,
};
use crate::{
    ArrayModel, ArraySymbolId, BinOp, CmpOp, ConcreteArray, FnEnv, SymbolId, SymbolKey, Width,
};
use std::collections::HashMap;

const BITS: u16 = 4;
const MAX_NODES: usize = 1 << 18;
const MAX_READS: usize = 2048;
const ROUNDS: usize = 32;

fn guarded(cx: &Context, id: u32) -> bool {
    let n = cx.node(id);
    n.op == OpCode::Or
        && [n.a, n.b].iter().any(|&kid| {
            let eq = cx.node(kid);
            eq.op == OpCode::Eq
                && cx.node(eq.a).op == OpCode::Sym
                && cx.node(eq.b).op == OpCode::Sym
        })
}

// A direct assignment x = t gives an extra edge from x to t. Walk the
// resulting graph once. A pending image encountered again is a cycle, so
// abandon the trial. A second assignment to x remains an ordinary constraint.
fn images(
    src: &Context,
    tmp: &mut Context,
    order: &[u32],
    defs: &IdMap<u32, u32>,
    meter: &mut Meter<'_>,
) -> Option<IdMap<u32, Option<u32>>> {
    let mut image = IdMap::default();
    let mut stack = Vec::new();
    for &root in order {
        if src.node(root).op == OpCode::ArrSym {
            continue;
        }
        stack.push((root, false));
        while let Some((id, exit)) = stack.pop() {
            let n = src.node(id);
            if !exit {
                if let Some(&done) = image.get(&id) {
                    done?;
                    continue;
                }
                meter.visit().ok()?;
                image.insert(id, None);
                stack.push((id, true));
                if let Some(&rhs) = defs.get(&id) {
                    stack.push((rhs, false));
                } else if n.op != OpCode::ArrSelect {
                    stack.extend(n.children().map(|kid| (kid, false)));
                }
                continue;
            }
            let target = if let Some(rhs) = defs.get(&id) {
                image[rhs]?
            } else if matches!(n.op, OpCode::Sym | OpCode::ArrSelect) {
                // Both scalar inputs and read results are private variables.
                // Keep all arithmetic at the original width after extending.
                let lo = tmp.fresh_symbol(Width::new(n.width.min(BITS)).ok()?).ok()?;
                tmp.c_zext(lo.index(), n.width).ok()?
            } else {
                let mut kids = [0; 3];
                for (i, kid) in n.children().enumerate() {
                    kids[i] = image[&kid]?;
                }
                tmp.import_node(src, id, kids).ok()?
            };
            image.insert(id, Some(target));
        }
    }
    Some(image)
}

struct Trial {
    // All predicates, every original symbol (including eliminated names),
    // then (index, value) for each read. Reuse this order for every replay.
    readouts: Vec<u32>,
    names: Vec<SymbolKey>,
    tables: ArrayModel,
    rows: Vec<usize>,
    active: Vec<Expr>,
    omitted: Vec<bool>,
}

impl Trial {
    fn new(
        src: &Context,
        tmp: &mut Context,
        es: &[Expr],
        order: &[u32],
        meter: &mut Meter<'_>,
    ) -> Option<Self> {
        let mut defs = IdMap::default();
        let mut omitted = Vec::with_capacity(es.len());
        let mut guards = 0;
        for &e in es {
            meter.visit().ok()?;
            let n = src.node(e.index());
            if n.op == OpCode::Eq {
                // In particular, restore a fixed word from the entire
                // constant even when it needs more than BITS low bits.
                for (symbol, rhs) in [(n.b, n.a), (n.a, n.b)] {
                    if src.node(symbol).op == OpCode::Sym {
                        defs.entry(symbol).or_insert(rhs);
                        break;
                    }
                }
            }
            let defer = guarded(src, e.index());
            guards += usize::from(defer);
            omitted.push(defer);
        }
        if defs.len() < 128 {
            return None;
        }
        let mut names = Vec::new();
        let mut tables = Vec::new();
        let mut rows = Vec::new();
        let mut pairs = Vec::new();
        let mut slots = IdMap::default();
        let mut readouts: Vec<_> = es.iter().map(|e| e.index()).collect();
        for &id in order {
            meter.visit().ok()?;
            let n = src.node(id);
            if n.width > 128 {
                return None;
            }
            match n.op {
                OpCode::Sym => {
                    names.push(src.symbol_key(SymbolId(n.a))?.clone());
                    readouts.push(id);
                }
                OpCode::ArrSym => {
                    let (iw, ew) = src.array_sort_of(id)?;
                    let key = src.array_symbol_key(ArraySymbolId(n.a))?.clone();
                    slots.insert(id, tables.len());
                    tables.push((key, ConcreteArray::constant(iw, BitVec::zero(ew))));
                }
                OpCode::ArrSelect if rows.len() < MAX_READS => {
                    rows.push(*slots.get(&n.a)?);
                    pairs.extend([n.b, id]);
                }
                op if op >= OpCode::Ext1o0 => return None,
                _ => {}
            }
        }
        if rows.len() < 32 && (guards < 256 || guards < es.len() / 16) {
            return None;
        }
        readouts.extend(pairs);
        let image = images(src, tmp, order, &defs, meter)?;
        let mut active = Vec::new();
        for (i, id) in readouts.iter_mut().enumerate() {
            meter.visit().ok()?;
            *id = image[id]?;
            if i < es.len() && !omitted[i] {
                match tmp.const_val(*id) {
                    Some(v) if v.is_zero() => return None,
                    Some(_) => (),
                    None => active.push(tmp.handle(*id)),
                }
            }
        }
        Some(Self {
            readouts,
            names,
            active,
            omitted,
            rows,
            tables,
        })
    }

    // One representative suffices to detect disagreement at an index.
    // Comparing a bounded group adds more useful constraints per retry
    // while keeping work linear in the number of reads. Distinct tables
    // never constrain one another.
    fn refine(
        &mut self,
        tmp: &mut Context,
        values: &[BitVec],
        meter: &mut Meter<'_>,
    ) -> Option<()> {
        for (_, array) in &mut self.tables {
            array.entries.clear();
        }
        let mut owner: HashMap<_, Vec<usize>> = HashMap::new();
        let start = self.omitted.len() + self.names.len();
        for (row, &slot) in self.rows.iter().enumerate() {
            meter.charge(Counter::PassWork, 1).ok()?;
            let i = start + 2 * row;
            let (at, v) = (values[i], values[i + 1]);
            let peers = owner.entry((slot, at)).or_default();
            if peers.is_empty() && !v.is_zero() {
                self.tables[slot].1.entries.insert(at, v);
            }
            for &j in peers.iter() {
                meter.charge(Counter::PassWork, 1).ok()?;
                if values[j + 1] == v {
                    continue;
                }
                let diff = tmp
                    .c_cmp(CmpOp::Ne, self.readouts[i], self.readouts[j])
                    .ok()?;
                let same = tmp
                    .c_cmp(CmpOp::Eq, self.readouts[i + 1], self.readouts[j + 1])
                    .ok()?;
                let implication = tmp.c_bin(BinOp::Or, diff, same).ok()?;
                self.active.push(tmp.handle(implication));
            }
            if peers.len() < 16 {
                peers.push(i);
            }
        }
        Some(())
    }

    fn search(
        mut self,
        tmp: &mut Context,
        solver: &mut prove::Incremental,
        caps: prove::Limits,
        meter: &mut Meter<'_>,
        deadline: Option<Deadline<'_>>,
    ) -> Option<(Model, ArrayModel)> {
        meter.deadline_now().ok()?;
        let visits = tmp.post_order_ids(&self.readouts).len();
        meter.charge(Counter::NodeVisits, visits as u64).ok()?;
        for _ in 0..ROUNDS {
            let limits = prove::Limits {
                conflicts: caps.conflicts.saturating_sub(solver.conflicts()),
                propagations: caps.propagations.saturating_sub(solver.propagations()),
            };
            if limits.conflicts == 0 || limits.propagations == 0 {
                return None;
            }
            meter.deadline_now().ok()?;
            let prove::IncrementalAnswer::Sat(candidate) = solver
                .solve_until(tmp, &self.active, limits, deadline)
                .ok()?
            else {
                return None;
            };
            meter.deadline_now().ok()?;
            meter.charge(Counter::NodeVisits, visits as u64).ok()?;
            let map: HashMap<_, _> = candidate.into_iter().collect();
            let env = FnEnv(|key: &SymbolKey, width: Width| {
                Some(map.get(key).copied().unwrap_or_else(|| BitVec::zero(width)))
            });
            let values = tmp.eval_ids(&self.readouts, &env).ok()?;
            let (truths, words) = values.split_at(self.omitted.len());
            let before = self.active.len();
            for (i, value) in truths.iter().enumerate() {
                meter.charge(Counter::PassWork, 1).ok()?;
                if value.is_zero() {
                    if !self.omitted[i] {
                        return None;
                    }
                    self.omitted[i] = false;
                    self.active.push(tmp.handle(self.readouts[i]));
                }
            }
            self.refine(tmp, &values, meter)?;
            if self.active.len() == before {
                return Some((
                    self.names.into_iter().zip(words.iter().copied()).collect(),
                    self.tables,
                ));
            }
        }
        None
    }
}

pub(super) fn trial(
    src: &Context,
    es: &[Expr],
    order: &[u32],
    cfg: &mut prove::Config,
    meter: &mut Meter<'_>,
    deadline: Option<Deadline<'_>>,
) -> Option<Decision> {
    if !(128..=1 << 17).contains(&es.len()) || src.any_declared() {
        return None;
    }
    let caps = prove::Limits {
        conflicts: (cfg.max_conflicts / 8).min(1024),
        propagations: (cfg.max_propagations / 8).min(if deadline.is_some() {
            1 << 17
        } else {
            1 << 23
        }),
    };
    let max_nodes = cfg
        .max_nodes
        .min(MAX_NODES)
        .min(usize::try_from(caps.propagations).unwrap_or(usize::MAX));
    if caps.conflicts == 0 || order.len() > max_nodes {
        return None;
    }
    let room = meter.left_in(|b| b.new_nodes).min(MAX_NODES as u64);
    let mut tmp = Context::new();
    let mut solver = prove::Incremental::new(max_nodes);
    let (answer, _) = tmp.as_engine_limited(room, |tmp| {
        Trial::new(src, tmp, es, order, meter)?.search(tmp, &mut solver, caps, meter, deadline)
    });
    meter.spent.new_nodes += tmp.counters().engine_nodes;
    cfg.max_conflicts = cfg.max_conflicts.saturating_sub(solver.conflicts());
    cfg.max_propagations = cfg.max_propagations.saturating_sub(solver.propagations());
    let (model, tables) = answer?;
    Some((
        prove::IncrementalAnswer::Sat(model),
        (!tables.is_empty()).then_some(tables),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        BinOp, Error, UnOp,
        engine::{Budget, Clock},
        solve::{Config, Solver, Status},
    };

    struct Example {
        cx: Context,
        es: Vec<Expr>,
        keys: Vec<Expr>,
        outputs: Vec<Expr>,
        complements: Vec<Expr>,
        base: Expr,
    }

    fn example() -> Result<Example, Error> {
        let mut cx = Context::new();
        let width = Width::new(8)?;
        let base = cx.symbol("base", width)?;
        let mut es = Vec::new();
        let mut keys = Vec::new();
        let mut outputs = Vec::new();
        let mut complements = Vec::new();
        for i in 0..32 {
            let key = cx.symbol(format!("key{i}"), width)?;
            let output = cx.symbol(format!("output{i}"), width)?;
            let delta = cx.constant(&BitVec::wrapping_from_u64(width, i % 4))?;
            let arg = cx.bin(BinOp::Xor, base, delta)?;
            es.push(cx.eq(key, arg)?);
            let mut word = output;
            for k in 0..4 {
                let wire = cx.symbol(format!("wire{i}_{k}"), width)?;
                let rhs = if k == 0 {
                    cx.un(UnOp::Not, word)?
                } else {
                    cx.bin(BinOp::Add, key, word)?
                };
                es.push(cx.eq(wire, rhs)?);
                if k == 0 {
                    complements.push(wire);
                }
                word = wire;
            }
            keys.push(key);
            outputs.push(output);
        }
        for i in 0..keys.len() {
            for j in 0..i {
                let different = cx.ne(keys[i], keys[j])?;
                let same = cx.eq(outputs[i], outputs[j])?;
                es.push(cx.bin(BinOp::Or, different, same)?);
            }
        }
        let seven = cx.constant(&BitVec::wrapping_from_u64(width, 7))?;
        es.push(cx.eq(outputs[0], seven)?);
        Ok(Example {
            cx,
            es,
            keys,
            outputs,
            complements,
            base,
        })
    }

    impl Example {
        fn candidate(
            &mut self,
            cfg: &mut prove::Config,
            meter: &mut Meter<'_>,
            deadline: Option<Deadline<'_>>,
        ) -> Option<Model> {
            let order = self
                .cx
                .post_order_ids(&self.es.iter().map(|e| e.index()).collect::<Vec<_>>());
            let (prove::IncrementalAnswer::Sat(model), _) =
                trial(&self.cx, &self.es, &order, cfg, meter, deadline)?
            else {
                return None;
            };
            Some(model)
        }
    }

    #[test]
    fn refines_equal_keys_and_restores_full_width_definitions() -> Result<(), Error> {
        let mut g = example()?;
        let mut cfg = prove::Config::default();
        let mut meter = Meter::new(cfg.simplify_budget, None);
        let model = g
            .candidate(&mut cfg, &mut meter, None)
            .expect("refined model");
        assert!(
            g.cx.eval(&g.es, model.as_slice())?
                .iter()
                .all(|v| !v.is_zero())
        );
        let reads = g.cx.eval(
            &[g.keys[0], g.keys[4], g.outputs[4], g.complements[4]],
            model.as_slice(),
        )?;
        assert_eq!(reads[0], reads[1]);
        assert_eq!(reads[2].to_u64(), Some(7));
        assert_eq!(reads[3].to_u64(), Some(248));
        assert!(cfg.max_propagations < prove::Config::default().max_propagations);
        let clash = g.cx.ne(g.outputs[0], g.outputs[4])?;
        g.es.push(clash);
        assert!(g.candidate(&mut cfg, &mut meter, None).is_none());
        Ok(())
    }

    #[test]
    fn read_results_share_only_the_same_table_and_address() -> Result<(), Error> {
        let mut g = example()?;
        // Replace the explicit implications by genuine read-only tables.
        let first = g.es.pop().expect("forced value");
        g.es.truncate(5 * g.keys.len());
        g.es.push(first);
        let width = Width::new(8)?;
        let a = g.cx.array_symbol("a", width, width)?;
        let b = g.cx.array_symbol("b", width, width)?;
        for (&key, &word) in g.keys.iter().zip(&g.outputs) {
            let at = g.cx.array_select(a, key)?;
            g.es.push(g.cx.eq(at, word)?);
        }
        let other = g.cx.array_select(b, g.keys[4])?;
        let eleven = g.cx.constant(&BitVec::wrapping_from_u64(width, 11))?;
        g.es.push(g.cx.eq(other, eleven)?);
        let before = g.cx.len();
        let order =
            g.cx.post_order_ids(&g.es.iter().map(|e| e.index()).collect::<Vec<_>>());
        let mut cfg = prove::Config::default();
        let mut meter = Meter::new(cfg.simplify_budget, None);
        let (prove::IncrementalAnswer::Sat(model), Some(tables)) =
            trial(&g.cx, &g.es, &order, &mut cfg, &mut meter, None).expect("candidate")
        else {
            panic!("missing array candidate")
        };
        assert_eq!(tables.len(), 2);
        assert!(
            g.cx.eval_with_arrays(&g.es, model.as_slice(), &tables)?
                .iter()
                .all(|v| !v.is_zero())
        );
        let reads = g.cx.eval_with_arrays(
            &[g.outputs[4], other, g.complements[4]],
            model.as_slice(),
            &tables,
        )?;
        assert_eq!(reads[0].to_u64(), Some(7));
        assert_eq!(reads[1].to_u64(), Some(11));
        assert_eq!(reads[2].to_u64(), Some(248));
        assert_eq!(g.cx.len(), before);
        Ok(())
    }

    #[test]
    fn restricted_failure_is_not_a_refutation() -> Result<(), Error> {
        let mut g = example()?;
        let high =
            g.cx.constant(&BitVec::wrapping_from_u64(Width::new(8)?, 64))?;
        let low = g.cx.cmp(CmpOp::Ult, g.base, high)?;
        g.es.push(g.cx.not(low)?);
        let mut cfg = prove::Config::default();
        let mut meter = Meter::new(cfg.simplify_budget, None);
        assert!(g.candidate(&mut cfg, &mut meter, None).is_none());
        let mut solver = Solver::new(Config::default());
        for p in &g.es {
            solver.assert(&g.cx, *p)?;
        }
        assert_eq!(solver.check(&mut g.cx)?, Status::Sat);
        assert!(
            solver
                .value(&mut g.cx, g.base)?
                .and_then(|v| v.to_u64())
                .is_some_and(|v| v >= 64)
        );
        Ok(())
    }

    #[test]
    fn cycles_and_exhausted_trials_fall_through() -> Result<(), Error> {
        struct Stop;
        impl Clock for Stop {
            fn now_ticks(&self) -> u64 {
                1
            }
        }
        let mut g = example()?;
        let mut cfg = prove::Config::default();
        let deadline = Some(Deadline::new(&Stop, 1).with_check_every(1));
        let mut meter = Meter::new(cfg.simplify_budget, deadline);
        assert!(g.candidate(&mut cfg, &mut meter, deadline).is_none());
        assert!(meter.deadline_passed());
        for budget in [
            Budget::ZERO,
            Budget::default().with_new_nodes(0),
            Budget::default().with_node_visits(64),
        ] {
            let mut meter = Meter::new(budget, None);
            let before = g.cx.len();
            assert!(g.candidate(&mut cfg, &mut meter, None).is_none());
            assert_eq!(g.cx.len(), before);
        }
        let mut meter = Meter::new(cfg.simplify_budget, None);
        let width = Width::new(8)?;
        let a = g.cx.symbol("a", width)?;
        let b = g.cx.symbol("b", width)?;
        let na = g.cx.un(UnOp::Not, a)?;
        let nb = g.cx.un(UnOp::Not, b)?;
        g.es.extend([g.cx.eq(a, nb)?, g.cx.eq(b, na)?]);
        assert!(g.candidate(&mut cfg, &mut meter, None).is_none());
        Ok(())
    }
}
