//! Use counts contributed by the roots other than the one being simplified.
//!
//! Each reachable node contributes its outgoing edges once, even when two
//! siblings reach it. Between roots we can update just the entering and
//! departing subgraphs. Never reuse this state across batches, or a decision
//! about the profitability of a rewrite across different sets of siblings.

use super::{Counts, Marks, PassKind, Runner, compares};
use crate::engine::budget::{Counter, Meter};
use crate::engine::dispatch::bit;
use crate::engine::{Exhausted, NodeTable, PhaseImpl};
use crate::expr::{Context, OpCode};

/// Below this many distinct roots there is little overlap between walks.
const INDEX_AT: usize = 4;

#[derive(Default)]
pub(super) struct Others {
    /// The omitted slot of `live_roots`. None until the count is complete.
    active: Option<usize>,
    /// An output is still needed even if it has no incoming edges.
    pub(super) roots: Marks,
    /// The nodes reachable from the siblings, and the uses from those nodes.
    pub(super) reach: Marks,
    pub(super) nodes: u32,
    pub(super) uses: Counts,
    /// The root IDs at the last count. Empty if it cannot be updated.
    previous: Vec<u32>,
    /// How many sibling nodes have each cached equivalent. Only word
    /// predicates take these aliases into account.
    aliases: Counts,
    alias_enabled: bool,
    /// Additional equivalents learned during the active root only.
    extra: Marks,
}

impl Counts {
    /// Remove one contribution. A missing entry and an explicit zero have
    /// different meanings to the commit rule, so erase the last one.
    #[inline]
    fn drop_edge(&mut self, i: u32) -> bool {
        let n = self.get(i).expect("a retained edge");
        if n == 1 {
            self.0.remove(i);
            true
        } else {
            self.set(i, n - 1);
            false
        }
    }
}

/// A sibling may still spell a shared operand as it appeared before Local,
/// Linear or a cast. Follow the same prefix as the comparison will see.
#[derive(Default)]
struct Aliases<'a> {
    local: Option<&'a NodeTable>,
    linear: Option<&'a NodeTable>,
    casts: Option<&'a NodeTable>,
}

impl<'a> Aliases<'a> {
    fn new(cx: &'a Context, phases: &[PhaseImpl]) -> Self {
        let mut a = Self::default();
        for (phase, memo) in phases.iter().zip(&cx.memo.phases) {
            match phase {
                PhaseImpl::Local(..) if a.local.is_none() && a.linear.is_none() => {
                    a.local = Some(&memo.result);
                }
                PhaseImpl::Pass(PassKind::Linear) if a.linear.is_none() => {
                    a.linear = Some(&memo.result);
                }
                PhaseImpl::Pass(PassKind::Casts) if a.linear.is_some() => {
                    a.casts = Some(&memo.result);
                    break;
                }
                PhaseImpl::Pass(PassKind::Compares) if a.linear.is_some() => break,
                _ => {}
            }
        }
        a
    }

    fn each(&self, cx: &Context, mut at: u32, mut visit: impl FnMut(u32)) {
        let Some(linear) = self.linear else { return };
        if let Some(v) = self.local.and_then(|table| table.get(at))
            && v != at
        {
            visit(v);
            at = v;
        }
        if let Some(v) = linear.get(at)
            && v != at
        {
            visit(v);
            at = v;
        }
        if let Some(casts) = self.casts
            && matches!(
                cx.node(at).op,
                OpCode::Extract | OpCode::Zext | OpCode::Sext | OpCode::Concat
            )
            && let Some(v) = casts.get(at)
            && v != at
        {
            visit(v);
        }
    }
}

fn compares_words(cx: &Context, root: u32) -> bool {
    // Opposite bounds can turn into an equality later in the round.
    const WORDS: u128 = bit(OpCode::Mul)
        | bit(OpCode::Popcnt)
        | bit(OpCode::RotL)
        | bit(OpCode::RotR)
        | bit(OpCode::UDiv)
        | bit(OpCode::SDiv);
    let ops = cx.meta[root as usize].ops;
    ops & bit(OpCode::Ctz) != 0 || (ops & WORDS != 0 && ops & compares::PREDICATES != 0)
}

impl Others {
    /// The unaliased sibling reachability for the active root, only when
    /// the entire set fits the caller's own traversal limit.
    #[cfg(any(feature = "prove", test))]
    pub(super) fn exact_reach(&self, active: usize, limit: u32) -> Option<&Marks> {
        (self.active == Some(active) && self.nodes <= limit).then_some(&self.reach)
    }

    pub(super) fn forget(&mut self) {
        self.active = None;
        self.previous.clear();
    }

    pub(super) fn has_alias(&self, i: u32) -> bool {
        self.alias_enabled && (self.aliases.get(i).is_some() || self.extra.contains(i))
    }

    /// Every table lookup starts at a reachable node or at a previously
    /// counted alias. If a replacement changes one of these, rebuild on
    /// the next root. The current root keeps its original snapshot.
    pub(super) fn memo_changed(&mut self, i: u32) {
        if !self.previous.is_empty() && (self.reach.contains(i) || self.aliases.get(i).is_some()) {
            self.previous.clear();
        }
    }

    pub(super) fn replace(&mut self, old: u32, new: u32) {
        if self.active.is_some() && self.nodes != 0 {
            if self.reach.contains(old) || self.roots.contains(old) {
                self.roots.insert(new);
            } else if self.has_alias(old) {
                self.extra.insert(new);
            }
        }
    }

    fn update(
        &mut self,
        cx: &Context,
        meter: &mut Meter<'_>,
        phases: &[PhaseImpl],
        roots: &[u32],
        active: usize,
    ) -> Result<(), Exhausted> {
        let omitted = self.active.take();
        // The entire arena bounds the number of reachable nodes. Use the
        // original walk whenever the exact sequence of charges could matter.
        let indexed = roots.len() >= INDEX_AT && meter.bulk_pass_work(cx.len() as u64);
        let reuse = indexed && omitted.is_some() && self.previous.len() == roots.len();
        self.roots.clear();
        self.extra.clear();
        self.alias_enabled =
            roots.len() > 1 && roots.get(active).is_some_and(|&i| compares_words(cx, i));
        let aliases = if indexed || self.alias_enabled {
            Aliases::new(cx, phases)
        } else {
            Aliases::default()
        };
        let mut added = Vec::new();
        let mut removed = Vec::new();
        if !reuse {
            self.aliases.begin(0);
            self.reach.clear();
            self.uses.begin(0);
            self.nodes = 0;
            self.previous.clear();
            if indexed {
                self.previous.extend_from_slice(roots);
            }
        }
        // Several roots may have changed without asking for use counts.
        // Mark every current output before removing any old one. Duplicated
        // roots require a single mark, since a root contributes no edge.
        for (k, &i) in roots.iter().enumerate() {
            if k != active {
                self.roots.insert(i);
            }
            if reuse {
                let old = std::mem::replace(&mut self.previous[k], i);
                if omitted != Some(k) {
                    if k != active && old == i {
                        continue;
                    }
                    removed.push(old);
                }
            }
            if k != active {
                added.push(i);
            }
        }
        // A node stays reachable while it is a root or a reachable parent
        // still needs it. On losing the last use, remove its edges once.
        while let Some(i) = removed.pop() {
            if self.roots.contains(i) || self.uses.get(i).is_some() || !self.reach.remove(i) {
                continue;
            }
            self.nodes -= 1;
            aliases.each(cx, i, |v| {
                self.aliases.drop_edge(v);
            });
            for c in cx.node(i).children() {
                if self.uses.drop_edge(c) {
                    removed.push(c);
                }
            }
        }
        if reuse {
            // The accounting remains one unit per distinct sibling node.
            meter.charge(Counter::PassWork, u64::from(self.nodes))?;
        }
        while let Some(i) = added.pop() {
            if !self.reach.insert(i) {
                continue;
            }
            meter.charge(Counter::PassWork, 1)?;
            self.nodes += 1;
            aliases.each(cx, i, |v| self.aliases.add(v));
            for c in cx.node(i).children() {
                self.uses.add(c);
                added.push(c);
            }
        }
        self.active = Some(active);
        Ok(())
    }
}

/// The cached counts apply only when no reachable sibling node was
/// retired in this phase run. Otherwise count all live roots together.
pub(super) fn others_hold(r: &mut Runner<'_, '_>, cx: &Context) -> Result<bool, Exhausted> {
    let o = &mut r.life.live.others;
    if o.active != Some(r.active) {
        o.update(
            cx,
            &mut r.meter,
            &r.inner.phases,
            &r.life.live_roots,
            r.active,
        )?;
    }
    Ok(!r.life.dead_log.iter().any(|&d| o.reach.contains(d)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::{Budget, Clock, Deadline};
    use crate::{BinOp, CmpOpExt, Width};

    #[test]
    fn view_reach_is_capped_and_ignores_temporary_aliases() {
        let mut cx = Context::new();
        let x = cx.symbol("x", Width::W8).unwrap();
        let y = cx.symbol("y", Width::W8).unwrap();
        let root = cx.bin(BinOp::Add, x, y).unwrap();
        let alias = cx.bin(BinOp::Sub, x, y).unwrap();
        let mut meter = Meter::new(Budget::UNLIMITED, None);
        let mut o = Others::default();
        let roots = [x.index(), root.index()];
        o.update(&cx, &mut meter, &[], &roots, 0).unwrap();
        assert_eq!(o.nodes, 3);
        assert!(o.exact_reach(0, 2).is_none());
        assert!(o.exact_reach(1, 3).is_none());
        o.replace(root.index(), alias.index());
        assert!(o.roots.contains(alias.index()));
        let held = o.exact_reach(0, 3).unwrap();
        assert!(held.contains(root.index()));
        assert!(held.contains(x.index()));
        assert!(!held.contains(alias.index()));
        o.update(&cx, &mut meter, &[], &roots, 1).unwrap();
        let held = o.exact_reach(1, 1).unwrap();
        assert!(held.contains(x.index()));
        assert!(!held.contains(y.index()));
        o.forget();
        assert!(o.exact_reach(1, 3).is_none());
    }

    #[test]
    fn updating_outputs_matches_a_fresh_reverse_edge_count() {
        let mut cx = Context::new();
        let x = cx.symbol("x", Width::W8).unwrap();
        let y = cx.symbol("y", Width::W8).unwrap();
        let square = cx.bin(BinOp::Mul, x, x).unwrap();
        let product = cx.bin(BinOp::Mul, x, y).unwrap();
        let sum = cx.bin(BinOp::Add, product, square).unwrap();
        let choices = [x.index(), square.index(), product.index(), sum.index()];
        let mut meter = Meter::new(Budget::UNLIMITED, None);
        let mut o = Others::default();
        for code in 0usize..256 {
            let roots = std::array::from_fn::<_, 4, _>(|k| choices[(code >> (2 * k)) & 3]);
            for active in [0, 3, 1, 2] {
                let spent = meter.spent.pass_work;
                o.update(&cx, &mut meter, &[], &roots, active).unwrap();
                // Arena children precede parents. Count from scratch in
                // reverse order, separate from the worklist under test.
                let mut explicit = vec![false; cx.len()];
                let mut uses = vec![0; cx.len()];
                for (k, &i) in roots.iter().enumerate() {
                    if k != active {
                        explicit[i as usize] = true;
                    }
                }
                let mut nodes = 0;
                for i in (0..cx.len()).rev() {
                    let live = explicit[i] || uses[i] != 0;
                    let id = i as u32;
                    assert_eq!(o.roots.contains(id), explicit[i]);
                    assert_eq!(o.reach.contains(id), live);
                    assert_eq!(o.uses.get(id), (uses[i] != 0).then_some(uses[i]));
                    if live {
                        nodes += 1;
                        for c in cx.node(id).children() {
                            uses[c as usize] += 1;
                        }
                    }
                }
                assert_eq!(o.nodes, nodes);
                assert_eq!(meter.spent.pass_work - spent, u64::from(nodes));
            }
        }
    }

    #[test]
    fn shared_alias_survives_one_removal_and_new_entries_invalidate_the_next_root() {
        let mut cx = Context::new();
        let x = cx.symbol("x", Width::W8).unwrap();
        let y = cx.symbol("y", Width::W8).unwrap();
        let a = cx.bin(BinOp::Add, x, x).unwrap();
        let b = cx.bin(BinOp::Add, y, y).unwrap();
        let p = cx.bin(BinOp::Mul, x, y).unwrap();
        let test = cx.cmp(CmpOpExt::Eq, p, x).unwrap().index();
        let view = cx.zext(x, Width::W16).unwrap().index();
        let cast = cx.zext(y, Width::W16).unwrap().index();
        // Artificial memo values exercise multiplicity independently of
        // which arithmetic rewrites the current rules can discover.
        let phases = [
            PhaseImpl::Pass(PassKind::Linear),
            PhaseImpl::Pass(PassKind::Casts),
        ];
        cx.memo.prepare(1, None, phases.len());
        cx.memo.phases[0].result.insert(a.index(), view);
        cx.memo.phases[0].result.insert(b.index(), view);
        let mut meter = Meter::new(Budget::UNLIMITED, None);
        let mut o = Others::default();
        let mut roots = [test, a.index(), b.index(), test];
        o.update(&cx, &mut meter, &phases, &roots, 0).unwrap();
        assert_eq!(o.aliases.get(view), Some(2));
        o.replace(view, cast);
        assert!(o.has_alias(cast));
        roots[1] = x.index();
        o.update(&cx, &mut meter, &phases, &roots, 3).unwrap();
        assert_eq!(o.aliases.get(view), Some(1));
        assert!(o.has_alias(view));
        assert!(!o.has_alias(cast));
        o.memo_changed(view);
        cx.memo.phases[1].result.insert(view, cast);
        assert!(!o.has_alias(cast));
        o.update(&cx, &mut meter, &phases, &roots, 0).unwrap();
        assert!(o.has_alias(cast));
        roots[2] = y.index();
        o.update(&cx, &mut meter, &phases, &roots, 3).unwrap();
        assert!(!o.has_alias(view));
        assert!(!o.has_alias(cast));
    }

    #[test]
    fn tight_budget_and_clock_keep_per_node_charges() {
        let mut cx = Context::new();
        let roots = ["a", "b", "c", "d"].map(|s| cx.symbol(s, Width::W8).unwrap().index());
        let mut o = Others::default();
        let mut meter = Meter::new(Budget::UNLIMITED.with_pass_work(5), None);
        o.update(&cx, &mut meter, &[], &roots, 0).unwrap();
        assert_eq!(
            o.update(&cx, &mut meter, &[], &roots, 1),
            Err(Exhausted::PassWork)
        );
        assert_eq!(meter.spent.pass_work, 5);
        assert_eq!(o.active, None);
        struct Tick(core::cell::Cell<u64>);
        impl Clock for Tick {
            fn now_ticks(&self) -> u64 {
                self.0.set(self.0.get() + 1);
                self.0.get()
            }
        }
        let clock = Tick(core::cell::Cell::new(0));
        let deadline = Deadline::new(&clock, 6).with_check_every(1);
        let mut meter = Meter::new(Budget::UNLIMITED, Some(deadline));
        o.update(&cx, &mut meter, &[], &roots, 0).unwrap();
        assert_eq!(
            o.update(&cx, &mut meter, &[], &roots, 1),
            Err(Exhausted::Deadline)
        );
        assert_eq!(meter.spent.pass_work, 5);
        assert_eq!(o.active, None);
    }
}
