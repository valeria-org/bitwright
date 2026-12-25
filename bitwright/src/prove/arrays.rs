//! Lazy `QF_ABV` array theory lemmas (Christ–Hoenicke / Brummayer–Biere weak-equivalence CEGAR).
//!
//! Array reads (`ArrSelect`) and array equalities (`ArrEq`) are abstracted as fresh AIG inputs
//! during bit-blasting. On each SAT assignment, this engine builds the per-index weak-equivalence
//! graphs $G_k$ and full weak-equivalence graph $G$, emitting universally valid `ROW1`, `ROW2`,
//! read-congruence, `ArrConst` default-consistency, and lazy Skolem extensionality clauses until
//! all array axioms hold, and reconstructs a concrete [`ArrayModel`] for independent evaluation.

use std::collections::{BTreeMap, VecDeque};

use super::Unknown;
use super::aig::{self, Aig, Cnf, L};
use super::blast::{self, Bits};
use super::sat::{Backend, Lit};
use crate::expr::{ArrayModel, ConcreteArray, Context};
use crate::hash::IdMap;
use crate::{BitVec, SymbolKey, Width};

/// Maximum lazy array CEGAR refinement rounds per solve call.
pub(crate) const MAX_ARRAY_REFINEMENTS: u32 = 4096;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
struct IdxId(u32);

#[derive(Clone, Debug)]
enum ArrKind {
    Sym {
        key: SymbolKey,
    },
    Const {
        val_bits: Bits,
    },
    Store {
        base: u32,
        idx: IdxId,
        val_bits: Bits,
    },
    Ite {
        cond_bit: L,
        then_arr: u32,
        else_arr: u32,
    },
}

#[derive(Clone, Debug)]
struct ArrNode {
    node: u32,
    idx_w: Width,
    elem_w: Width,
    kind: ArrKind,
}

#[derive(Clone, Debug)]
struct ReadTerm {
    /// Arena node id for user `ArrSelect`, or `u32::MAX` for lazy Skolem extensionality reads.
    node: u32,
    /// Owning `ArrEq` node id for Skolem reads, else `u32::MAX`.
    owner_eq: u32,
    arr: u32,
    idx_w: Width,
    elem_w: Width,
    idx: IdxId,
    out_bits: Bits,
}

#[derive(Clone, Debug)]
struct EqTerm {
    node: u32,
    idx_w: Width,
    elem_w: Width,
    lhs: u32,
    rhs: u32,
    eq_bit: L,
    has_skolem: bool,
}

/// Persistent array theory state shared across `Blaster`, `Question`, and `Incremental`.
#[derive(Clone, Debug, Default)]
pub(crate) struct ArrayState {
    arr_nodes: Vec<ArrNode>,
    node_to_arr: IdMap<u32, u32>,
    idx_bits: Vec<(Option<u32>, Bits)>,
    node_to_idx: IdMap<u32, IdxId>,
    reads: Vec<ReadTerm>,
    eqs: Vec<EqTerm>,
    /// Cached AIG literal for `idx_bits[a] == idx_bits[b]` (`a < b`).
    idx_eq_cache: IdMap<(u32, u32), L>,
}

/// Result of checking a SAT model against the theory of arrays.
pub(crate) enum RefineResult {
    /// All array axioms are satisfied; contains the reconstructed concrete array model.
    Consistent(ArrayModel),
    /// Added one or more universally valid array lemmas / Skolem witnesses blocking the model.
    Refined,
}

/// Cursor recording how many array items had already had their literals encoded into CNF.
#[derive(Copy, Clone, Debug, Default)]
pub(crate) struct ArrayMark {
    arr_nodes: usize,
    idx_bits: usize,
    reads: usize,
    eqs: usize,
}

impl ArrayState {
    pub(crate) fn is_empty(&self) -> bool {
        self.arr_nodes.is_empty() && self.reads.is_empty() && self.eqs.is_empty()
    }

    pub(crate) fn mark(&self) -> ArrayMark {
        ArrayMark {
            arr_nodes: self.arr_nodes.len(),
            idx_bits: self.idx_bits.len(),
            reads: self.reads.len(),
            eqs: self.eqs.len(),
        }
    }

    /// Collects all non-constant AIG literals introduced since `since` so CNF assigns SAT
    /// variables to every bit referenced by array lemmas.
    pub(crate) fn encode_roots_since(&self, since: ArrayMark, out: &mut Vec<L>) {
        let mut push_bits = |bits: &[L]| {
            for &l in bits {
                if l > aig::TRUE {
                    out.push(l);
                }
            }
        };
        for a in &self.arr_nodes[since.arr_nodes..] {
            match &a.kind {
                ArrKind::Sym { .. } => {}
                ArrKind::Const { val_bits } | ArrKind::Store { val_bits, .. } => {
                    push_bits(val_bits);
                }
                ArrKind::Ite { cond_bit, .. } => {
                    push_bits(&[*cond_bit]);
                }
            }
        }
        for (_, bits) in &self.idx_bits[since.idx_bits..] {
            push_bits(bits);
        }
        for r in &self.reads[since.reads..] {
            push_bits(&r.out_bits);
        }
        for e in &self.eqs[since.eqs..] {
            push_bits(&[e.eq_bit]);
        }
    }

    /// The bits the array terms of `active` nodes are made of: indices, stored values and
    /// conditions. No predicate over those terms reads them through the graph.
    pub(crate) fn operands_of(&self, active: &IdMap<u32, ()>, out: &mut Vec<L>) {
        for a in &self.arr_nodes {
            if !active.contains_key(&a.node) {
                continue;
            }
            match &a.kind {
                ArrKind::Sym { .. } => {}
                ArrKind::Const { val_bits } => out.extend_from_slice(val_bits),
                ArrKind::Store { idx, val_bits, .. } => {
                    out.extend_from_slice(&self.idx_bits[idx.0 as usize].1);
                    out.extend_from_slice(val_bits);
                }
                ArrKind::Ite { cond_bit, .. } => out.push(*cond_bit),
            }
        }
        for r in &self.reads {
            if active.contains_key(&r.node) || active.contains_key(&r.owner_eq) {
                out.extend_from_slice(&self.idx_bits[r.idx.0 as usize].1);
            }
        }
    }

    /// Drops array items referencing context nodes `>= cutoff` (for `Incremental::forget_since`).
    pub(crate) fn forget_since(&mut self, cutoff: u32) {
        self.arr_nodes.retain(|a| a.node < cutoff);
        self.node_to_arr.clear();
        for (pos, a) in self.arr_nodes.iter().enumerate() {
            self.node_to_arr.insert(a.node, pos as u32);
        }
        self.node_to_idx.retain(|&n, _| n < cutoff);
        self.reads.retain(|r| {
            let own_ok = r.node == u32::MAX || r.node < cutoff;
            let eq_ok = r.owner_eq == u32::MAX || r.owner_eq < cutoff;
            let arr_ok = self.node_to_arr.contains_key(&r.arr);
            let idx_ok = self.idx_bits[r.idx.0 as usize].0.is_none_or(|n| n < cutoff);
            own_ok && eq_ok && arr_ok && idx_ok
        });
        self.eqs.retain(|e| {
            e.node < cutoff
                && self.node_to_arr.contains_key(&e.lhs)
                && self.node_to_arr.contains_key(&e.rhs)
        });
    }

    fn intern_idx_node(&mut self, idx_node: u32, bits: Bits) -> IdxId {
        if let Some(&id) = self.node_to_idx.get(&idx_node) {
            return id;
        }
        let id = IdxId(self.idx_bits.len() as u32);
        self.idx_bits.push((Some(idx_node), bits));
        self.node_to_idx.insert(idx_node, id);
        id
    }

    fn add_fresh_idx(&mut self, bits: Bits) -> IdxId {
        let id = IdxId(self.idx_bits.len() as u32);
        self.idx_bits.push((None, bits));
        id
    }

    pub(crate) fn record_sym(&mut self, node: u32, key: SymbolKey, idx_w: Width, elem_w: Width) {
        if self.node_to_arr.contains_key(&node) {
            return;
        }
        let slot = self.arr_nodes.len() as u32;
        self.arr_nodes.push(ArrNode {
            node,
            idx_w,
            elem_w,
            kind: ArrKind::Sym { key },
        });
        self.node_to_arr.insert(node, slot);
    }

    pub(crate) fn record_const(&mut self, node: u32, idx_w: Width, elem_w: Width, val_bits: Bits) {
        if self.node_to_arr.contains_key(&node) {
            return;
        }
        let slot = self.arr_nodes.len() as u32;
        self.arr_nodes.push(ArrNode {
            node,
            idx_w,
            elem_w,
            kind: ArrKind::Const { val_bits },
        });
        self.node_to_arr.insert(node, slot);
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn record_store(
        &mut self,
        node: u32,
        base: u32,
        idx_node: u32,
        idx_w: Width,
        elem_w: Width,
        idx_bits: Bits,
        val_bits: Bits,
    ) {
        if self.node_to_arr.contains_key(&node) {
            return;
        }
        let idx = self.intern_idx_node(idx_node, idx_bits);
        let slot = self.arr_nodes.len() as u32;
        self.arr_nodes.push(ArrNode {
            node,
            idx_w,
            elem_w,
            kind: ArrKind::Store {
                base,
                idx,
                val_bits,
            },
        });
        self.node_to_arr.insert(node, slot);
    }

    pub(crate) fn record_ite(
        &mut self,
        node: u32,
        idx_w: Width,
        elem_w: Width,
        cond_bit: L,
        then_arr: u32,
        else_arr: u32,
    ) {
        if self.node_to_arr.contains_key(&node) {
            return;
        }
        let slot = self.arr_nodes.len() as u32;
        self.arr_nodes.push(ArrNode {
            node,
            idx_w,
            elem_w,
            kind: ArrKind::Ite {
                cond_bit,
                then_arr,
                else_arr,
            },
        });
        self.node_to_arr.insert(node, slot);
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn record_select(
        &mut self,
        node: u32,
        arr: u32,
        idx_node: u32,
        idx_w: Width,
        elem_w: Width,
        idx_bits: Bits,
        out_bits: Bits,
    ) {
        let idx = self.intern_idx_node(idx_node, idx_bits);
        self.reads.push(ReadTerm {
            node,
            owner_eq: u32::MAX,
            arr,
            idx_w,
            elem_w,
            idx,
            out_bits,
        });
    }

    pub(crate) fn record_eq(
        &mut self,
        node: u32,
        lhs: u32,
        rhs: u32,
        idx_w: Width,
        elem_w: Width,
        eq_bit: L,
    ) {
        self.eqs.push(EqTerm {
            node,
            idx_w,
            elem_w,
            lhs,
            rhs,
            eq_bit,
            has_skolem: false,
        });
    }

    /// Returns the AIG literal for `idx_bits[a] == idx_bits[b]`, building and caching it lazily.
    fn eq_idx_lit<S: Backend + ?Sized>(
        &mut self,
        a: IdxId,
        b: IdxId,
        g: &mut Aig,
        cnf: &mut Cnf,
        solver: &mut S,
        max_nodes: usize,
    ) -> Result<L, Unknown> {
        if a == b {
            return Ok(aig::TRUE);
        }
        let key = (a.0.min(b.0), a.0.max(b.0));
        if let Some(&l) = self.idx_eq_cache.get(&key) {
            if l > aig::TRUE && cnf.mapped_lit(l).is_none() {
                cnf.extend(g, &[l], solver, false);
            }
            return Ok(l);
        }
        let l = g
            .bounded_gates(max_nodes, |g| {
                blast::eq(
                    g,
                    &self.idx_bits[key.0 as usize].1,
                    &self.idx_bits[key.1 as usize].1,
                )
            })
            .ok_or_else(|| Unknown::TooLarge { nodes: g.len() })?;
        if l > aig::TRUE {
            cnf.extend(g, &[l], solver, false);
        }
        self.idx_eq_cache.insert(key, l);
        Ok(l)
    }

    /// Checks a SAT assignment `model` against all array axioms over `active_nodes` (or all
    /// tracked array terms when `active_nodes` is `None`). Either emits universally valid
    /// blocking lemmas (`RefineResult::Refined`) or reconstructs a consistent [`ArrayModel`].
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn check_and_refine<S: Backend + ?Sized>(
        &mut self,
        cx: &Context,
        g: &mut Aig,
        cnf: &mut Cnf,
        solver: &mut S,
        model: &[bool],
        active_nodes: Option<&IdMap<u32, ()>>,
        max_nodes: usize,
        deadline: Option<crate::engine::Deadline<'_>>,
    ) -> Result<RefineResult, Unknown> {
        if self.is_empty() {
            return Ok(RefineResult::Consistent(Vec::new()));
        }

        // A single SAT assignment may require many separate graph walks.
        // Interrupt only between complete theory updates, so the circuit
        // (including any lemmas already added) remains reusable.
        let mut meter = deadline
            .map(|d| crate::engine::budget::Meter::new(crate::engine::Budget::UNLIMITED, Some(d)));
        let mut check = || -> Result<(), Unknown> {
            if let Some(m) = &mut meter {
                m.visit().map_err(|_| Unknown::Deadline)?;
            }
            Ok(())
        };
        check()?;

        // Gather active indices into self.arr_nodes / self.reads / self.eqs, grouped by sort.
        #[derive(Default)]
        struct SortGroup {
            arrs: Vec<usize>,
            reads: Vec<usize>,
            eqs: Vec<usize>,
        }
        let mut groups: BTreeMap<(Width, Width), SortGroup> = BTreeMap::new();
        for (i, a) in self.arr_nodes.iter().enumerate() {
            check()?;
            if active_nodes.is_none_or(|act| act.contains_key(&a.node)) {
                groups.entry((a.idx_w, a.elem_w)).or_default().arrs.push(i);
            }
        }
        for (i, r) in self.reads.iter().enumerate() {
            check()?;
            let active = match active_nodes {
                None => true,
                Some(act) => {
                    (r.node != u32::MAX && act.contains_key(&r.node))
                        || (r.owner_eq != u32::MAX && act.contains_key(&r.owner_eq))
                }
            };
            if active && self.node_to_arr.contains_key(&r.arr) {
                groups.entry((r.idx_w, r.elem_w)).or_default().reads.push(i);
            }
        }
        for (i, e) in self.eqs.iter().enumerate() {
            check()?;
            if active_nodes.is_none_or(|act| act.contains_key(&e.node))
                && self.node_to_arr.contains_key(&e.lhs)
                && self.node_to_arr.contains_key(&e.rhs)
            {
                groups.entry((e.idx_w, e.elem_w)).or_default().eqs.push(i);
            }
        }

        if groups.is_empty() {
            return Ok(RefineResult::Consistent(Vec::new()));
        }

        // A kept circuit also holds indices from previous questions,
        // including witnesses from scopes that have since been popped.
        // Decode only active stores and reads. Cache repeated indices
        // when there are fewer indices than active references.
        let references = groups
            .values()
            .map(|group| group.arrs.len() + group.reads.len())
            .sum::<usize>();
        let mut index_cache = if self.idx_bits.len() < references {
            vec![None; self.idx_bits.len()]
        } else {
            Vec::new()
        };

        let mut emitted = false;
        let mut array_model: ArrayModel = Vec::new();
        let mut skolem_requests: Vec<usize> = Vec::new();

        for ((idx_w, elem_w), group) in groups {
            let iw_bits = idx_w.bits();
            let n = group.arrs.len();
            if n == 0 {
                continue;
            }
            // Local dense slot 0..n per active array node of this sort.
            let mut node_to_local: IdMap<u32, usize> = IdMap::default();
            node_to_local.reserve(n);
            for (loc, &ai) in group.arrs.iter().enumerate() {
                check()?;
                node_to_local.insert(self.arr_nodes[ai].node, loc);
            }

            let mut index_value = |id: IdxId| {
                let i = id.0 as usize;
                let read = || eval_bits(cnf, model, &self.idx_bits[i].1, idx_w);
                match index_cache.get_mut(i) {
                    Some(slot) => *slot.get_or_insert_with(read),
                    None => read(),
                }
            };
            // Collect semantic graph edges and value sources.
            #[derive(Clone)]
            enum EdgeKind {
                Eq(L),
                Ite(L, bool),
                Store(IdxId, BitVec),
            }
            let mut full_adj: Vec<Vec<(usize, EdgeKind)>> = vec![Vec::new(); n];
            let mut consts = Vec::new();

            struct ValSrc {
                loc: usize,
                idx: Option<IdxId>,
                val: BitVec,
                val_bits: Bits,
            }
            #[derive(Default)]
            struct Sources {
                at: Vec<ValSrc>,
                read: bool,
            }
            let mut sources_by_k: BTreeMap<BitVec, Sources> = BTreeMap::new();

            for (loc, &ai) in group.arrs.iter().enumerate() {
                check()?;
                match &self.arr_nodes[ai].kind {
                    ArrKind::Sym { .. } => {}
                    ArrKind::Const { val_bits } => {
                        let v = eval_bits(cnf, model, val_bits, elem_w);
                        consts.push(ValSrc {
                            loc,
                            idx: None,
                            val: v,
                            val_bits: val_bits.clone(),
                        });
                    }
                    ArrKind::Store {
                        base,
                        idx,
                        val_bits,
                    } => {
                        let k = index_value(*idx);
                        let v = eval_bits(cnf, model, val_bits, elem_w);
                        sources_by_k.entry(k).or_default().at.push(ValSrc {
                            loc,
                            idx: Some(*idx),
                            val: v,
                            val_bits: val_bits.clone(),
                        });
                        if let Some(&base_loc) = node_to_local.get(base) {
                            let ek = EdgeKind::Store(*idx, k);
                            full_adj[loc].push((base_loc, ek.clone()));
                            full_adj[base_loc].push((loc, ek));
                        }
                    }
                    ArrKind::Ite {
                        cond_bit,
                        then_arr,
                        else_arr,
                    } => {
                        let c = cnf.value(*cond_bit, model);
                        let target = if c { *then_arr } else { *else_arr };
                        if let Some(&tloc) = node_to_local.get(&target) {
                            let ek = EdgeKind::Ite(*cond_bit, c);
                            full_adj[loc].push((tloc, ek.clone()));
                            full_adj[tloc].push((loc, ek));
                        }
                    }
                }
            }

            for &ri in &group.reads {
                check()?;
                let r = &self.reads[ri];
                let Some(&loc) = node_to_local.get(&r.arr) else {
                    continue;
                };
                let k = index_value(r.idx);
                let v = eval_bits(cnf, model, &r.out_bits, elem_w);
                let sources = sources_by_k.entry(k).or_default();
                sources.read = true;
                sources.at.push(ValSrc {
                    loc,
                    idx: Some(r.idx),
                    val: v,
                    val_bits: r.out_bits.clone(),
                });
            }

            let mut pending = Vec::new();
            let mut joined = false;
            for &ei in &group.eqs {
                check()?;
                let e = &self.eqs[ei];
                let Some(&lloc) = node_to_local.get(&e.lhs) else {
                    continue;
                };
                let Some(&rloc) = node_to_local.get(&e.rhs) else {
                    continue;
                };
                if cnf.value(e.eq_bit, model) {
                    joined = true;
                    let ek = EdgeKind::Eq(e.eq_bit);
                    full_adj[lloc].push((rloc, ek.clone()));
                    full_adj[rloc].push((lloc, ek));
                } else {
                    pending.push((ei, lloc, rloc));
                }
            }

            let mut sort_emitted = false;
            let mut parent: Vec<usize> = vec![usize::MAX; n];
            let mut parent_edge: Vec<Option<EdgeKind>> = vec![None; n];
            let mut comp_id: Vec<u32> = vec![u32::MAX; n];
            let mut queue: VecDeque<usize> = VecDeque::new();

            // Full weak-equivalence graph `G` for `ArrConst` default consistency.
            let mut g_default = Vec::new();
            let mut sources = vec![None; n];
            for c in &consts {
                sources[c.loc] = Some(c);
            }
            let mut comp_consts = Vec::new();
            for start in 0..n {
                check()?;
                if comp_id[start] != u32::MAX {
                    continue;
                }
                let cur_comp = g_default.len() as u32;
                comp_id[start] = cur_comp;
                queue.clear();
                queue.push_back(start);
                comp_consts.clear();
                while let Some(u) = queue.pop_front() {
                    check()?;
                    if sources[u].is_some() {
                        comp_consts.push(u);
                    }
                    for (v, _) in &full_adj[u] {
                        if comp_id[*v] == u32::MAX {
                            comp_id[*v] = cur_comp;
                            queue.push_back(*v);
                        }
                    }
                }
                let Some(&c0) = comp_consts.first() else {
                    g_default.push(BitVec::zero(elem_w));
                    continue;
                };
                let seed = sources[c0].expect("constant");
                g_default.push(seed.val);
                for &c1 in &comp_consts[1..] {
                    check()?;
                    let other = sources[c1].expect("constant");
                    if other.val == seed.val {
                        continue;
                    }
                    // One shortest-path tree per component, rooted at c0.
                    // Distinct components can never share a parent slot.
                    if parent[c0] == usize::MAX {
                        parent[c0] = c0;
                        queue.push_back(c0);
                        while let Some(u) = queue.pop_front() {
                            check()?;
                            for (v, ek) in &full_adj[u] {
                                if parent[*v] == usize::MAX {
                                    parent[*v] = u;
                                    parent_edge[*v] = Some(ek.clone());
                                    queue.push_back(*v);
                                }
                            }
                        }
                    }
                    let mut guards: Vec<(L, bool)> = Vec::new();
                    let mut store_edges: Vec<(IdxId, BitVec)> = Vec::new();
                    let mut cur = c1;
                    while cur != c0 {
                        check()?;
                        if let Some(ref ek) = parent_edge[cur] {
                            match ek {
                                EdgeKind::Eq(eq_bit) => guards.push((*eq_bit, true)),
                                EdgeKind::Ite(cb, want) => guards.push((*cb, *want)),
                                EdgeKind::Store(s_idx, sk) => store_edges.push((*s_idx, *sk)),
                            }
                        }
                        cur = parent[cur];
                    }
                    let pigeonhole =
                        iw_bits >= 64 || (1u128 << iw_bits) > (store_edges.len() as u128);
                    if pigeonhole {
                        if emit_eq_implication(
                            cnf,
                            solver,
                            &guards,
                            &seed.val_bits,
                            &other.val_bits,
                        ) {
                            sort_emitted = true;
                        }
                    } else {
                        // Tiny index domain: check whether some concrete index `w` is not hit
                        // by any store on this path.
                        let total = 1u64 << iw_bits;
                        // At most one slot per path edge. Avoid rescanning
                        // the entire path for every candidate address.
                        let mut covered = vec![false; total as usize];
                        for (_, address) in &store_edges {
                            covered[address.limbs()[0] as usize] = true;
                        }
                        if let Some(w_val) = covered.iter().position(|&hit| !hit) {
                            let w_bits =
                                blast::konst(&BitVec::wrapping_from_u64(idx_w, w_val as u64));
                            let w_idx = self.add_fresh_idx(w_bits);
                            for (s_idx, _) in &store_edges {
                                check()?;
                                let eq_l =
                                    self.eq_idx_lit(*s_idx, w_idx, g, cnf, solver, max_nodes)?;
                                guards.push((eq_l, false));
                            }
                            if emit_eq_implication(
                                cnf,
                                solver,
                                &guards,
                                &seed.val_bits,
                                &other.val_bits,
                            ) {
                                sort_emitted = true;
                            }
                        }
                    }
                }
            }

            if sort_emitted {
                emitted = true;
                continue;
            }

            // The component default is the actual value at every index
            // outside the observed set. This set may cover the whole index
            // domain, in which case different defaults alone prove nothing.
            let default = |loc: usize| &g_default[comp_id[loc] as usize];
            if 1usize
                .checked_shl(u32::from(iw_bits))
                .is_none_or(|size| size > sources_by_k.len())
            {
                pending.retain(|&(_, a, b)| default(a) == default(b));
            }

            // Only symbols need concrete maps. For each observed index k,
            // propagate sources through the graph without edges writing k.
            // A component without a source keeps its full-graph default.
            // Check pending disequalities here too, before discarding k.
            // This avoids both the dense index-by-version matrix and a copy
            // of every intermediate store prefix.
            let mut symbol_slots = vec![None; n];
            for (loc, &ai) in group.arrs.iter().enumerate() {
                check()?;
                if let ArrKind::Sym { key } = &self.arr_nodes[ai].kind {
                    symbol_slots[loc] = Some(array_model.len());
                    array_model.push((key.clone(), ConcreteArray::constant(idx_w, *default(loc))));
                }
            }
            let mut assigned = vec![None; n];
            let mut touched = Vec::new();
            for (k, group_sources) in &sources_by_k {
                check()?;
                // With no asserted array equality, each node has at most
                // one parent. Cutting edges writing k leaves a forest whose
                // roots are symbols, constants, or writes at k. Without
                // reads or unwitnessed disequalities there is nothing to test.
                if !joined && !group_sources.read && (sort_emitted || pending.is_empty()) {
                    continue;
                }
                let k_sources = &group_sources.at;
                let rep_idx = k_sources[0].idx;
                let mut k_conflict = false;
                for s in k_sources {
                    check()?;
                    let Some(first) = sources[s.loc] else {
                        sources[s.loc] = Some(s);
                        continue;
                    };
                    if first.val == s.val {
                        continue;
                    }
                    let mut guards = Vec::new();
                    if let (Some(i1), Some(i2)) = (first.idx, s.idx)
                        && i1 != i2
                    {
                        guards.push((self.eq_idx_lit(i1, i2, g, cnf, solver, max_nodes)?, true));
                    }
                    if emit_eq_implication(cnf, solver, &guards, &first.val_bits, &s.val_bits) {
                        sort_emitted = true;
                        k_conflict = true;
                        break;
                    }
                }
                if !k_conflict {
                    for seed_src in k_sources.iter().chain(&consts) {
                        let start = seed_src.loc;
                        if assigned[start].is_some() {
                            continue;
                        }
                        assigned[start] = Some(&seed_src.val);
                        touched.push(start);
                        parent[start] = start;
                        queue.clear();
                        queue.push_back(start);

                        let mut conflict_target = None;
                        while let Some(u) = queue.pop_front() {
                            check()?;
                            if let Some(bad) = sources[u]
                                && bad.val != seed_src.val
                            {
                                conflict_target = Some((u, bad));
                                break;
                            }
                            for (v, ek) in &full_adj[u] {
                                if let EdgeKind::Store(_, sk) = ek
                                    && sk == k
                                {
                                    continue;
                                }
                                if assigned[*v].is_none() {
                                    assigned[*v] = Some(&seed_src.val);
                                    touched.push(*v);
                                    parent[*v] = u;
                                    parent_edge[*v] = Some(ek.clone());
                                    queue.push_back(*v);
                                }
                            }
                        }
                        if let Some((target_loc, target_src)) = conflict_target {
                            // Pick a concrete symbolic anchor index evaluating to `k`.
                            let (src_a, src_b) = if seed_src.idx.is_some() {
                                (seed_src, target_src)
                            } else {
                                (target_src, seed_src)
                            };
                            let anchor = src_a.idx.or(rep_idx);
                            let mut guards: Vec<(L, bool)> = Vec::new();
                            if let (Some(ia), Some(ib)) = (anchor, src_b.idx)
                                && ia != ib
                            {
                                let eq_l = self.eq_idx_lit(ia, ib, g, cnf, solver, max_nodes)?;
                                guards.push((eq_l, true));
                            }
                            let mut cur = target_loc;
                            while cur != start {
                                check()?;
                                if let Some(ref ek) = parent_edge[cur] {
                                    match ek {
                                        EdgeKind::Eq(eq_bit) => guards.push((*eq_bit, true)),
                                        EdgeKind::Ite(cb, want) => guards.push((*cb, *want)),
                                        EdgeKind::Store(s_idx, _) => {
                                            if let Some(ia) = anchor {
                                                let eq_l = self.eq_idx_lit(
                                                    ia, *s_idx, g, cnf, solver, max_nodes,
                                                )?;
                                                guards.push((eq_l, false));
                                            }
                                        }
                                    }
                                }
                                cur = parent[cur];
                            }
                            if emit_eq_implication(
                                cnf,
                                solver,
                                &guards,
                                &src_a.val_bits,
                                &src_b.val_bits,
                            ) {
                                sort_emitted = true;
                            }
                        }
                    }
                    if !sort_emitted {
                        let value = |loc: usize| assigned[loc].unwrap_or_else(|| default(loc));
                        pending.retain(|&(_, a, b)| value(a) == value(b));
                    }
                }
                for loc in touched.drain(..) {
                    check()?;
                    let v = assigned[loc].take().expect("reached");
                    if !sort_emitted
                        && let Some(slot) = symbol_slots[loc]
                        && v != default(loc)
                    {
                        array_model[slot].1.entries.insert(*k, *v);
                    }
                }
                for source in k_sources {
                    // Constants remain sources at every index.
                    if sources[source.loc].is_some_and(|s| s.idx.is_some()) {
                        sources[source.loc] = None;
                    }
                }
            }
            if sort_emitted {
                emitted = true;
            } else {
                skolem_requests.extend(pending.into_iter().map(|(ei, _, _)| ei));
            }
        }

        // Materialize lazy Skolem extensionality witnesses for spurious disequalities.
        for ei in skolem_requests {
            check()?;
            let e = &mut self.eqs[ei];
            if e.has_skolem {
                continue;
            }
            let (node, lhs, rhs, idx_w, elem_w, eq_bit) =
                (e.node, e.lhs, e.rhs, e.idx_w, e.elem_w, e.eq_bit);
            // The fresh index and two fresh reads cost I + 2E inputs. Their inequality
            // uses three gates per XOR and E - 1 gates to combine the bits. Check before
            // allocating inputs, which cannot be shared on a later retry.
            let elem_bits = usize::from(elem_w.bits());
            let witness_nodes = usize::from(idx_w.bits()) + 6 * elem_bits - 1;
            if max_nodes.saturating_sub(g.len()) < witness_nodes {
                return Err(Unknown::TooLarge { nodes: g.len() });
            }
            e.has_skolem = true;

            let w_bits: Bits = (0..idx_w.bits()).map(|_| g.input()).collect();
            let ra_bits: Bits = (0..elem_w.bits()).map(|_| g.input()).collect();
            let rb_bits: Bits = (0..elem_w.bits()).map(|_| g.input()).collect();
            let diff = blast::eq(g, &ra_bits, &rb_bits) ^ 1;

            let mut to_encode =
                Vec::with_capacity(w_bits.len() + ra_bits.len() + rb_bits.len() + 2);
            to_encode.extend(w_bits.iter().copied().filter(|&l| l > aig::TRUE));
            to_encode.extend(ra_bits.iter().copied().filter(|&l| l > aig::TRUE));
            to_encode.extend(rb_bits.iter().copied().filter(|&l| l > aig::TRUE));
            if diff > aig::TRUE {
                to_encode.push(diff);
            }
            if eq_bit > aig::TRUE {
                to_encode.push(eq_bit);
            }
            cnf.extend(g, &to_encode, solver, false);

            // Universally valid extensionality: `(!eq) => (lhs[w] != rhs[w])`, i.e., `eq ∨ diff`.
            if eq_bit == aig::TRUE || diff == aig::TRUE {
                // Tautology (cannot occur when `M(eq) == false` and `lhs == rhs`).
            } else if eq_bit == aig::FALSE && diff == aig::FALSE {
                solver.add_clause(&[]);
            } else if eq_bit == aig::FALSE {
                solver.add_clause(&[cnf.lit(diff)]);
            } else if diff == aig::FALSE {
                solver.add_clause(&[cnf.lit(eq_bit)]);
            } else {
                solver.add_clause(&[cnf.lit(eq_bit), cnf.lit(diff)]);
            }

            let w_idx = self.add_fresh_idx(w_bits);
            self.reads.push(ReadTerm {
                node: u32::MAX,
                owner_eq: node,
                arr: lhs,
                idx_w,
                elem_w,
                idx: w_idx,
                out_bits: ra_bits,
            });
            self.reads.push(ReadTerm {
                node: u32::MAX,
                owner_eq: node,
                arr: rhs,
                idx_w,
                elem_w,
                idx: w_idx,
                out_bits: rb_bits,
            });
            emitted = true;
        }

        if emitted {
            return Ok(RefineResult::Refined);
        }

        // Fill any remaining array symbols in `cx` referenced by `active_nodes` if somehow
        // omitted (e.g., an unconstrained `ArrSym`), and sort deterministically by `SymbolKey`.
        array_model.sort_unstable_by(|(a, _), (b, _)| a.cmp(b));
        if let Some(act) = active_nodes {
            let provided = array_model.len();
            for e in &cx.arr_symbols.entries {
                check()?;
                if act.contains_key(&e.node)
                    && array_model[..provided]
                        .binary_search_by(|(k, _)| k.cmp(&e.key))
                        .is_err()
                {
                    array_model.push((
                        e.key.clone(),
                        ConcreteArray::constant(e.index_width, BitVec::zero(e.elem_width)),
                    ));
                }
            }
            if array_model.len() != provided {
                array_model.sort_unstable_by(|(a, _), (b, _)| a.cmp(b));
            }
        }
        array_model.dedup_by(|(a, _), (b, _)| a == b);
        Ok(RefineResult::Consistent(array_model))
    }
}

fn eval_bits(cnf: &Cnf, model: &[bool], bits: &[L], w: Width) -> BitVec {
    let mut limbs = [0u64; 8];
    let nlimbs = usize::from(w.bits()).div_ceil(64);
    for (j, &b) in bits.iter().enumerate() {
        if cnf.value(b, model) {
            limbs[j / 64] |= 1 << (j % 64);
        }
    }
    BitVec::wrapping_from_limbs(w, &limbs[..nlimbs])
}

/// Emits universally valid CNF clauses for `(∧ guards) => (v1 == v2)` using at most
/// `1 + 2 * v1.len()` clauses (all ternary when `guards.len() > 2` and `v1.len() > 1`).
/// Returns `true` if at least one clause was added.
fn emit_eq_implication<S: Backend + ?Sized>(
    cnf: &Cnf,
    solver: &mut S,
    guards: &[(L, bool)],
    v1: &[L],
    v2: &[L],
) -> bool {
    debug_assert_eq!(v1.len(), v2.len());
    let mut neg_guards: Vec<Lit> = Vec::with_capacity(guards.len());
    // Short paths need no auxiliary table. A long symbolic store chain
    // can otherwise spend quadratic time deduplicating guard literals.
    let mut seen = (guards.len() > 32).then(crate::hash::IdSet::<u32>::default);
    for &(l, want) in guards {
        if l <= aig::TRUE {
            let is_true = l == aig::TRUE;
            if is_true != want {
                // Antecedent is identically false; implication is vacuous.
                return false;
            }
            continue;
        }
        let Some(lit) = cnf.mapped_lit(l) else {
            return false;
        };
        let neg = if want { !lit } else { lit };
        if let Some(ids) = &mut seen {
            if ids.contains(&(!neg).0) {
                return false;
            }
            if ids.insert(neg.0) {
                neg_guards.push(neg);
            }
        } else {
            if neg_guards.contains(&!neg) {
                return false;
            }
            if !neg_guards.contains(&neg) {
                neg_guards.push(neg);
            }
        }
    }

    // Fast path: if any bit pair is statically complementary (`0` vs `1` or `l` vs `!l`),
    // `(∧ guards)` itself is unsatisfiable -> single clause `neg_guards`.
    for (&l1, &l2) in v1.iter().zip(v2.iter()) {
        if l1 == (l2 ^ 1) {
            solver.add_clause(&neg_guards);
            return true;
        }
    }

    let mut differing_bits = 0usize;
    for (&l1, &l2) in v1.iter().zip(v2.iter()) {
        if l1 != l2 {
            differing_bits += 1;
        }
    }
    if differing_bits == 0 {
        return false;
    }

    let prefix: Vec<Lit> = if neg_guards.len() > 2 && differing_bits > 1 {
        let g_all = Lit::pos(solver.new_var());
        let mut def_clause = neg_guards;
        def_clause.push(g_all);
        solver.add_clause(&def_clause);
        vec![!g_all]
    } else {
        neg_guards
    };

    let mut added = false;
    let mut clause: Vec<Lit> = Vec::with_capacity(prefix.len() + 2);
    for (&l1, &l2) in v1.iter().zip(v2.iter()) {
        if l1 == l2 {
            continue;
        }
        if l1 <= aig::TRUE {
            let Some(lit2) = cnf.mapped_lit(l2) else {
                continue;
            };
            clause.clear();
            clause.extend_from_slice(&prefix);
            clause.push(if l1 == aig::TRUE { lit2 } else { !lit2 });
            solver.add_clause(&clause);
            added = true;
        } else if l2 <= aig::TRUE {
            let Some(lit1) = cnf.mapped_lit(l1) else {
                continue;
            };
            clause.clear();
            clause.extend_from_slice(&prefix);
            clause.push(if l2 == aig::TRUE { lit1 } else { !lit1 });
            solver.add_clause(&clause);
            added = true;
        } else {
            let (Some(lit1), Some(lit2)) = (cnf.mapped_lit(l1), cnf.mapped_lit(l2)) else {
                continue;
            };
            clause.clear();
            clause.extend_from_slice(&prefix);
            clause.push(!lit1);
            clause.push(lit2);
            solver.add_clause(&clause);
            clause.clear();
            clause.extend_from_slice(&prefix);
            clause.push(lit1);
            clause.push(!lit2);
            solver.add_clause(&clause);
            added = true;
        }
    }
    added
}

#[cfg(test)]
mod tests {
    use crate::engine::{Clock, Deadline};
    use crate::prove::{
        Config, Incremental, IncrementalAnswer, Limits, Outcome, Question, Unknown,
    };
    use crate::{Context, Error, Width};
    use core::cell::Cell;

    struct Ticks(Cell<u64>);
    impl Clock for Ticks {
        fn now_ticks(&self) -> u64 {
            self.0.set(self.0.get() + 1);
            self.0.get()
        }
    }

    #[test]
    fn rollback_leaves_only_live_indices_to_decode() -> Result<(), Error> {
        let mut cx = Context::new();
        let a = cx.array_symbol("a", Width::W16, Width::W1)?;
        let key = cx.constant_u64(Width::W16, 0)?;
        let live = cx.array_select(a, key)?;
        let at = cx.checkpoint();
        let mut reads = Vec::new();
        for i in 1..=512 {
            let k = cx.constant_u64(Width::W16, i)?;
            reads.push(cx.array_select(a, k)?);
        }
        let limits = Limits::conflicts(10000);
        let mut inc = Incremental::new(1 << 14);
        assert!(matches!(
            inc.solve(&mut cx, &reads, limits)?,
            IncrementalAnswer::Sat(_)
        ));
        inc.forget_since(at);
        cx.rollback(at)?;
        let clock = Ticks(Cell::new(0));
        let deadline = Deadline::new(&clock, 64).with_check_every(1);
        assert!(matches!(
            inc.solve_until(&mut cx, &[live], limits, Some(deadline))?,
            IncrementalAnswer::Sat(_)
        ));
        assert_eq!(inc.array_model().unwrap()[0].1.entries.len(), 1);
        Ok(())
    }

    #[test]
    fn interrupted_array_refinement_can_resume() -> Result<(), Error> {
        let mut cx = Context::new();
        let a = cx.array_symbol("a", Width::W8, Width::W8)?;
        let b = cx.array_symbol("b", Width::W8, Width::W8)?;
        let mut chain = a;
        let v = cx.constant_u64(Width::W8, 77)?;
        for i in 0..128 {
            let k = cx.constant_u64(Width::W8, i)?;
            chain = cx.array_store(chain, k, v)?;
        }
        let eq = cx.array_eq(chain, b)?;
        let limits = Limits::conflicts(10000);
        let mut inc = Incremental::new(1 << 14);
        let clock = Ticks(Cell::new(0));
        let deadline = Deadline::new(&clock, 2000).with_check_every(1);
        assert!(matches!(
            inc.solve_until(&mut cx, &[eq], limits, Some(deadline))?,
            IncrementalAnswer::Unknown(Unknown::Deadline)
        ));
        assert!(inc.array_model().is_none());
        assert!(matches!(
            inc.solve(&mut cx, &[eq], limits)?,
            IncrementalAnswer::Sat(_)
        ));
        assert_eq!(inc.array_model().unwrap()[1].1.entries.len(), 128);

        let cfg = Config::default().with_simplify(false).with_samples(0);
        let mut q = Question::valid(&mut cx, eq, &cfg)?;
        clock.0.set(0);
        let deadline = Deadline::new(&clock, 64).with_check_every(1);
        assert!(matches!(
            q.solve_until(&mut cx, limits, Some(deadline))?,
            Outcome::Unknown(Unknown::Deadline)
        ));
        assert!(q.outcome().is_none());
        assert!(matches!(q.solve(&mut cx, limits)?, Outcome::Refuted(_)));
        Ok(())
    }
}
