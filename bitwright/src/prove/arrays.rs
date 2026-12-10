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
    ) -> Result<RefineResult, Unknown> {
        if self.is_empty() {
            return Ok(RefineResult::Consistent(Vec::new()));
        }

        // Gather active indices into self.arr_nodes / self.reads / self.eqs, grouped by sort.
        #[derive(Default)]
        struct SortGroup {
            arrs: Vec<usize>,
            reads: Vec<usize>,
            eqs: Vec<usize>,
        }
        let mut groups: BTreeMap<(Width, Width), SortGroup> = BTreeMap::new();
        for (i, a) in self.arr_nodes.iter().enumerate() {
            if active_nodes.is_none_or(|act| act.contains_key(&a.node)) {
                groups.entry((a.idx_w, a.elem_w)).or_default().arrs.push(i);
            }
        }
        for (i, r) in self.reads.iter().enumerate() {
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

        // Evaluate all referenced index bit-vectors once.
        let idx_vals: Vec<BitVec> = self
            .idx_bits
            .iter()
            .map(|(_, bits)| {
                let w = Width::new(bits.len() as u16).unwrap_or(Width::W1);
                eval_bits(cnf, model, bits, w)
            })
            .collect();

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
                node_to_local.insert(self.arr_nodes[ai].node, loc);
            }

            // Collect semantic graph edges and value sources.
            #[derive(Clone)]
            enum EdgeKind {
                Eq(L),
                Ite(L, bool),
                Store(IdxId, BitVec),
            }
            let mut full_adj: Vec<Vec<(usize, EdgeKind)>> = vec![Vec::new(); n];
            let mut consts: Vec<(usize, BitVec, Bits)> = Vec::new();

            #[derive(Clone)]
            struct ValSrc {
                loc: usize,
                idx: Option<IdxId>,
                val: BitVec,
                val_bits: Bits,
            }
            let mut sources_by_k: BTreeMap<BitVec, Vec<ValSrc>> = BTreeMap::new();

            for (loc, &ai) in group.arrs.iter().enumerate() {
                match &self.arr_nodes[ai].kind {
                    ArrKind::Sym { .. } => {}
                    ArrKind::Const { val_bits } => {
                        let v = eval_bits(cnf, model, val_bits, elem_w);
                        consts.push((loc, v, val_bits.clone()));
                    }
                    ArrKind::Store {
                        base,
                        idx,
                        val_bits,
                    } => {
                        let k = idx_vals[idx.0 as usize];
                        let v = eval_bits(cnf, model, val_bits, elem_w);
                        sources_by_k.entry(k).or_default().push(ValSrc {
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
                let r = &self.reads[ri];
                let Some(&loc) = node_to_local.get(&r.arr) else {
                    continue;
                };
                let k = idx_vals[r.idx.0 as usize];
                let v = eval_bits(cnf, model, &r.out_bits, elem_w);
                sources_by_k.entry(k).or_default().push(ValSrc {
                    loc,
                    idx: Some(r.idx),
                    val: v,
                    val_bits: r.out_bits.clone(),
                });
            }

            for &ei in &group.eqs {
                let e = &self.eqs[ei];
                let Some(&lloc) = node_to_local.get(&e.lhs) else {
                    continue;
                };
                let Some(&rloc) = node_to_local.get(&e.rhs) else {
                    continue;
                };
                if cnf.value(e.eq_bit, model) {
                    let ek = EdgeKind::Eq(e.eq_bit);
                    full_adj[lloc].push((rloc, ek.clone()));
                    full_adj[rloc].push((lloc, ek));
                }
            }

            // Pass A: Per-index weak-equivalence checks (`ROW1`, `ROW2`, read congruence, const).
            // Also record resolved values at each index `k` for model reconstruction when clean.
            let mut sort_emitted = false;
            let mut per_k_vals: Vec<(BitVec, Vec<Option<BitVec>>)> = Vec::new();
            let mut parent: Vec<usize> = vec![usize::MAX; n];
            let mut parent_edge: Vec<Option<EdgeKind>> = vec![None; n];
            let mut comp_id: Vec<u32> = vec![u32::MAX; n];
            let mut queue: VecDeque<usize> = VecDeque::new();

            for (k, k_sources) in &sources_by_k {
                let rep_idx = k_sources.iter().find_map(|s| s.idx);
                // Map each node to all value sources anchored directly on it at index `k`.
                let mut srcs_at: Vec<Vec<ValSrc>> = vec![Vec::new(); n];
                for s in k_sources {
                    srcs_at[s.loc].push(s.clone());
                }
                for (cloc, cval, cbits) in &consts {
                    srcs_at[*cloc].push(ValSrc {
                        loc: *cloc,
                        idx: None,
                        val: *cval,
                        val_bits: cbits.clone(),
                    });
                }

                // First check same-node source conflicts (e.g., two reads on the same array at
                // equal index `k` with different values, or a read on a store/const at `k`).
                let mut k_conflict = false;
                for loc_srcs in &srcs_at {
                    if loc_srcs.len() < 2 {
                        continue;
                    }
                    let first = &loc_srcs[0];
                    for other in &loc_srcs[1..] {
                        if other.val == first.val {
                            continue;
                        }
                        let mut guards: Vec<(L, bool)> = Vec::new();
                        if let (Some(i1), Some(i2)) = (first.idx, other.idx)
                            && i1 != i2
                        {
                            let eq_l = self.eq_idx_lit(i1, i2, g, cnf, solver, max_nodes)?;
                            guards.push((eq_l, true));
                        }
                        if emit_eq_implication(
                            cnf,
                            solver,
                            &guards,
                            &first.val_bits,
                            &other.val_bits,
                        ) {
                            sort_emitted = true;
                            k_conflict = true;
                            break;
                        }
                    }
                    if k_conflict {
                        break;
                    }
                }
                if k_conflict {
                    continue;
                }

                // BFS connected components in `G_k` (excluding store edges whose index == k).
                comp_id.fill(u32::MAX);
                let mut comp_val: Vec<Option<BitVec>> = Vec::new();
                let mut cur_comp = 0u32;
                for start in 0..n {
                    if comp_id[start] != u32::MAX || srcs_at[start].is_empty() {
                        continue;
                    }
                    let seed_src = &srcs_at[start][0];
                    let seed_val = seed_src.val;
                    comp_id[start] = cur_comp;
                    parent[start] = start;
                    parent_edge[start] = None;
                    queue.clear();
                    queue.push_back(start);

                    let mut conflict_target: Option<(usize, ValSrc)> = None;
                    while let Some(u) = queue.pop_front() {
                        if u != start
                            && let Some(bad) = srcs_at[u].iter().find(|s| s.val != seed_val)
                        {
                            conflict_target = Some((u, bad.clone()));
                            break;
                        }
                        for (v, ek) in &full_adj[u] {
                            if let EdgeKind::Store(_, sk) = ek
                                && sk == k
                            {
                                continue;
                            }
                            if comp_id[*v] == u32::MAX {
                                comp_id[*v] = cur_comp;
                                parent[*v] = u;
                                parent_edge[*v] = Some(ek.clone());
                                queue.push_back(*v);
                            }
                        }
                    }

                    if let Some((target_loc, target_src)) = conflict_target {
                        // Pick a concrete symbolic anchor index evaluating to `k`.
                        let (src_a, src_b) = if seed_src.idx.is_some() {
                            (seed_src.clone(), target_src)
                        } else {
                            (target_src, seed_src.clone())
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
                    } else {
                        comp_val.push(Some(seed_val));
                    }
                    cur_comp += 1;
                }

                if !sort_emitted {
                    let mut vals = vec![None; n];
                    for loc in 0..n {
                        let cid = comp_id[loc];
                        if cid != u32::MAX {
                            vals[loc] = comp_val[cid as usize];
                        }
                    }
                    per_k_vals.push((*k, vals));
                }
            }

            // Pass B: Full weak-equivalence graph `G` for `ArrConst` default consistency.
            comp_id.fill(u32::MAX);
            let mut g_default: Vec<Option<BitVec>> = Vec::new();
            let mut cur_comp = 0u32;
            let mut const_at: Vec<Option<(BitVec, Bits)>> = vec![None; n];
            for (cloc, cval, cbits) in &consts {
                const_at[*cloc] = Some((*cval, cbits.clone()));
            }
            for start in 0..n {
                if comp_id[start] != u32::MAX {
                    continue;
                }
                comp_id[start] = cur_comp;
                queue.clear();
                queue.push_back(start);
                let mut comp_nodes = vec![start];
                while let Some(u) = queue.pop_front() {
                    for (v, _) in &full_adj[u] {
                        if comp_id[*v] == u32::MAX {
                            comp_id[*v] = cur_comp;
                            queue.push_back(*v);
                            comp_nodes.push(*v);
                        }
                    }
                }
                let comp_consts: Vec<usize> = comp_nodes
                    .iter()
                    .copied()
                    .filter(|&u| const_at[u].is_some())
                    .collect();
                let mut chosen_default = None;
                if let Some(&c0) = comp_consts.first() {
                    let (v0, bits0) = const_at[c0].as_ref().unwrap();
                    chosen_default = Some(*v0);
                    for &c1 in &comp_consts[1..] {
                        let (v1, bits1) = const_at[c1].as_ref().unwrap();
                        if v1 == v0 {
                            continue;
                        }
                        // Shortest path in `G` from `c0` to `c1`.
                        parent.fill(usize::MAX);
                        parent_edge.fill(None);
                        parent[c0] = c0;
                        queue.clear();
                        queue.push_back(c0);
                        while let Some(u) = queue.pop_front() {
                            if u == c1 {
                                break;
                            }
                            for (v, ek) in &full_adj[u] {
                                if parent[*v] == usize::MAX {
                                    parent[*v] = u;
                                    parent_edge[*v] = Some(ek.clone());
                                    queue.push_back(*v);
                                }
                            }
                        }
                        let mut guards: Vec<(L, bool)> = Vec::new();
                        let mut store_edges: Vec<(IdxId, BitVec)> = Vec::new();
                        let mut cur = c1;
                        while cur != c0 {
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
                            if emit_eq_implication(cnf, solver, &guards, bits0, bits1) {
                                sort_emitted = true;
                            }
                        } else {
                            // Tiny index domain: check whether some concrete index `w` is not hit
                            // by any store on this path.
                            let total = 1u64 << iw_bits;
                            if let Some(w_val) = (0..total).find(|&cand| {
                                let cbv = BitVec::wrapping_from_u64(idx_w, cand);
                                !store_edges.iter().any(|(_, sk)| *sk == cbv)
                            }) {
                                let w_bits = blast::konst(&BitVec::wrapping_from_u64(idx_w, w_val));
                                let w_idx = self.add_fresh_idx(w_bits);
                                for (s_idx, _) in &store_edges {
                                    let eq_l =
                                        self.eq_idx_lit(*s_idx, w_idx, g, cnf, solver, max_nodes)?;
                                    guards.push((eq_l, false));
                                }
                                if emit_eq_implication(cnf, solver, &guards, bits0, bits1) {
                                    sort_emitted = true;
                                }
                            }
                        }
                    }
                }
                g_default.push(chosen_default);
                cur_comp += 1;
            }

            if sort_emitted {
                emitted = true;
                continue;
            }

            // Pass C: Reconstruct concrete array values and verify all `ArrEq == false`.
            let mut local_concrete: Vec<Option<ConcreteArray>> = vec![None; n];
            let mut sym_models: Vec<(SymbolKey, ConcreteArray)> = Vec::new();
            for (loc, &ai) in group.arrs.iter().enumerate() {
                if let ArrKind::Sym { key } = &self.arr_nodes[ai].kind {
                    let def =
                        g_default[comp_id[loc] as usize].unwrap_or_else(|| BitVec::zero(elem_w));
                    let mut entries = BTreeMap::new();
                    for (k, vals) in &per_k_vals {
                        if let Some(v) = vals[loc]
                            && v != def
                        {
                            entries.insert(*k, v);
                        }
                    }
                    let ca = ConcreteArray {
                        index_width: idx_w,
                        elem_width: elem_w,
                        default: def,
                        entries,
                    };
                    sym_models.push((key.clone(), ca.clone()));
                    local_concrete[loc] = Some(ca);
                }
            }

            // Evaluate all active array nodes of this sort in topological arena order.
            let mut order_locs: Vec<usize> = (0..n).collect();
            order_locs.sort_unstable_by_key(|&loc| self.arr_nodes[group.arrs[loc]].node);
            for loc in order_locs {
                if local_concrete[loc].is_some() {
                    continue;
                }
                let ai = group.arrs[loc];
                let ca = match &self.arr_nodes[ai].kind {
                    ArrKind::Sym { .. } => unreachable!("already filled"),
                    ArrKind::Const { val_bits } => {
                        let v = eval_bits(cnf, model, val_bits, elem_w);
                        ConcreteArray::constant(idx_w, v)
                    }
                    ArrKind::Store {
                        base,
                        idx,
                        val_bits,
                    } => {
                        let bloc = node_to_local[base];
                        let base_ca = local_concrete[bloc].as_ref().expect("topological");
                        let k = idx_vals[idx.0 as usize];
                        let v = eval_bits(cnf, model, val_bits, elem_w);
                        base_ca.store(k, v)
                    }
                    ArrKind::Ite {
                        cond_bit,
                        then_arr,
                        else_arr,
                    } => {
                        let c = cnf.value(*cond_bit, model);
                        let chosen = if c { *then_arr } else { *else_arr };
                        let cloc = node_to_local[&chosen];
                        local_concrete[cloc].as_ref().expect("topological").clone()
                    }
                };
                local_concrete[loc] = Some(ca);
            }

            // Check every `ArrEq` that evaluated to `false` under `model`.
            let mut need_skolem = false;
            for &ei in &group.eqs {
                let e = &self.eqs[ei];
                if cnf.value(e.eq_bit, model) {
                    continue;
                }
                let lloc = node_to_local[&e.lhs];
                let rloc = node_to_local[&e.rhs];
                let lca = local_concrete[lloc].as_ref().expect("evaluated");
                let rca = local_concrete[rloc].as_ref().expect("evaluated");
                if lca.extensional_eq(rca) {
                    skolem_requests.push(ei);
                    need_skolem = true;
                }
            }
            if !need_skolem {
                array_model.extend(sym_models);
            }
        }

        // Materialize lazy Skolem extensionality witnesses for spurious disequalities.
        for ei in skolem_requests {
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
        if let Some(act) = active_nodes {
            for e in &cx.arr_symbols.entries {
                if act.contains_key(&e.node) && !array_model.iter().any(|(k, _)| k == &e.key) {
                    array_model.push((
                        e.key.clone(),
                        ConcreteArray::constant(e.index_width, BitVec::zero(e.elem_width)),
                    ));
                }
            }
        }
        array_model.sort_unstable_by(|(a, _), (b, _)| a.cmp(b));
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
        if neg_guards.contains(&!neg) {
            return false;
        }
        if !neg_guards.contains(&neg) {
            neg_guards.push(neg);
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
