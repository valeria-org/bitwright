//! An and-inverter graph: every gate a conjunction of two literals, negation free on the
//! edges, with constant folding, trivial simplifications (`a ∧ a`, `a ∧ ¬a`) and structural
//! hashing, so equal subcircuits are one gate. Clauses are generated (Tseitin) only for the
//! gates a goal reaches.

use crate::hash::IdMap;

use super::Alarm;
use super::sat::{Backend, Lit, Solver};

/// An AIG literal: `2·node` (the node's value) or `2·node + 1` (its negation). Node 0 is the
/// constant false.
pub type L = u32;

/// Constant false.
pub const FALSE: L = 0;
/// Constant true.
pub const TRUE: L = 1;

#[derive(Copy, Clone, Debug)]
enum Node {
    Const,
    Input,
    And(L, L),
}

/// The graph.
#[derive(Debug)]
pub struct Aig {
    nodes: Vec<Node>,
    gates: Gates,
    gate_limit: usize,
    refused_gate: bool,
}

/// The structural hash of the gates: an open-addressed table of `(hash, node)` slots (node 0,
/// the constant, marks an empty slot). A gate's operands are read from the graph's nodes, so a
/// slot is two words. A prover question builds one graph and drops it: a general hash map,
/// grown from empty and hashing each pair three times over, was a third of what a small
/// question cost.
///
/// A gate goes in the few slots its later operand selects, where there is room, and else where
/// its hash says. A circuit is built mostly out of what was built just before, so the slots used
/// together lie together: a multiplier of a million gates looked each one up in memory far from
/// the last. An operand of very many gates fills its own slots and no more. Those slots can be a
/// packed half of the table, so the rest of the search leaves it by a step of the gate's own.
/// Slots are never emptied: a search that meets an empty one has seen where its gate would be.
#[derive(Debug)]
struct Gates {
    slots: Vec<(u32, u32)>,
    len: usize,
}

impl Gates {
    /// The slots of an empty table (a power of two).
    const INITIAL: usize = 1 << 10;

    /// The slots an operand selects (a power of two): two nodes to every four slots, as the
    /// table is at most half full.
    const NEAR: usize = 4;

    fn new() -> Gates {
        Gates {
            slots: vec![(0, 0); Self::INITIAL],
            len: 0,
        }
    }

    #[inline]
    fn hash(a: L, b: L) -> u32 {
        let x = (u64::from(a) << 32 | u64::from(b)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        ((x ^ x >> 32).wrapping_mul(0xbf58_476d_1ce4_e5b9) >> 32) as u32
    }

    /// The gate `a ∧ b` of `nodes` (`a` not after `b`), or the slot it goes in and its hash.
    #[inline]
    fn find(&self, nodes: &[Node], a: L, b: L) -> Result<L, (usize, u32)> {
        let h = Self::hash(a, b);
        let mask = self.slots.len() - 1;
        let near = b as usize & mask & !(Self::NEAR - 1);
        for (k, &(sh, n)) in self.slots[near..near + Self::NEAR].iter().enumerate() {
            if n == 0 {
                return Err((near + k, h));
            }
            if sh == h && Self::is(nodes, n, a, b) {
                return Ok(n << 1);
            }
        }
        // (An odd step visits every slot of a table of a power of two.)
        let (mut at, step) = (h as usize & mask, (h >> 16 | 1) as usize);
        loop {
            let (sh, n) = self.slots[at];
            if n == 0 {
                return Err((at, h));
            }
            if sh == h && Self::is(nodes, n, a, b) {
                return Ok(n << 1);
            }
            at = (at + step) & mask;
        }
    }

    /// Whether node `n` is the gate `a ∧ b`.
    #[inline]
    fn is(nodes: &[Node], n: u32, a: L, b: L) -> bool {
        matches!(nodes[n as usize], Node::And(x, y) if x == a && y == b)
    }

    /// Puts node `n` (hash `h`), the last of `nodes`, in the empty slot `at`, as
    /// [`find`](Self::find) gave them.
    #[inline]
    fn insert(&mut self, nodes: &[Node], at: usize, h: u32, n: u32) {
        self.slots[at] = (h, n);
        self.len += 1;
        // At most half full.
        if self.len * 2 > self.slots.len() {
            self.grow(nodes);
        }
    }

    /// Moves the gates, in the order they were built, to a larger table.
    fn grow(&mut self, nodes: &[Node]) {
        // (Four times while it is small: most graphs are of some ten thousand gates, and are
        // then moved three times, not seven.)
        let times = if self.slots.len() < 1 << 18 { 4 } else { 2 };
        let slots = self.slots.len() * times;
        // (Dropped first: the two are never held together.)
        self.slots = Vec::new();
        self.slots = vec![(0, 0); slots];
        for (n, node) in nodes.iter().enumerate() {
            if let Node::And(a, b) = *node
                && let Err((at, h)) = self.find(nodes, a, b)
            {
                self.slots[at] = (h, n as u32);
            }
        }
    }
}

impl Default for Aig {
    fn default() -> Self {
        Aig::new()
    }
}

impl Aig {
    /// An empty graph (the constant only).
    pub fn new() -> Aig {
        Aig {
            nodes: vec![Node::Const],
            gates: Gates::new(),
            gate_limit: usize::MAX,
            refused_gate: false,
        }
    }

    /// The number of nodes (gates, inputs and the constant).
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Bounds a pure gate construction. Existing gates remain available at the limit.
    /// After a refused insertion its temporary literals are unusable: discard the entire
    /// result. Only the valid gates actually inserted survive, for reuse on a later attempt.
    pub(super) fn bounded_gates<T>(
        &mut self,
        limit: usize,
        build: impl FnOnce(&mut Aig) -> T,
    ) -> Option<T> {
        let previous = self.gate_limit;
        self.gate_limit = previous.min(limit);
        let value = build(self);
        self.gate_limit = previous;
        let refused = self.refused_gate;
        if previous == usize::MAX {
            self.refused_gate = false;
        }
        (!refused).then_some(value)
    }

    /// Bounds construction until the circuit is dropped or the limit released.
    /// Never publish a result (including side effects) from a refused construction.
    pub(super) fn limit_nodes(&mut self, limit: usize) {
        self.gate_limit = limit;
    }

    /// End a bounded build after the caller has discarded any refused result.
    pub(super) fn release_limit(&mut self) {
        self.gate_limit = usize::MAX;
        self.refused_gate = false;
    }

    pub(super) fn refused_gate(&self) -> bool {
        self.refused_gate
    }

    /// Whether the graph has only its constant.
    pub fn is_empty(&self) -> bool {
        self.nodes.len() == 1
    }

    /// Node `n`'s operands, when it is a gate.
    pub(crate) fn gate(&self, n: usize) -> Option<(L, L)> {
        match self.nodes[n] {
            Node::And(a, b) => Some((a, b)),
            _ => None,
        }
    }

    /// Whether node `n` is an input.
    pub(crate) fn is_input(&self, n: usize) -> bool {
        matches!(self.nodes[n], Node::Input)
    }

    /// A new input.
    pub fn input(&mut self) -> L {
        if self.len() >= self.gate_limit {
            self.refused_gate = true;
            return FALSE;
        }
        self.nodes.push(Node::Input);
        ((self.nodes.len() - 1) as u32) << 1
    }

    /// `a ∧ b`.
    pub fn and(&mut self, a: L, b: L) -> L {
        let (a, b) = if a <= b { (a, b) } else { (b, a) };
        if a == FALSE || a == b ^ 1 {
            return FALSE;
        }
        if a == TRUE || a == b {
            return b;
        }
        match self.gates.find(&self.nodes, a, b) {
            Ok(g) => g,
            Err((at, h)) => {
                if self.nodes.len() >= self.gate_limit {
                    self.refused_gate = true;
                    return FALSE;
                }
                self.nodes.push(Node::And(a, b));
                let n = (self.nodes.len() - 1) as u32;
                self.gates.insert(&self.nodes, at, h, n);
                n << 1
            }
        }
    }

    /// `a ∨ b`.
    pub fn or(&mut self, a: L, b: L) -> L {
        self.and(a ^ 1, b ^ 1) ^ 1
    }

    /// `a ⊕ b`.
    pub fn xor(&mut self, a: L, b: L) -> L {
        self.xor_raw(a, b)
    }

    /// Share complemented parity at a modular boundary.
    pub(super) fn xor_phase(&mut self, a: L, b: L) -> L {
        self.xor_raw(a & !1, b & !1) ^ ((a ^ b) & 1)
    }

    /// An exclusive or at a bitwise expression boundary, cancelling shared parity terms
    /// without changing the carry/sum structure inside arithmetic operators.
    pub(super) fn xor_simplified(&mut self, a: L, b: L) -> L {
        if a > TRUE
            && b > TRUE
            && a >> 1 != b >> 1
            && let Some(reduced) = self.cancel_xor(a, b)
        {
            return reduced;
        }
        if a <= TRUE || b <= TRUE {
            return self.xor_raw(a, b);
        }
        self.xor_raw(a & !1, b & !1) ^ ((a ^ b) & 1)
    }

    pub(super) fn xor_cancel_input(&mut self, a: L, b: L) -> L {
        // A common input can be exposed through two odd products without flattening the
        // surrounding carry networks. Inspect at most five XOR levels per operand.
        if a <= TRUE || b <= TRUE || a >> 1 == b >> 1 {
            return self.xor_raw(a, b);
        }
        let mut inputs = [[FALSE; 32]; 2];
        let mut lengths = [0; 2];
        for (side, root) in [a, b].into_iter().enumerate() {
            let mut stack = [(FALSE, 0u8); 32];
            stack[0] = (root, 0);
            let mut pending = 1;
            while pending != 0 {
                pending -= 1;
                let (l, depth) = stack[pending];
                if depth < 5
                    && let Some((x, y)) = self.xor_children(l)
                {
                    stack[pending] = (x, depth + 1);
                    stack[pending + 1] = (y, depth + 1);
                    pending += 2;
                } else if matches!(self.nodes[(l >> 1) as usize], Node::Input) {
                    inputs[side][lengths[side]] = l & !1;
                    lengths[side] += 1;
                }
            }
        }
        let target = inputs[0][..lengths[0]]
            .iter()
            .copied()
            .filter(|l| inputs[1][..lengths[1]].contains(l))
            .max();
        let Some(target) = target else {
            return self.xor_raw(a, b);
        };
        let a = self
            .xor_without_input(a, target, 0)
            .expect("bounded input occurrence");
        let b = self
            .xor_without_input(b, target, 0)
            .expect("bounded input occurrence");
        self.xor_raw(a, b)
    }

    // Remove one parity occurrence, rebuilding just its path. Other XOR branches stay
    // intact, including arithmetic sums and shared carry cones.
    fn xor_without_input(&mut self, l: L, target: L, depth: u8) -> Option<L> {
        if l & !1 == target {
            return Some(l & 1);
        }
        if depth == 5 {
            return None;
        }
        let (a, b) = self.xor_children(l)?;
        if let Some(a) = self.xor_without_input(a, target, depth + 1) {
            Some(self.xor_raw(a & !1, b & !1) ^ ((a ^ b) & 1))
        } else {
            let b = self.xor_without_input(b, target, depth + 1)?;
            Some(self.xor_raw(a & !1, b & !1) ^ ((a ^ b) & 1))
        }
    }

    /// The operands of a literal which is structurally an exclusive or. Sharing its inner
    /// gates does not change this identity; encoding still decides which gates may be hidden.
    pub(super) fn xor_children(&self, l: L) -> Option<(L, L)> {
        let Node::And(a, b) = self.nodes[(l >> 1) as usize] else {
            return None;
        };
        if a & 1 == 0 || b & 1 == 0 {
            return None;
        }
        let (Node::And(p, q), Node::And(r, s)) =
            (self.nodes[(a >> 1) as usize], self.nodes[(b >> 1) as usize])
        else {
            return None;
        };
        if (r == p ^ 1 && s == q ^ 1) || (r == q ^ 1 && s == p ^ 1) {
            Some((p, q ^ (l & 1)))
        } else {
            None
        }
    }

    pub(super) fn mux_children(&self, l: L) -> Option<(L, L, L)> {
        let Node::And(a, b) = self.nodes[(l >> 1) as usize] else {
            return None;
        };
        if a & 1 == 0 || b & 1 == 0 {
            return None;
        }
        let (Node::And(p, q), Node::And(r, s)) =
            (self.nodes[(a >> 1) as usize], self.nodes[(b >> 1) as usize])
        else {
            return None;
        };
        for (c, t) in [(p, q), (q, p)] {
            for (d, e) in [(r, s), (s, r)] {
                if c == d ^ 1 {
                    let invert = (l & 1) ^ 1;
                    let (t, e) = (t ^ invert, e ^ invert);
                    return Some(if c & 1 == 0 { (c, t, e) } else { (c ^ 1, e, t) });
                }
            }
        }
        None
    }

    // (a XOR b) OR (a XOR c) = mux(a, NOT(b AND c), b OR c). Extend a
    // previously factored mux along the same selector, without touching other gates.
    fn factor_xor_or(&mut self, a: L, b: L) -> Option<L> {
        if let (Some((x, y)), Some((u, v))) = (self.xor_children(a), self.xor_children(b)) {
            for (control, other) in [(x, y), (y, x)] {
                for (second, other2) in [(u, v), (v, u)] {
                    if control & !1 == second & !1 {
                        let (p, q) = (other ^ (control & 1), other2 ^ (second & 1));
                        let t = self.and(p, q) ^ 1;
                        let e = self.or(p, q);
                        return Some(self.mux(control & !1, t, e));
                    }
                }
            }
        }
        for (first, second) in [(a, b), (b, a)] {
            let Some((c, t, e)) = self.mux_children(first) else {
                continue;
            };
            if let Some((x, y)) = self.xor_children(second) {
                for (control, other) in [(x, y), (y, x)] {
                    if control & !1 == c {
                        let other = other ^ (control & 1);
                        let t = self.or(t, other ^ 1);
                        let e = self.or(e, other);
                        return Some(self.mux(c, t, e));
                    }
                }
            }
            if let Some((d, u, v)) = self.mux_children(second)
                && c == d
            {
                let t = self.or(t, u);
                let e = self.or(e, v);
                return Some(self.mux(c, t, e));
            }
        }
        None
    }

    /// Factor a small OR tree when its output must be true. Keep zero-target OR bits in
    /// their conjunction-of-fixed-XOR form, which exposes aliases directly during encoding.
    pub(super) fn factor_positive_or(&mut self, l: L, depth: u8) -> L {
        if depth == 0
            || l & 1 == 0
            || self.xor_children(l).is_some()
            || self.mux_children(l).is_some()
        {
            return l;
        }
        let Node::And(a, b) = self.nodes[(l >> 1) as usize] else {
            return l;
        };
        let a = self.factor_positive_or(a ^ 1, depth - 1);
        let b = self.factor_positive_or(b ^ 1, depth - 1);
        self.factor_xor_or(a, b).unwrap_or_else(|| self.or(a, b))
    }

    // Flatten only a bounded small parity cone, cancelling terms and normalizing phase. No
    // gate is deleted: previously observed literals and shared subcircuits retain their value.
    fn cancel_xor(&mut self, a: L, b: L) -> Option<L> {
        if self.xor_children(a).is_none() && self.xor_children(b).is_none() {
            return None;
        }
        let mut stack = [FALSE; 32];
        stack[0] = a;
        stack[1] = b;
        let mut pending = 2;
        let mut leaves = [FALSE; 16];
        let mut len = 0;
        let mut polarity = FALSE;
        let mut visits = 0;
        while pending != 0 {
            pending -= 1;
            let l = stack[pending];
            visits += 1;
            if visits > 64 {
                return None;
            }
            if let Some((x, y)) = self.xor_children(l) {
                if pending + 2 > stack.len() {
                    return None;
                }
                stack[pending] = x;
                stack[pending + 1] = y;
                pending += 2;
            } else {
                if len == leaves.len() {
                    return None;
                }
                polarity ^= l & 1;
                leaves[len] = l & !1;
                len += 1;
            }
        }
        leaves[..len].sort_unstable();
        let mut kept = 0;
        let mut i = 0;
        while i < len {
            let start = i;
            let l = leaves[i];
            while i < len && leaves[i] == l {
                i += 1;
            }
            if (i - start) & 1 == 1 && l != FALSE {
                leaves[kept] = l;
                kept += 1;
            }
        }
        if kept == len && polarity == FALSE {
            return None;
        }
        let mut out = FALSE;
        for &l in &leaves[..kept] {
            out = self.xor_raw(out, l);
        }
        Some(out ^ polarity)
    }

    /// `a ⊕ b` where one of them is the other changed under a selector: `(c ∧ (b ⊕ t)) ⊕ b` is
    /// `c ? t : b`. Masked merges are written so, by hand and by the simplifier, as the word
    /// form has one operation less. As a circuit it is the longer one, and it hides from the
    /// search that a bit of the result is a bit of one of the two.
    pub(super) fn xor_selected(&mut self, a: L, b: L) -> Option<L> {
        for (p, b) in [(a, b), (b, a)] {
            let Node::And(x, y) = self.nodes[(p >> 1) as usize] else {
                continue;
            };
            for (c, s) in [(x, y), (y, x)] {
                let Some((u, v)) = self.xor_children(s) else {
                    continue;
                };
                for (u, v) in [(u, v), (v, u)] {
                    if u >> 1 == b >> 1 {
                        return Some(self.mux(c, v ^ ((u ^ b) & 1), b) ^ (p & 1));
                    }
                }
            }
        }
        None
    }

    fn xor_raw(&mut self, a: L, b: L) -> L {
        // Complemented inputs use the same parity node. Shared AND internals are
        // handled independently when selecting the CNF gate representations.
        let phase = (a ^ b) & 1;
        let (a, b) = (a & !1, b & !1);
        if a == FALSE {
            return b ^ phase;
        }
        if b == FALSE {
            return a ^ phase;
        }
        if a == b {
            return phase;
        }
        let p = self.and(a, b ^ 1);
        let q = self.and(a ^ 1, b);
        self.or(p, q) ^ phase
    }

    /// `a ↔ b`.
    pub fn xnor(&mut self, a: L, b: L) -> L {
        self.xor(a, b) ^ 1
    }

    /// `c ? t : e`.
    pub fn mux(&mut self, c: L, t: L, e: L) -> L {
        if c == TRUE || t == e {
            return t;
        }
        if c == FALSE {
            return e;
        }
        if t == TRUE || t == c {
            return self.or(c, e);
        }
        if e == TRUE || e == c ^ 1 {
            return self.or(c ^ 1, t);
        }
        let p = self.and(c, t);
        let q = self.and(c ^ 1, e);
        self.or(p, q)
    }

    /// The majority of three (a full adder's carry).
    pub fn maj(&mut self, a: L, b: L, c: L) -> L {
        // A constant makes it a conjunction or a disjunction of the others, and two operands
        // equal or opposite decide it (comparisons with a constant and additions of one meet
        // these at every bit).
        for (k, x, y) in [(a, b, c), (b, a, c), (c, a, b)] {
            if k == FALSE {
                return self.and(x, y);
            }
            if k == TRUE {
                return self.or(x, y);
            }
            if x == y {
                return x;
            }
            if x == y ^ 1 {
                return k;
            }
        }
        let ab = self.and(a, b);
        let ac = self.and(a, c);
        let bc = self.and(b, c);
        let t = self.or(ab, ac);
        self.or(t, bc)
    }

    /// The cone of `roots`, renumbered: node 0 is the constant, nodes `1..=inputs` are the
    /// cone's inputs in creation order, and gate `i` is node `inputs + 1 + i`. Returns the
    /// input count, each gate's operands, and the roots, all in the new numbering.
    pub(crate) fn cone(&self, roots: &[L]) -> (u32, Vec<(L, L)>, Vec<L>) {
        let mut live = vec![false; self.nodes.len()];
        let mut stack: Vec<u32> = roots.iter().map(|&l| l >> 1).collect();
        while let Some(n) = stack.pop() {
            if core::mem::replace(&mut live[n as usize], true) {
                continue;
            }
            if let Node::And(a, b) = self.nodes[n as usize] {
                stack.push(a >> 1);
                stack.push(b >> 1);
            }
        }
        let mut id = vec![0u32; self.nodes.len()];
        let mut inputs = 0;
        for (n, node) in self.nodes.iter().enumerate() {
            if live[n] && matches!(node, Node::Input) {
                inputs += 1;
                id[n] = inputs;
            }
        }
        let renumber = |id: &[u32], l: L| (id[(l >> 1) as usize] << 1) | (l & 1);
        let mut gates = Vec::new();
        for (n, node) in self.nodes.iter().enumerate() {
            if let (true, Node::And(a, b)) = (live[n], *node) {
                // Operands precede their gate, so both are numbered already.
                gates.push((renumber(&id, a), renumber(&id, b)));
                id[n] = inputs + gates.len() as u32;
            }
        }
        let roots = roots.iter().map(|&l| renumber(&id, l)).collect();
        (inputs, gates, roots)
    }

    /// The value of every node, the `k`-th input (in creation order) taking `input(k)`: nodes
    /// are created after their operands, so one pass in order evaluates them all.
    pub fn eval_all(&self, input: impl Fn(u32) -> bool) -> Vec<bool> {
        let mut vals = Vec::with_capacity(self.nodes.len());
        let mut k = 0;
        for n in &self.nodes {
            let v = match *n {
                Node::Const => false,
                Node::Input => {
                    k += 1;
                    input(k - 1)
                }
                Node::And(a, b) => {
                    let get = |l: L| vals[(l >> 1) as usize] != (l & 1 == 1);
                    get(a) && get(b)
                }
            };
            vals.push(v);
        }
        vals
    }

    /// Maps input creation ordinals to dense ordinals in the support of `roots`.
    /// Unused inputs left by an abandoned word probe do not enlarge enumeration.
    pub(super) fn input_support(&self, roots: &[L]) -> (Vec<Option<usize>>, usize) {
        let mut live = vec![false; self.nodes.len()];
        let mut pending = roots.iter().map(|&l| (l >> 1) as usize).collect::<Vec<_>>();
        while let Some(i) = pending.pop() {
            if live[i] {
                continue;
            }
            live[i] = true;
            if let Node::And(a, b) = self.nodes[i] {
                pending.push((a >> 1) as usize);
                pending.push((b >> 1) as usize);
            }
        }
        let mut count = 0;
        let support = self
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(i, node)| {
                if !matches!(node, Node::Input) {
                    return None;
                }
                Some(if live[i] {
                    let ordinal = count;
                    count += 1;
                    Some(ordinal)
                } else {
                    None
                })
            })
            .collect();
        (support, count)
    }

    /// Enumerate a 64-aligned batch over dense live input ordinals. Higher unused lanes
    /// in a short first batch must be masked by the caller.
    pub(super) fn eval_assignment_batch(&self, support: &[Option<usize>], base: usize) -> Vec<u64> {
        self.eval_words(|ordinal| {
            let Some(bit) = support[ordinal as usize] else {
                return 0;
            };
            const LOW_BITS: [u64; 6] = [
                0xaaaa_aaaa_aaaa_aaaa,
                0xcccc_cccc_cccc_cccc,
                0xf0f0_f0f0_f0f0_f0f0,
                0xff00_ff00_ff00_ff00,
                0xffff_0000_ffff_0000,
                0xffff_ffff_0000_0000,
            ];
            if bit < LOW_BITS.len() {
                LOW_BITS[bit]
            } else if (base >> bit) & 1 == 1 {
                u64::MAX
            } else {
                0
            }
        })
    }

    /// The value of every node for 64 input assignments at once: bit `j` of input `k`'s word
    /// is its value in assignment `j`.
    pub fn eval_words(&self, input: impl Fn(u32) -> u64) -> Vec<u64> {
        self.eval_words_after(|k, _| input(k))
    }

    /// [`eval_words`](Self::eval_words) with inputs that may depend on nodes made before
    /// them, whose words `input` is given: there are as many as the input's own number.
    pub(super) fn eval_words_after(&self, mut input: impl FnMut(u32, &[u64]) -> u64) -> Vec<u64> {
        let mut vals: Vec<u64> = Vec::with_capacity(self.nodes.len());
        let mut k = 0;
        for n in &self.nodes {
            let v = match *n {
                Node::Const => 0,
                Node::Input => {
                    k += 1;
                    input(k - 1, &vals)
                }
                Node::And(a, b) => {
                    let get = |l: L| {
                        let x = vals[(l >> 1) as usize];
                        if l & 1 == 1 { !x } else { x }
                    };
                    get(a) & get(b)
                }
            };
            vals.push(v);
        }
        vals
    }

    /// A literal's word in `eval_words`'s result.
    pub fn word(vals: &[u64], l: L) -> u64 {
        let x = vals[(l >> 1) as usize];
        if l & 1 == 1 { !x } else { x }
    }

    /// A literal's value in `eval_all`'s result.
    pub fn value(vals: &[bool], l: L) -> bool {
        vals[(l >> 1) as usize] != (l & 1 == 1)
    }

    /// The conjunction of many.
    pub fn and_all(&mut self, ls: &[L]) -> L {
        ls.iter().fold(TRUE, |acc, &l| self.and(acc, l))
    }

    /// The disjunction of many.
    pub fn or_all(&mut self, ls: &[L]) -> L {
        ls.iter().fold(FALSE, |acc, &l| self.or(acc, l))
    }

    /// Necessary equalities exposed by asserting literals: true conjunctions are expanded,
    /// including the zero bits of an OR target; a fixed XOR relates its two operands.
    pub(super) fn asserted_aliases(&self, asserted: &[L]) -> Vec<(L, L)> {
        let mut stack = asserted.to_vec();
        let mut seen = IdMap::default();
        let mut aliases = Vec::new();
        while let Some(l) = stack.pop() {
            if seen.len() >= 4096 {
                break;
            }
            if l <= TRUE || seen.insert(l, ()).is_some() {
                continue;
            }
            if let Some((a, b)) = self.xor_children(l) {
                aliases.push((a, b ^ 1));
            } else if l & 1 == 0
                && let Node::And(a, b) = self.nodes[(l >> 1) as usize]
            {
                stack.extend([b, a]);
            }
        }
        aliases
    }
}

/// The clauses of an AIG's goals for a SAT solver: a variable per node the clauses need
/// (inputs keep theirs for reading models back).
///
/// Gates are recognized before encoding (Tseitin's, with gate detection; see Eén, Mishchenko
/// and Sörensson, "Applying Logic Synthesis for Speeding Up SAT", 2007): an exclusive or or a
/// multiplexer (three and-gates, the inner two used nowhere else) is one variable and four
/// clauses, not three variables and nine; a majority's four private inner gates become one
/// variable and six clauses; and a tree of and-gates, the inner ones used nowhere else, is
/// one variable and a clause per input plus one. Optional three-input parity encoding inlines
/// a private intermediate XOR into one variable and eight four-literal clauses. Encoding
/// size and propagation behavior are measured separately: fewer variables alone need not
/// make a search cheaper.
#[derive(Clone, Debug)]
pub struct Cnf {
    /// AIG node → solver variable (`NONE` for a node without one).
    var: Vec<u32>,
    /// The clauses, as given to the solver, when kept (for a certificate).
    pub clauses: Vec<Vec<Lit>>,
    keep: bool,
    emitted: usize,
    /// Scratch of [`extend`](Self::extend), per node and zero between calls: the uses of a
    /// node within the cone being encoded, and whether it needs a variable.
    uses: Vec<u32>,
    need: Vec<bool>,
}

const NONE: u32 = u32::MAX;

/// How a node that has a variable is encoded.
enum Gate {
    /// `x ⊕ y`.
    Xor(L, L),
    /// Three-input parity, with a private intermediate XOR inlined.
    Xor3(L, L, L),
    /// `¬(c ? t : e)`.
    NotMux(L, L, L),
    /// The complement of a majority: `¬((x ∧ y) ∨ (x ∧ z) ∨ (y ∧ z))`.
    NotMaj(L, L, L),
    /// The conjunction of `leaves[start..end]`.
    And(usize, usize),
}

impl Cnf {
    /// Clauses for every gate `roots` reach, added to `solver` (and kept in
    /// [`clauses`](Self::clauses) when `keep`).
    pub fn encode(aig: &Aig, roots: &[L], solver: &mut Solver, keep: bool) -> Cnf {
        Self::encode_with_xor3(aig, roots, solver, keep, false)
    }

    pub(super) fn encode_with_xor3(
        aig: &Aig,
        roots: &[L],
        solver: &mut Solver,
        keep: bool,
        xor3: bool,
    ) -> Cnf {
        let mut cnf = Cnf::empty(keep);
        cnf.extend(aig, roots, solver, xor3);
        cnf
    }

    /// [`encode_with_xor3`](Self::encode_with_xor3), unless `alarm` rings meanwhile. Then
    /// `solver` has some of the clauses, and is of no use.
    pub(super) fn encode_until(
        aig: &Aig,
        roots: &[L],
        solver: &mut Solver,
        keep: bool,
        xor3: bool,
        alarm: &mut Alarm<'_>,
    ) -> Option<Cnf> {
        let mut cnf = Cnf::empty(keep);
        cnf.extend_until(aig, roots, solver, xor3, alarm)
            .then_some(cnf)
    }

    /// An encoding of nothing yet (see [`extend`](Self::extend)).
    pub(crate) fn empty(keep: bool) -> Cnf {
        Cnf {
            var: Vec::new(),
            clauses: Vec::new(),
            keep,
            emitted: 0,
            uses: Vec::new(),
            need: Vec::new(),
        }
    }

    /// Clauses for every gate `roots` reach that has none yet, added to `solver`: the
    /// encoding grows with the graph, at the cost of what is new. A node encoded before is
    /// an input of what is encoded now (its variable is its meaning), so the gates chosen for
    /// one call's cone are chosen as for a graph that ended there.
    pub(crate) fn extend<S: Backend + ?Sized>(
        &mut self,
        aig: &Aig,
        roots: &[L],
        solver: &mut S,
        xor3: bool,
    ) {
        self.extend_until(aig, roots, solver, xor3, &mut { Alarm::SILENT });
    }

    /// [`extend`](Self::extend), unless `alarm` rings meanwhile: whether it is done. If not,
    /// neither this nor what `solver` was given is of use.
    pub(super) fn extend_until<S: Backend + ?Sized>(
        &mut self,
        aig: &Aig,
        roots: &[L],
        solver: &mut S,
        xor3: bool,
        alarm: &mut Alarm<'_>,
    ) -> bool {
        let n = aig.nodes.len();
        let first = self.var.is_empty();
        self.var.resize(n, NONE);
        self.uses.resize(n, 0);
        self.need.resize(n, false);
        // The cone: the nodes without a variable that the roots reach through such nodes,
        // highest first (a node comes after its operands).
        let mut cone: Vec<u32> = Vec::new();
        if first {
            // The first encoding is of most of the graph, so it is read from the top down.
            // `need` marks what is reached and not met yet, `open` nodes.
            let need = &mut self.need;
            let mut mark = |l: L| -> usize {
                usize::from(!core::mem::replace(&mut need[(l >> 1) as usize], true))
            };
            let mut open: usize = roots.iter().map(|&r| mark(r)).sum();
            let mut i = n;
            while open > 0 {
                i -= 1;
                if self.need[i] {
                    if alarm.rings(1) {
                        return false;
                    }
                    self.need[i] = false;
                    open -= 1;
                    cone.push(i as u32);
                    if let Node::And(a, b) = aig.nodes[i] {
                        for l in [a, b] {
                            let new = !core::mem::replace(&mut self.need[(l >> 1) as usize], true);
                            open += usize::from(new);
                        }
                    }
                }
            }
        } else {
            let mut stack: Vec<u32> = roots.iter().map(|r| r >> 1).collect();
            while let Some(i) = stack.pop() {
                // `need` marks the visited here; it is reset below, before its own use.
                if self.var[i as usize] != NONE || self.need[i as usize] {
                    continue;
                }
                self.need[i as usize] = true;
                cone.push(i);
                if let Node::And(a, b) = aig.nodes[i as usize] {
                    stack.extend([a >> 1, b >> 1]);
                }
            }
            for &i in &cone {
                self.need[i as usize] = false;
            }
            cone.sort_unstable_by(|a, b| b.cmp(a));
        }
        let var = &self.var;
        let (uses, need) = (&mut self.uses, &mut self.need);
        // Uses of each node within the cone (a root counts as a use, so it keeps its
        // variable): one pass down from the top counts them.
        for &r in roots {
            uses[(r >> 1) as usize] += 2;
        }
        for &i in &cone {
            if let Node::And(a, b) = aig.nodes[i as usize] {
                uses[(a >> 1) as usize] += 1;
                uses[(b >> 1) as usize] += 1;
            }
        }
        let private_inner = |l: L, uses: &[u32]| -> Option<(L, L)> {
            let at = (l >> 1) as usize;
            match aig.nodes[at] {
                Node::And(a, b) if uses[at] == 1 && var[at] == NONE => Some((a, b)),
                _ => None,
            }
        };
        // A logical XOR, mux or majority can bypass its AND internals even when
        // another logical gate shares them. Explicit roots and operands of other
        // selected gates still set `need`, so genuinely observed internals retain
        // their own variables and definitions.
        let inner = |l: L| -> Option<(L, L)> {
            let at = (l >> 1) as usize;
            match aig.nodes[at] {
                // (Not through a node encoded before: its operands may have no variable of
                // their own, and it is an input here.)
                Node::And(a, b) if var[at] == NONE => Some((a, b)),
                _ => None,
            }
        };
        // `¬P ∧ ¬Q` with P and Q inner gates: an exclusive or or a multiplexer.
        let gate2 = |a: L, b: L| -> Option<Gate> {
            if a & 1 == 0 || b & 1 == 0 {
                return None;
            }
            let ((p0, p1), (q0, q1)) = (inner(a)?, inner(b)?);
            if (q0 == p0 ^ 1 && q1 == p1 ^ 1) || (q0 == p1 ^ 1 && q1 == p0 ^ 1) {
                // P ∨ Q = (p0 ↔ p1).
                return Some(Gate::Xor(p0, p1));
            }
            for (c, t) in [(p0, p1), (p1, p0)] {
                for (d, e) in [(q0, q1), (q1, q0)] {
                    if d == c ^ 1 {
                        return Some(Gate::NotMux(c, t, e));
                    }
                }
            }
            None
        };
        let majority = |a: L, b: L| -> Option<Gate> {
            // A majority's positive AIG node is the complement of three pairwise
            // products. Any independently observed inner gate is encoded too.
            for (tree, pair) in [(a, b), (b, a)] {
                if tree & 1 != 0 || pair & 1 == 0 {
                    continue;
                }
                let Some((p, q)) = inner(tree) else { continue };
                if p & 1 == 0 || q & 1 == 0 {
                    continue;
                }
                let (Some((p0, p1)), Some((q0, q1)), Some((r0, r1))) =
                    (inner(p), inner(q), inner(pair))
                else {
                    continue;
                };
                for (x, y) in [(p0, p1), (p1, p0)] {
                    let z = if q0 == x {
                        q1
                    } else if q1 == x {
                        q0
                    } else {
                        continue;
                    };
                    if (r0 == y && r1 == z) || (r0 == z && r1 == y) {
                        return Some(Gate::NotMaj(x, y, z));
                    }
                }
            }
            None
        };
        let compact_majority = |a: L, b: L, uses: &[u32], need: &[bool]| -> Option<(Gate, usize)> {
            // Compact full-adder carry `¬((x ∧ y) ∨ (c ∧ (x ⊕ y))) == ¬maj(x, y, c)`.
            if a & 1 == 0 || b & 1 == 0 {
                return None;
            }
            for (xy_neg, cs_neg) in [(a, b), (b, a)] {
                let (Some((x, y)), Some((r0, r1))) = (inner(xy_neg), inner(cs_neg)) else {
                    continue;
                };
                let cs_idx = (cs_neg >> 1) as usize;
                for (c, s) in [(r0, r1), (r1, r0)] {
                    let Some((ps, qs)) = inner(s & !1) else {
                        continue;
                    };
                    if ps & 1 == 0 || qs & 1 == 0 {
                        continue;
                    }
                    let (Some((u0, u1)), Some((v0, v1))) = (inner(ps), inner(qs)) else {
                        continue;
                    };
                    if !((v0 == u0 ^ 1 && v1 == u1 ^ 1) || (v0 == u1 ^ 1 && v1 == u0 ^ 1)) {
                        continue;
                    }
                    let (u, v) = (u0, u1 ^ (s & 1));
                    if (u == x && v == y)
                        || (u == y && v == x)
                        || (u == x ^ 1 && v == y ^ 1)
                        || (u == y ^ 1 && v == x ^ 1)
                    {
                        let dec = if uses[cs_idx] == 1 && !need[cs_idx] {
                            (s >> 1) as usize
                        } else {
                            0
                        };
                        return Some((Gate::NotMaj(x, y, c), dec));
                    }
                }
            }
            None
        };
        let special = |a, b| gate2(a, b).or_else(|| majority(a, b));
        // Which nodes get a variable, and how each is encoded: from the top down, a node's
        // users are decided before it.
        for &r in roots {
            need[(r >> 1) as usize] = true;
        }
        let mut gates: Vec<(u32, Gate)> = Vec::new();
        let mut leaves: Vec<L> = Vec::new();
        let mut stack = Vec::new();
        for &i in &cone {
            let i = i as usize;
            if !need[i] {
                continue;
            }
            if alarm.rings(8) {
                return false;
            }
            let Node::And(a, b) = aig.nodes[i] else {
                continue;
            };
            let mut detected = special(a, b);
            if detected.is_none()
                && let Some((g, dec)) = compact_majority(a, b, uses, need)
            {
                if dec != 0 {
                    uses[dec] = uses[dec].saturating_sub(1);
                }
                detected = Some(g);
            }
            let detected = match detected {
                Some(Gate::Xor(x, y)) if xor3 && uses[i] > 1 => {
                    let mut triple = None;
                    for (operand, other) in [(x, y), (y, x)] {
                        // The parent XOR's two private products account for both uses of
                        // this intermediate. An observed root or another user prevents it
                        // from being hidden. Single-use outputs keep their binary operands
                        // visible for root-conditioned alias extraction.
                        if var[(operand >> 1) as usize] == NONE
                            && uses[(operand >> 1) as usize] == 2
                            && let Node::And(p, q) = aig.nodes[(operand >> 1) as usize]
                            && let Some(Gate::Xor(u, v)) = gate2(p, q)
                            && (u >> 1) != (other >> 1)
                            && (v >> 1) != (other >> 1)
                        {
                            triple = Some(Gate::Xor3(u, v ^ (operand & 1), other));
                            break;
                        }
                    }
                    triple.or(Some(Gate::Xor(x, y)))
                }
                other => other,
            };
            let gate = detected.unwrap_or_else(|| {
                // The inputs of the tree of and-gates under `i`.
                let start = leaves.len();
                stack.extend([b, a]);
                while let Some(l) = stack.pop() {
                    match private_inner(l, uses) {
                        Some((x, y)) if l & 1 == 0 && special(x, y).is_none() => {
                            stack.extend([y, x]);
                        }
                        _ => leaves.push(l),
                    }
                }
                Gate::And(start, leaves.len())
            });
            let operands: &[L] = match &gate {
                Gate::Xor(x, y) => &[*x, *y],
                Gate::Xor3(x, y, z) => &[*x, *y, *z],
                Gate::NotMux(c, t, e) => &[*c, *t, *e],
                Gate::NotMaj(x, y, z) => &[*x, *y, *z],
                Gate::And(s, e) => &leaves[*s..*e],
            };
            for &l in operands {
                need[(l >> 1) as usize] = true;
            }
            gates.push((i as u32, gate));
        }
        // The variables, lowest node first; then the scratch is zero again: what was
        // touched is the cone, its operands and the roots.
        let new: Vec<u32> = (cone.iter().rev().copied())
            .filter(|&i| need[i as usize])
            .collect();
        for &i in &cone {
            if let Node::And(a, b) = aig.nodes[i as usize] {
                for l in [a, b] {
                    self.uses[(l >> 1) as usize] = 0;
                    self.need[(l >> 1) as usize] = false;
                }
            }
            self.uses[i as usize] = 0;
            self.need[i as usize] = false;
        }
        for &r in roots {
            self.uses[(r >> 1) as usize] = 0;
            self.need[(r >> 1) as usize] = false;
        }
        for (&i, v) in new.iter().zip(solver.new_vars(new.len() as u32)) {
            self.var[i as usize] = v;
        }
        let cnf = self;
        if new.first() == Some(&0) {
            let f = cnf.lit(FALSE);
            cnf.push(solver, &[!f]);
        }
        let mut long = Vec::new();
        for (i, gate) in gates.into_iter().rev() {
            if alarm.rings(16) {
                return false;
            }
            let g = Lit::pos(cnf.var[i as usize]);
            match gate {
                Gate::Xor(x, y) => {
                    let (x, y) = (cnf.lit(x), cnf.lit(y));
                    cnf.push(solver, &[!g, x, y]);
                    cnf.push(solver, &[!g, !x, !y]);
                    cnf.push(solver, &[g, !x, y]);
                    cnf.push(solver, &[g, x, !y]);
                }
                Gate::Xor3(x, y, z) => {
                    let (x, y, z) = (cnf.lit(x), cnf.lit(y), cnf.lit(z));
                    for assignment in 0..8u32 {
                        let clause = [
                            if assignment.count_ones() & 1 == 1 {
                                g
                            } else {
                                !g
                            },
                            if assignment & 1 == 0 { x } else { !x },
                            if assignment & 2 == 0 { y } else { !y },
                            if assignment & 4 == 0 { z } else { !z },
                        ];
                        cnf.emitted += 1;
                        if cnf.keep {
                            cnf.clauses.push(clause.to_vec());
                        }
                        // Initially watch the output and the outer input (an adder's
                        // incoming carry), rather than the two lowest numbered inputs.
                        solver.add_clause_watching(&clause, [clause[0], clause[3]]);
                    }
                }
                Gate::NotMux(c, t, e) => {
                    let (c, t, e) = (cnf.lit(c), cnf.lit(t), cnf.lit(e));
                    // g = ¬(c ? t : e).
                    cnf.push(solver, &[!c, !t, !g]);
                    cnf.push(solver, &[!c, t, g]);
                    cnf.push(solver, &[c, !e, !g]);
                    cnf.push(solver, &[c, e, g]);
                }
                Gate::NotMaj(x, y, z) => {
                    let (x, y, z) = (cnf.lit(x), cnf.lit(y), cnf.lit(z));
                    for (a, b) in [(x, y), (x, z), (y, z)] {
                        cnf.push(solver, &[!a, !b, !g]);
                        cnf.push(solver, &[a, b, g]);
                    }
                }
                Gate::And(s, e) => {
                    long.clear();
                    long.push(g);
                    for &l in &leaves[s..e] {
                        let x = cnf.lit(l);
                        cnf.push(solver, &[!g, x]);
                        long.push(!x);
                    }
                    cnf.push(solver, &long);
                }
            }
        }
        true
    }

    /// The number of clauses given to the solver.
    pub fn emitted(&self) -> usize {
        self.emitted
    }

    fn push<S: Backend + ?Sized>(&mut self, solver: &mut S, c: &[Lit]) {
        self.emitted += 1;
        if self.keep {
            self.clauses.push(c.to_vec());
        }
        solver.add_clause(c);
    }

    /// The solver literal of an AIG literal (its node must have a variable: a root's does).
    pub fn lit(&self, l: L) -> Lit {
        let v = self.var[(l >> 1) as usize];
        debug_assert_ne!(v, NONE, "a node without a variable");
        Lit::new(v, l & 1 == 0)
    }

    pub(crate) fn mapped_lit(&self, l: L) -> Option<Lit> {
        let &v = self.var.get((l >> 1) as usize)?;
        (v != NONE).then(|| Lit::new(v, l & 1 == 0))
    }

    /// Asserts an AIG literal (a root's).
    pub fn assert(&mut self, l: L, solver: &mut Solver) {
        let x = self.lit(l);
        self.push(solver, &[x]);
    }

    /// The value of an AIG literal in a model: an input's, or a root's (inputs not reached
    /// are false).
    pub fn value(&self, l: L, model: &[bool]) -> bool {
        let v = match self.var.get((l >> 1) as usize) {
            Some(&v) if v != NONE => model.get(v as usize).copied().unwrap_or(false),
            _ => false,
        };
        v != (l & 1 == 1)
    }
}
