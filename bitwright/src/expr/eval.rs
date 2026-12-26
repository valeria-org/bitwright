//! Concrete evaluation and substitution.

use std::collections::{BTreeMap, HashMap};
use std::hash::BuildHasher;
use std::num::NonZeroU32;
use std::rc::Rc;

use super::{Context, Expr, ExtCallKey, Node, OpCode};
use crate::error::Error;
use crate::hash::IdMap;
use crate::value::narrow;
use crate::{BitVec, SymbolKey, Width};

/// Only the most recent root set is cached. Nodes are immutable until `Context::clear`,
/// which invalidates this plan. Registers cover the reachable subgraph, not the whole arena.
#[derive(Default)]
pub(super) struct Plan {
    roots: Vec<u32>,
    outputs: Vec<u32>,
    instructions: Vec<Instruction>,
    arrays: Option<Box<ArraySchedule>>,
    narrow: bool,
    has_native: bool,
    /// Needed only by mixed plans; homogeneous plans keep their simpler loops.
    routes: Vec<Route>,
    projections: Projections,
    words: Vec<u128>,
    values: Vec<BitVec>,
}

struct Route {
    native: bool,
    /// The result needs a word register: native output or input to native arithmetic.
    word: bool,
    /// Compact BitVec register, or u32::MAX when no fallback consumes the result.
    value: u32,
}

struct Instruction {
    id: u32,
    /// Child fields hold register indices; non-child fields retain their original meaning.
    node: Node,
}

/// One entry per reachable extension output, in evaluation order. The first
/// output encountered computes the entire tuple and writes its siblings' slots.
/// Only links are cached, so a warm plan never reuses a previous environment.
#[derive(Default)]
struct Projections(Vec<Projection>);

struct Projection {
    slot: u32,
    width: u16,
    output: u8,
    first: bool,
    // At most one entry per node. A successor always has a larger index.
    next: Option<NonZeroU32>,
}

impl Projections {
    fn record(&mut self, tails: &mut IdMap<ExtCallKey, usize>, slot: u32, n: Node) {
        let Some((_, output)) = n.op.as_ext() else {
            return;
        };
        let at = self.0.len();
        let previous = tails.insert(n.ext_key(), at);
        if let Some(i) = previous {
            self.0[i].next = NonZeroU32::new(at as u32);
        }
        self.0.push(Projection {
            slot,
            width: n.width,
            output: output as u8,
            first: previous.is_none(),
            next: None,
        });
    }

    fn write(
        &self,
        first: &Projection,
        out: &[BitVec],
        mut put: impl FnMut(u32, BitVec),
    ) -> Result<(), Error> {
        let mut current = Some(first);
        while let Some(p) = current {
            let k = usize::from(p.output);
            let v = out
                .get(k)
                .filter(|v| v.width().bits() == p.width)
                .ok_or_else(|| {
                    Error::Contract(format!(
                        "extension output {k} changed its declared width or is missing"
                    ))
                })?;
            put(p.slot, *v);
            current = p.next.map(|i| &self.0[i.get() as usize]);
        }
        Ok(())
    }
}

impl Plan {
    pub(super) fn clear(&mut self) {
        self.roots.clear();
        self.outputs.clear();
        self.instructions.clear();
        self.arrays = None;
        self.routes.clear();
        self.projections.0.clear();
        self.words.clear();
        self.values.clear();
    }

    fn native_supported(node: Node, width: impl Fn(u32) -> u16) -> bool {
        node.width <= 128
            && !node.op.is_fp()
            && !node.op.is_arr()
            && node.op.as_ext().is_none()
            && node
                .op
                .as_bin()
                .is_none_or(|op| narrow::bin_supported(op, node.width))
            && node.children().all(|child| width(child) <= 128)
    }

    fn prepare(&mut self, cx: &mut Context, roots: &[u32]) {
        self.clear();
        let order = cx.post_order_ids(roots);
        let mut slots = IdMap::default();
        let mut tails = IdMap::default();
        slots.reserve(order.len());
        self.instructions.reserve(order.len());
        self.narrow = true;
        self.has_native = false;
        for id in order {
            let mut node = cx.node(id);
            self.projections
                .record(&mut tails, self.instructions.len() as u32, node);
            let native = Self::native_supported(node, |child| cx.wid(child));
            self.narrow &= native;
            self.has_native |= native;
            let arity = node.op.arity();
            if arity > 0 {
                node.a = slots[&node.a];
            }
            if arity > 1 {
                node.b = slots[&node.b];
            }
            if arity > 2 {
                node.c = slots[&node.c];
            }
            slots.insert(id, self.instructions.len() as u32);
            self.instructions.push(Instruction { id, node });
        }
        self.outputs.extend(roots.iter().map(|r| slots[r]));
        self.roots.extend_from_slice(roots);
        if self.narrow {
            self.words.resize(self.instructions.len(), 0);
        } else if !self.has_native {
            self.values
                .resize(self.instructions.len(), BitVec::zero(Width::W1));
        } else {
            self.routes.reserve(self.instructions.len());
            for inst in &self.instructions {
                let native =
                    Self::native_supported(inst.node, |r| self.instructions[r as usize].node.width);
                self.routes.push(Route {
                    native,
                    word: native,
                    value: if native { u32::MAX } else { 0 },
                });
            }
            for (slot, inst) in self.instructions.iter().enumerate() {
                let native = self.routes[slot].native;
                for child in inst.node.children() {
                    let route = &mut self.routes[child as usize];
                    if native {
                        route.word = true;
                    } else {
                        route.value = 0;
                    }
                }
            }
            let mut values = 0;
            for route in &mut self.routes {
                if route.value != u32::MAX {
                    route.value = values;
                    values += 1;
                }
            }
            self.values.resize(values as usize, BitVec::zero(Width::W1));
            let words = self
                .routes
                .iter()
                .rposition(|r| r.word)
                .map_or(0, |i| i + 1);
            self.words.resize(words, 0);
        }
    }

    // This dispatch is shared by both loops, but a call per node slows cheap arithmetic.
    #[inline(always)]
    fn eval_word(
        &self,
        cx: &Context,
        inst: &Instruction,
        env: &(impl Env + ?Sized),
    ) -> Result<u128, Error> {
        let n = inst.node;
        let get = |r: u32| self.words[r as usize];
        let width = |r: u32| self.instructions[r as usize].node.width;
        Ok(match n.op {
            OpCode::Const => cx.const_val(inst.id).unwrap().to_u128().unwrap(),
            OpCode::Sym => cx.eval_symbol(n.a, env)?.to_u128().unwrap(),
            OpCode::Zext => get(n.a),
            OpCode::Sext => narrow::signed(get(n.a), width(n.a)) as u128 & narrow::mask(n.width),
            OpCode::Extract => (get(n.a) >> n.b) & narrow::mask(n.width),
            OpCode::Concat => (get(n.a) << width(n.b)) | get(n.b),
            OpCode::Select => {
                if get(n.a) != 0 {
                    get(n.b)
                } else {
                    get(n.c)
                }
            }
            op => {
                if let Some(u) = op.as_un() {
                    narrow::un(u, n.width, get(n.a))
                } else if let Some(b) = op.as_bin() {
                    narrow::bin(b, n.width, get(n.a), get(n.b))
                } else {
                    u128::from(narrow::cmp(
                        op.as_cmp().unwrap(),
                        width(n.a),
                        get(n.a),
                        get(n.b),
                    ))
                }
            }
        })
    }

    // Keep the homogeneous loop independent of the mixed dispatch's code size and branches.
    #[inline(never)]
    fn run_narrow(
        &mut self,
        cx: &Context,
        env: &(impl Env + ?Sized),
    ) -> Result<Vec<BitVec>, Error> {
        for (slot, inst) in self.instructions.iter().enumerate() {
            self.words[slot] = self.eval_word(cx, inst, env)?;
        }
        Ok(self
            .outputs
            .iter()
            .map(|&r| {
                BitVec::wrapping_from_u128(
                    cx.width_of(self.instructions[r as usize].id),
                    self.words[r as usize],
                )
            })
            .collect())
    }
}

impl Projections {
    /// Both mixed and all-wide plans use BitVec registers for extension outputs.
    /// Later projections only read their prefilled register, even if unrelated
    /// instructions or another invocation of the operation intervened.
    fn fallback(
        &self,
        cx: &Context,
        inst: &Instruction,
        projections: &mut std::slice::Iter<'_, Projection>,
        values: &mut [BitVec],
        register: impl Fn(u32) -> usize,
        env: &(impl Env + ?Sized),
    ) -> Result<BitVec, Error> {
        let get = |r| values[register(r)];
        if inst.node.op.as_ext().is_some() {
            let p = projections.next().expect("scheduled extension output");
            if p.first {
                let out = cx.eval_ext_outputs(inst.node, get)?;
                self.write(p, &out, |slot, v| values[register(slot)] = v)?;
            }
            Ok(values[register(p.slot)])
        } else {
            cx.eval_node_mapped(inst.id, inst.node, get, |key, width| env.value(key, width))
        }
    }
}

impl Plan {
    fn run(&mut self, cx: &Context, env: &(impl Env + ?Sized)) -> Result<Vec<BitVec>, Error> {
        if self.narrow {
            return self.run_narrow(cx, env);
        }
        let mut projections = self.projections.0.iter();
        if !self.has_native {
            for (slot, inst) in self.instructions.iter().enumerate() {
                let v = self.projections.fallback(
                    cx,
                    inst,
                    &mut projections,
                    &mut self.values,
                    |r| r as usize,
                    env,
                )?;
                self.values[slot] = v;
            }
            Ok(self
                .outputs
                .iter()
                .map(|&r| self.values[r as usize])
                .collect())
        } else {
            for (slot, inst) in self.instructions.iter().enumerate() {
                let route = &self.routes[slot];
                if route.native {
                    let v = self.eval_word(cx, inst, env)?;
                    self.words[slot] = v;
                    if route.value != u32::MAX {
                        self.values[route.value as usize] =
                            BitVec::wrapping_from_u128(cx.width_of(inst.id), v);
                    }
                } else {
                    let v = self.projections.fallback(
                        cx,
                        inst,
                        &mut projections,
                        &mut self.values,
                        |r| self.routes[r as usize].value as usize,
                        env,
                    )?;
                    self.values[route.value as usize] = v;
                    if route.word {
                        self.words[slot] = v.to_u128().unwrap();
                    }
                }
            }
            Ok(self
                .outputs
                .iter()
                .map(|&r| {
                    let slot = r as usize;
                    let value = self.routes[slot].value;
                    if value != u32::MAX {
                        self.values[value as usize]
                    } else {
                        BitVec::wrapping_from_u128(
                            cx.width_of(self.instructions[slot].id),
                            self.words[slot],
                        )
                    }
                })
                .collect())
        }
    }
}

/// A concrete array value: a default element for all unmentioned indices, plus a finite
/// map of overrides at specific indices.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConcreteArray {
    /// Index bit-vector width.
    pub index_width: Width,
    /// Element bit-vector width.
    pub elem_width: Width,
    /// Value returned at any index not present in [`entries`](Self::entries).
    pub default: BitVec,
    /// Explicit index-to-element overrides.
    pub entries: BTreeMap<BitVec, BitVec>,
}

impl ConcreteArray {
    /// A constant array returning `default` at every index of width `index_width`.
    pub fn constant(index_width: Width, default: BitVec) -> Self {
        ConcreteArray {
            index_width,
            elem_width: default.width(),
            default,
            entries: BTreeMap::new(),
        }
    }

    /// Reads the element at `index`.
    pub fn get(&self, index: &BitVec) -> BitVec {
        self.entries.get(index).copied().unwrap_or(self.default)
    }

    /// Returns a new array updated at `index` with `value`.
    pub fn store(&self, index: BitVec, value: BitVec) -> Self {
        let mut next = self.clone();
        next.set(index, value);
        next
    }

    fn set(&mut self, index: BitVec, value: BitVec) {
        if value == self.default {
            self.entries.remove(&index);
        } else {
            self.entries.insert(index, value);
        }
    }

    /// Extensional equality of two concrete arrays of the same sort, exact even when
    /// `2^index_width` is small enough to be completely covered by `entries`.
    pub fn extensional_eq(&self, other: &Self) -> bool {
        self.equal_after(other, &[], &[])
    }

    fn get_after(&self, k: &BitVec, writes: &[(&BitVec, &BitVec)]) -> BitVec {
        writes
            .iter()
            .find(|(at, _)| *at == k)
            .map_or_else(|| self.get(k), |(_, v)| **v)
    }

    // Pending writes on each side have distinct concrete indices.
    // Compare those cells first, then ignore their old values.
    fn equal_after(
        &self,
        other: &Self,
        left: &[(&BitVec, &BitVec)],
        right: &[(&BitVec, &BitVec)],
    ) -> bool {
        if self.index_width != other.index_width || self.elem_width != other.elem_width {
            return false;
        }
        let same = |k: &BitVec| self.get_after(k, left) == other.get_after(k, right);
        if left.iter().chain(right).any(|(k, _)| !same(k)) {
            return false;
        }
        if core::ptr::eq(self, other) {
            return true;
        }
        if self.default == other.default {
            // Both maps are ordered. Ignore explicit copies of the default
            // (entries is public) and the cells already compared above.
            let keep = |&(k, v): &(&BitVec, &BitVec)| {
                *v != self.default && left.iter().chain(right).all(|(a, _)| *a != k)
            };
            return self
                .entries
                .iter()
                .filter(keep)
                .eq(other.entries.iter().filter(keep));
        }
        // Defaults differ. Equality requires the union of overrides to
        // cover the entire finite index domain.
        let iw = self.index_width.bits();
        let max_covered = self.entries.len() as u128
            + other.entries.len() as u128
            + left.len() as u128
            + right.len() as u128;
        if iw >= 64 || (1u128 << iw) > max_covered {
            return false;
        }
        (0..1u64 << iw).all(|idx| same(&BitVec::wrapping_from_u64(self.index_width, idx)))
    }
}

/// Concrete values for array symbols produced by a solver or passed to
/// [`Context::eval_with_arrays`].
pub type ArrayModel = Vec<(SymbolKey, ConcreteArray)>;

/// Values for symbols, used by [`Context::eval`].
pub trait Env {
    /// The value bound to the symbol `key` of width `width`, if any.
    fn value(&self, key: &SymbolKey, width: Width) -> Option<BitVec>;
}

impl<S: BuildHasher> Env for HashMap<SymbolKey, BitVec, S> {
    fn value(&self, key: &SymbolKey, _width: Width) -> Option<BitVec> {
        self.get(key).copied()
    }
}

impl Env for BTreeMap<SymbolKey, BitVec> {
    fn value(&self, key: &SymbolKey, _width: Width) -> Option<BitVec> {
        self.get(key).copied()
    }
}

/// A concrete assignment of values to symbols (used by [`crate::sample`] and prover counterexamples).
pub type Model = Vec<(SymbolKey, BitVec)>;

impl Env for [(SymbolKey, BitVec)] {
    fn value(&self, key: &SymbolKey, _width: Width) -> Option<BitVec> {
        self.iter().find(|(k, _)| k == key).map(|(_, v)| *v)
    }
}

/// An [`Env`] backed by a closure.
#[derive(Clone, Copy, Debug)]
pub struct FnEnv<F>(pub F);

impl<F: Fn(&SymbolKey, Width) -> Option<BitVec>> Env for FnEnv<F> {
    fn value(&self, key: &SymbolKey, width: Width) -> Option<BitVec> {
        (self.0)(key, width)
    }
}

// Shared by replays of the same roots. Keep only the traversal and
// lifetimes here. Concrete array and symbol bindings belong to one run.
struct ArraySchedule {
    order: Vec<u32>,
    last_use: IdMap<u32, u32>,
    scalars: usize,
}

#[derive(Default)]
struct ArrayEvaluation {
    words: IdMap<u32, BitVec>,
    arrays: IdMap<u32, ArrayVersion>,
}

// Defer a few writes to a shared map as pairs of existing word slots.
// Materialize on longer branches and update unshared maps in place, so
// reads and destruction remain bounded even on very deep store chains.
const DEFERRED: usize = 8;

#[derive(Clone)]
struct ArrayVersion {
    base: Rc<ConcreteArray>,
    writes: Vec<(u32, u32)>,
}

impl ArrayVersion {
    fn new(array: ConcreteArray) -> Self {
        Self {
            base: Rc::new(array),
            writes: Vec::new(),
        }
    }

    fn pending<'a>(&self, words: &'a IdMap<u32, BitVec>) -> Vec<(&'a BitVec, &'a BitVec)> {
        self.writes
            .iter()
            .map(|(i, v)| (&words[i], &words[v]))
            .collect()
    }

    fn get(&self, words: &IdMap<u32, BitVec>, k: &BitVec) -> BitVec {
        for (i, v) in &self.writes {
            if &words[i] == k {
                return words[v];
            }
        }
        self.base.get(k)
    }

    fn store(&mut self, words: &IdMap<u32, BitVec>, i: u32, v: u32) {
        if self.base.entries.len() >= 64 && Rc::strong_count(&self.base) > 1 {
            // Different index expressions can select the same address.
            // Keep only the newest write to each concrete cell.
            if let Some((_, value)) = self
                .writes
                .iter_mut()
                .find(|(old, _)| words[old] == words[&i])
            {
                *value = v;
                return;
            }
            if self.writes.len() < DEFERRED {
                self.writes.push((i, v));
                return;
            }
        }
        let base = Rc::make_mut(&mut self.base);
        for (at, value) in self.writes.drain(..) {
            base.set(words[&at], words[&value]);
        }
        base.set(words[&i], words[&v]);
    }

    fn finish(self, words: &IdMap<u32, BitVec>) -> ConcreteArray {
        let mut array = Rc::unwrap_or_clone(self.base);
        for (i, v) in self.writes {
            array.set(words[&i], words[&v]);
        }
        array
    }
}

fn array_inputs(n: Node) -> impl Iterator<Item = u32> {
    let inputs = match n.op {
        OpCode::ArrStore | OpCode::ArrSelect => [Some(n.a), None],
        OpCode::ArrIte => [Some(n.b), Some(n.c)],
        OpCode::ArrEq => [Some(n.a), Some(n.b)],
        _ => [None, None],
    };
    inputs.into_iter().flatten()
}

impl Context {
    /// Evaluates `roots` under `env` and concrete `arrays` (for expressions containing array
    /// reads or array equalities). Unlisted array symbols default to all-zero constant arrays.
    pub fn eval_with_arrays(
        &mut self,
        roots: &[Expr],
        env: &(impl Env + ?Sized),
        arrays: &[(SymbolKey, ConcreteArray)],
    ) -> Result<Vec<BitVec>, Error> {
        Ok(self
            .eval_with_arrays_until(roots, env, arrays, None)?
            .expect("untimed evaluation"))
    }

    /// The solver can stop an expensive array replay. An interrupted
    /// evaluation has no result, never a partial interpretation.
    pub(crate) fn eval_with_arrays_until(
        &mut self,
        roots: &[Expr],
        env: &(impl Env + ?Sized),
        arrays: &[(SymbolKey, ConcreteArray)],
        deadline: Option<crate::engine::Deadline<'_>>,
    ) -> Result<Option<Vec<BitVec>>, Error> {
        let ids = self.ids(roots)?;
        if ids.is_empty() {
            return Ok(Some(Vec::new()));
        }
        if ids.iter().all(|&i| !self.has_arrays(i)) {
            return self.eval_ids(&ids, env).map(Some);
        }
        Ok(self
            .eval_array_nodes(&ids, env, arrays, deadline)?
            .map(|values| ids.iter().map(|i| values.words[i]).collect()))
    }

    /// Evaluates an array expression `root` under `env` and concrete `arrays`.
    pub fn eval_array(
        &mut self,
        root: super::ArrayExpr,
        env: &(impl Env + ?Sized),
        arrays: &[(SymbolKey, ConcreteArray)],
    ) -> Result<ConcreteArray, Error> {
        let rid = self.array_id(root)?;
        let mut values = self
            .eval_array_nodes(&[rid], env, arrays, None)?
            .expect("untimed evaluation");
        Ok(values
            .arrays
            .remove(&rid)
            .expect("root evaluated")
            .finish(&values.words))
    }

    fn eval_array_nodes(
        &mut self,
        roots: &[u32],
        env: &(impl Env + ?Sized),
        arrays: &[(SymbolKey, ConcreteArray)],
        deadline: Option<crate::engine::Deadline<'_>>,
    ) -> Result<Option<ArrayEvaluation>, Error> {
        let mut meter = deadline
            .map(|d| crate::engine::budget::Meter::new(crate::engine::Budget::UNLIMITED, Some(d)));
        if self
            .eval_plan
            .as_ref()
            .is_none_or(|p| p.roots != roots || p.arrays.is_none())
        {
            let order = self.post_order_ids(roots);
            let mut last_use = IdMap::default();
            let mut projections = Projections::default();
            let mut tails = IdMap::default();
            let mut scalars = 0;
            for &id in &order {
                if meter.as_mut().is_some_and(|m| m.visit().is_err()) {
                    return Ok(None);
                }
                let n = self.node(id);
                projections.record(&mut tails, id, n);
                if !matches!(
                    n.op,
                    OpCode::ArrSym | OpCode::ArrStore | OpCode::ArrConst | OpCode::ArrIte
                ) {
                    scalars += 1;
                }
                for input in array_inputs(n) {
                    last_use.insert(input, id);
                }
            }
            // Publish only a complete schedule. As with scalar evaluation,
            // context reset and rollback both invalidate the cached roots.
            let plan = self.eval_plan.get_or_insert_with(Default::default);
            plan.clear();
            plan.roots.extend_from_slice(roots);
            plan.projections = projections;
            plan.arrays = Some(Box::new(ArraySchedule {
                order,
                last_use,
                scalars,
            }));
        }
        let plan = self.eval_plan.as_ref().expect("prepared evaluation");
        let projections = &plan.projections;
        let ArraySchedule {
            order,
            last_use,
            scalars,
        } = plan.arrays.as_deref().expect("array schedule");
        let mut outputs = projections.0.iter();
        // Solver models are sorted by symbol. Caller-provided models
        // may be unsorted or contain duplicates, with the first binding
        // winning. Check for strict order once before binary searching.
        let sorted =
            arrays.len() >= 64 && order.len() >= 64 && arrays.is_sorted_by(|(a, _), (b, _)| a < b);
        let mut values = ArrayEvaluation::default();
        let ArrayEvaluation {
            words,
            arrays: versions,
        } = &mut values;
        words.reserve(*scalars);
        for &id in order {
            if meter.as_mut().is_some_and(|m| m.visit().is_err()) {
                return Ok(None);
            }
            let n = self.node(id);
            match n.op {
                OpCode::ArrSym => {
                    let entry = &self.arr_symbols.entries[n.a as usize];
                    let binding = if sorted {
                        arrays
                            .binary_search_by(|(k, _)| k.cmp(&entry.key))
                            .ok()
                            .map(|pos| &arrays[pos])
                    } else {
                        arrays.iter().find(|(k, _)| k == &entry.key)
                    };
                    let arr = match binding {
                        Some((_, a)) => {
                            if a.index_width != entry.index_width
                                || a.elem_width != entry.elem_width
                            {
                                return Err(Error::Unsupported(format!(
                                    "array `{}` sort mismatch during evaluation",
                                    entry.key
                                )));
                            }
                            a.clone()
                        }
                        None => ConcreteArray::constant(
                            entry.index_width,
                            BitVec::zero(entry.elem_width),
                        ),
                    };
                    versions.insert(id, ArrayVersion::new(arr));
                }
                OpCode::ArrConst => {
                    let iw = Width::new(n.b as u16)?;
                    let val = words[&n.a];
                    versions.insert(id, ArrayVersion::new(ConcreteArray::constant(iw, val)));
                }
                OpCode::ArrStore => {
                    // A chain of stores owns its map after the last read of the previous
                    // version. Forks keep sharing until a write needs its own copy.
                    let mut base = if last_use[&n.a] == id {
                        versions.remove(&n.a).expect("evaluated store base")
                    } else {
                        versions[&n.a].clone()
                    };
                    // A fork can copy a large map in a single visit.
                    if base.writes.len() == DEFERRED
                        && base.base.entries.len() >= 1024
                        && Rc::strong_count(&base.base) > 1
                        && meter.as_mut().is_some_and(|m| m.deadline_now().is_err())
                    {
                        return Ok(None);
                    }
                    base.store(words, n.b, n.c);
                    versions.insert(id, base);
                    // The sole array operand was already taken on last
                    // use. Skip the generic cleanup for this instruction.
                    continue;
                }
                OpCode::ArrIte => {
                    let cond = words[&n.a];
                    let chosen = if !cond.is_zero() { n.b } else { n.c };
                    let val = versions[&chosen].clone();
                    versions.insert(id, val);
                }
                OpCode::ArrSelect => {
                    let a = &versions[&n.a];
                    let val = a.get(words, &words[&n.b]);
                    words.insert(id, val);
                }
                OpCode::ArrEq => {
                    let (left, right) = (&versions[&n.a], &versions[&n.b]);
                    if left.base.entries.len().max(right.base.entries.len()) >= 1024
                        && meter.as_mut().is_some_and(|m| m.deadline_now().is_err())
                    {
                        return Ok(None);
                    }
                    let eq = left.base.equal_after(
                        &right.base,
                        &left.pending(words),
                        &right.pending(words),
                    );
                    words.insert(id, BitVec::from_bool(eq));
                }
                op if op.as_ext().is_some() => {
                    let p = outputs.next().expect("scheduled extension output");
                    if p.first {
                        let out = self.eval_ext_outputs(n, |c| words[&c])?;
                        projections.write(p, &out, |slot, v| {
                            words.insert(slot, v);
                        })?;
                    }
                }
                _ => {
                    let v = self.eval_node(id, |c| words[&c], |k, w| env.value(k, w))?;
                    words.insert(id, v);
                }
            }
            for input in array_inputs(n) {
                if last_use[&input] == id {
                    versions.remove(&input);
                }
            }
        }
        Ok(Some(values))
    }

    /// Evaluates `roots` under `env`. Iterative and memoized per call: a shared node is
    /// evaluated once. Outputs of the same host call share one evaluation, even when
    /// requested through separate roots. Repeating the same root set reuses its schedule and
    /// register storage; symbol values are read from `env` on every call.
    pub fn eval(
        &mut self,
        roots: &[Expr],
        env: &(impl Env + ?Sized),
    ) -> Result<Vec<BitVec>, Error> {
        let ids = self.ids(roots)?;
        self.eval_ids(&ids, env)
    }

    pub(crate) fn eval_ids(
        &mut self,
        roots: &[u32],
        env: &(impl Env + ?Sized),
    ) -> Result<Vec<BitVec>, Error> {
        if roots.is_empty() {
            return Ok(Vec::new());
        }
        let mut plan = self.eval_plan.take().unwrap_or_default();
        if plan.roots != roots || plan.arrays.is_some() {
            plan.prepare(self, roots);
        }
        let result = plan.run(self, env);
        self.eval_plan = Some(plan);
        result
    }

    fn eval_symbol(&self, symbol: u32, env: &(impl Env + ?Sized)) -> Result<BitVec, Error> {
        let entry = &self.symbols.entries[symbol as usize];
        let v = env
            .value(&entry.key, entry.width)
            .ok_or_else(|| Error::UnboundSymbol {
                key: entry.key.clone(),
            })?;
        if v.width() != entry.width {
            return Err(Error::EnvWidth {
                key: entry.key.clone(),
                expected: entry.width,
                got: v.width(),
            });
        }
        Ok(v)
    }

    /// The value of node `i` from its operands' values (`get`) and symbol values (`sym`).
    pub(crate) fn eval_node(
        &self,
        i: u32,
        get: impl Fn(u32) -> BitVec,
        sym: impl Fn(&SymbolKey, Width) -> Option<BitVec>,
    ) -> Result<BitVec, Error> {
        self.eval_node_mapped(i, self.node(i), get, sym)
    }

    fn eval_node_mapped(
        &self,
        i: u32,
        n: Node,
        get: impl Fn(u32) -> BitVec,
        sym: impl Fn(&SymbolKey, Width) -> Option<BitVec>,
    ) -> Result<BitVec, Error> {
        Ok(match n.op {
            OpCode::Const => self.const_val(i).unwrap_or(BitVec::zero(Width::W1)),
            OpCode::Sym => {
                let entry = &self.symbols.entries[n.a as usize];
                let v = sym(&entry.key, entry.width).ok_or_else(|| Error::UnboundSymbol {
                    key: entry.key.clone(),
                })?;
                if v.width() != entry.width {
                    return Err(Error::EnvWidth {
                        key: entry.key.clone(),
                        expected: entry.width,
                        got: v.width(),
                    });
                }
                v
            }
            OpCode::Zext => get(n.a).zext(self.width_of(i))?,
            OpCode::Sext => get(n.a).sext(self.width_of(i))?,
            OpCode::Extract => get(n.a).extract(n.b as u16, self.width_of(i))?,
            OpCode::Concat => BitVec::concat(&get(n.a), &get(n.b))?,
            OpCode::Select => BitVec::select(&get(n.a), &get(n.b), &get(n.c))?,
            op if op.as_ext().is_some() => {
                let (_, k) = op.as_ext().unwrap();
                self.eval_ext_outputs(n, get)?[k]
            }
            op => {
                if let Some(u) = op.as_un() {
                    BitVec::apply_un(u, &get(n.a))?
                } else if let Some(b) = op.as_bin() {
                    BitVec::bin_unchecked(b, &get(n.a), &get(n.b))
                } else if let Some(c) = op.as_cmp() {
                    BitVec::from_bool(BitVec::cmp_unchecked(c, &get(n.a), &get(n.b)))
                } else if let Some(d) = self.fp_desc(i) {
                    let args: Vec<BitVec> = n.children().map(&get).collect();
                    crate::fp::eval(&d, &args)
                } else if op.is_arr() {
                    return Err(Error::Unsupported(
                        "evaluating an expression with arrays requires eval_with_arrays".into(),
                    ));
                } else {
                    unreachable!("every opcode is covered")
                }
            }
        })
    }

    fn eval_ext_outputs(&self, n: Node, get: impl Fn(u32) -> BitVec) -> Result<Vec<BitVec>, Error> {
        let mut args = [BitVec::zero(Width::W1); crate::ext::MAX_ARGS];
        for (dst, child) in args.iter_mut().zip(n.children()) {
            *dst = get(child);
        }
        let (arity, k) = n.op.as_ext().expect("extension output");
        let op = self
            .registry
            .as_deref()
            .and_then(|r| r.op_at(n.aux))
            .ok_or_else(|| Error::Contract("an extension node without its operation".into()))?;
        let out = crate::ext::run_eval(op, &args[..arity])
            .map_err(|why| Error::Contract(format!("`{}`: {why}", op.name())))?;
        if k >= out.len() {
            return Err(Error::Contract(format!(
                "`{}` has no output {k}",
                op.name()
            )));
        }
        Ok(out)
    }

    /// Simultaneously replaces every occurrence of each `from` by its `to` in `roots`
    /// (replacements are not substituted again), rebuilding through the canonicalizing
    /// constructors. Each pair must have equal widths.
    pub fn substitute(&mut self, roots: &[Expr], map: &[(Expr, Expr)]) -> Result<Vec<Expr>, Error> {
        let ids = self.ids(roots)?;
        let mut repl: IdMap<u32, u32> = IdMap::default();
        for &(from, to) in map {
            let (f, t) = (self.id(from)?, self.id(to)?);
            let (wf, wt) = (self.wid(f), self.wid(t));
            if wf != wt {
                return Err(crate::WidthError::Mismatch {
                    left: wf,
                    right: wt,
                }
                .into());
            }
            if repl.insert(f, t).is_some() {
                return Err(Error::DuplicateSubstitution);
            }
        }
        let out = self.substitute_ids(&ids, &repl)?;
        Ok(out.into_iter().map(|i| self.handle(i)).collect())
    }

    /// Applies the substitution `s` to `roots`, working on at most `max_visits` nodes not
    /// already in its memo. `Ok(None)` when that limit stops it first: the progress is kept in
    /// `s`, so a later call continues where this one stopped. The walk never descends below a
    /// replaced node or a node the memo already answers.
    pub fn substitute_bounded(
        &mut self,
        roots: &[Expr],
        s: &mut Substitution,
        max_visits: u64,
    ) -> Result<Option<Vec<Expr>>, Error> {
        let ids = self.ids(roots)?;
        s.check_context(self)?;
        let mut visits = 0u64;
        // Resume the walk a previous call over the same roots stopped in.
        let (mut next_root, mut stack) = match s.pending.take() {
            Some(p) if p.roots == ids => (p.next_root, p.stack),
            _ => (0, Vec::new()),
        };
        loop {
            if stack.is_empty() {
                let Some(&root) = ids.get(next_root) else {
                    break;
                };
                next_root += 1;
                if !s.done.contains_key(&root) {
                    stack.push((root, false));
                }
                continue;
            }
            let Some(&(i, expanded)) = stack.last() else {
                break;
            };
            if s.done.contains_key(&i) {
                stack.pop();
                continue;
            }
            if let Some(&t) = s.repl.get(&i) {
                stack.pop();
                s.done.insert(i, t);
                continue;
            }
            let n = self.node(i);
            if !expanded {
                if visits >= max_visits {
                    s.pending = Some(Pending {
                        roots: ids,
                        next_root,
                        stack,
                    });
                    return Ok(None);
                }
                visits += 1;
                if let Some(top) = stack.last_mut() {
                    top.1 = true;
                }
                for c in n.children() {
                    if !s.done.contains_key(&c) {
                        stack.push((c, false));
                    }
                }
                continue;
            }
            stack.pop();
            let mut kids = [n.a, n.b, n.c];
            let mut changed = false;
            for (k, c) in n.children().enumerate() {
                let nc = s.done[&c];
                changed |= nc != c;
                kids[k] = nc;
            }
            let r = if changed { self.rebuild(i, kids)? } else { i };
            s.done.insert(i, r);
        }
        Ok(Some(ids.iter().map(|r| self.handle(s.done[r])).collect()))
    }

    pub(crate) fn substitute_ids(
        &mut self,
        roots: &[u32],
        repl: &IdMap<u32, u32>,
    ) -> Result<Vec<u32>, Error> {
        self.try_substitute_ids(roots, repl, |_, _| false, &mut || Ok(()))
    }

    /// Simultaneous substitution during simplification. Opaque extension calls can be
    /// replaced as a whole, but substitutions in other branches never touch their inputs.
    pub(crate) fn substitute_visible_ids(
        &mut self,
        roots: &[u32],
        repl: &IdMap<u32, u32>,
    ) -> Result<Vec<u32>, Error> {
        self.try_substitute_visible_ids(roots, repl, &mut || Ok(()))
    }

    pub(crate) fn try_substitute_visible_ids<E: From<Error>>(
        &mut self,
        roots: &[u32],
        repl: &IdMap<u32, u32>,
        visit: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Vec<u32>, E> {
        self.try_substitute_ids(roots, repl, Self::is_opaque_call, visit)
    }

    fn try_substitute_ids<E: From<Error>>(
        &mut self,
        roots: &[u32],
        repl: &IdMap<u32, u32>,
        leaf: impl Fn(&Self, u32) -> bool,
        visit: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Vec<u32>, E> {
        if repl.is_empty() {
            return Ok(roots.to_vec());
        }
        let order = self.try_post_order_with_leaves(
            roots,
            |e| repl.contains_key(&e.index()),
            &leaf,
            visit,
        )?;
        // What each node becomes: a replaced node what `repl` says, a node walked what it was
        // rebuilt into (itself where no operand changed), in a leased table. (The walk is of
        // everything below the roots, and a copy of `repl` grown to that was a hash map of
        // the whole expression for every substitution.)
        let mut new = crate::engine::pass::Lease::new(self.len());
        let became = |new: &crate::engine::pass::Lease, c: u32| match new.get(c) {
            Some(r) => r,
            None => repl[&c],
        };
        for i in order {
            visit()?;
            // Even if an argument was rewritten via another path, keep this leaf intact.
            if leaf(self, i) {
                new.insert(i, i);
                continue;
            }
            let n = self.node(i);
            let mut kids = [n.a, n.b, n.c];
            let mut changed = false;
            for (k, c) in n.children().enumerate() {
                let nc = became(&new, c);
                changed |= nc != c;
                kids[k] = nc;
            }
            let r = if changed { self.rebuild(i, kids)? } else { i };
            new.insert(i, r);
        }
        Ok(roots.iter().map(|&r| became(&new, r)).collect())
    }
}

/// A stopped substitution walk: the roots, the next root to start, and the stack.
#[derive(Clone, Debug)]
struct Pending {
    roots: Vec<u32>,
    next_root: usize,
    stack: Vec<(u32, bool)>,
}

/// A substitution applied incrementally by [`Context::substitute_bounded`]: the replacements,
/// and the result of every node rewritten so far. Repeated calls share that work, and a caller
/// can read which new node each old one became (to carry its own metadata along).
#[derive(Clone, Debug, Default)]
pub struct Substitution {
    repl: IdMap<u32, u32>,
    done: IdMap<u32, u32>,
    /// The walk a call stopped in, resumed by the next call over the same roots.
    pending: Option<Pending>,
    /// A handle of the context the substitution belongs to (to reject another context's).
    probe: Option<Expr>,
}

impl Substitution {
    /// An empty substitution.
    pub fn new() -> Self {
        Self::default()
    }

    /// Replaces every occurrence of `from` by `to` (not substituted again). The widths must
    /// match, `from` may be given once, and no node may have been rewritten yet.
    pub fn replace(&mut self, cx: &Context, from: Expr, to: Expr) -> Result<&mut Self, Error> {
        let (f, t) = (cx.id(from)?, cx.id(to)?);
        self.check_context(cx)?;
        let (wf, wt) = (cx.wid(f), cx.wid(t));
        if wf != wt {
            return Err(crate::WidthError::Mismatch {
                left: wf,
                right: wt,
            }
            .into());
        }
        if !self.done.is_empty() {
            return Err(Error::Unsupported(
                "a replacement added after the substitution was applied".into(),
            ));
        }
        if self.repl.insert(f, t).is_some() {
            return Err(Error::DuplicateSubstitution);
        }
        self.probe.get_or_insert(from);
        Ok(self)
    }

    /// What `e` became, if the substitution has reached it.
    pub fn image(&self, cx: &Context, e: Expr) -> Result<Option<Expr>, Error> {
        let i = cx.id(e)?;
        Ok(self.done.get(&i).map(|&r| cx.handle(r)))
    }

    /// Every node reached so far that changed, with what it became, in node order.
    pub fn changed(&self, cx: &Context) -> Vec<(Expr, Expr)> {
        let mut v: Vec<(u32, u32)> = self
            .done
            .iter()
            .filter(|(a, b)| a != b)
            .map(|(&a, &b)| (a, b))
            .collect();
        v.sort_unstable();
        v.into_iter()
            .map(|(a, b)| (cx.handle(a), cx.handle(b)))
            .collect()
    }

    fn check_context(&self, cx: &Context) -> Result<(), Error> {
        if let Some(p) = self.probe {
            cx.id(p)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod plan_tests {
    use super::*;
    use crate::{BinOp, UnOp};

    fn interpreted(cx: &mut Context, roots: &[Expr], env: &(impl Env + ?Sized)) -> Vec<BitVec> {
        let ids = cx.ids(roots).unwrap();
        let mut values = IdMap::default();
        for id in cx.post_order_ids(&ids) {
            let v = cx
                .eval_node(id, |i| values[&i], |k, w| env.value(k, w))
                .unwrap();
            values.insert(id, v);
        }
        ids.iter().map(|i| values[i]).collect()
    }

    #[test]
    fn many_array_bindings_preserve_first_match_and_missing_defaults() -> Result<(), Error> {
        let w = Width::W8;
        let mut cx = Context::new();
        let k = cx.constant_u64(w, 0)?;
        let mut roots = Vec::new();
        let mut model = Vec::new();
        let mut expected = Vec::new();
        let word = |x| BitVec::wrapping_from_u64(w, x);
        for id in 0..96 {
            let key = SymbolKey::U64(id);
            let a = cx.array_symbol(key.clone(), w, w)?;
            roots.push(cx.array_select(a, k)?);
            if id == 23 {
                expected.push(word(0));
            } else {
                model.push((key, ConcreteArray::constant(w, word(id))));
                expected.push(word(id));
            }
        }
        let env: &[(SymbolKey, BitVec)] = &[];
        assert_eq!(cx.eval_with_arrays(&roots, env, &model)?, expected);
        model.insert(
            13,
            (SymbolKey::U64(13), ConcreteArray::constant(w, word(201))),
        );
        expected[13] = word(201);
        assert_eq!(cx.eval_with_arrays(&roots, env, &model)?, expected);
        model.reverse();
        expected[13] = word(13);
        assert_eq!(cx.eval_with_arrays(&roots, env, &model)?, expected);
        Ok(())
    }

    #[test]
    fn pending_writes_match_every_two_bit_table() -> Result<(), Error> {
        let w = Width::new(2)?;
        let keys = [0, 1, 2, 3].map(|i| BitVec::wrapping_from_u64(w, i));
        let bits = [BitVec::from_bool(false), BitVec::from_bool(true)];
        let mut updates = vec![None];
        for k in &keys {
            for v in &bits {
                updates.push(Some((k, v)));
            }
        }
        let mut cases = Vec::new();
        for default in bits {
            for mask in 0..16 {
                let mut a = ConcreteArray::constant(w, default);
                for (i, k) in keys.iter().enumerate() {
                    let v = bits[(mask >> i) & 1];
                    if v != default || i % 2 == 0 {
                        a.entries.insert(*k, v);
                    }
                }
                for &update in &updates {
                    let expected = match update {
                        Some((k, v)) => a.store(*k, *v),
                        None => a.clone(),
                    };
                    cases.push((a.clone(), update, keys.map(|k| expected.get(&k))));
                }
            }
        }
        for (a, left, x) in &cases {
            for (b, right, y) in &cases {
                assert_eq!(a.equal_after(b, left.as_slice(), right.as_slice()), x == y);
            }
        }
        Ok(())
    }

    #[test]
    fn deferred_stores_coalesce_aliases_and_flush_at_capacity() {
        let word = |x| BitVec::wrapping_from_u64(Width::W8, x);
        let mut expected = ConcreteArray::constant(Width::W8, word(0));
        for k in 0..128 {
            expected.set(word(k), word(1));
        }
        let original = ArrayVersion::new(expected.clone());
        let mut branch = original.clone();
        let mut words = IdMap::default();
        for i in 0..(2 * DEFERRED + 2) as u32 {
            // Consecutive pairs alias, and every second write restores
            // the default, masking a non-default entry of the base.
            let k = word(u64::from(i / 2));
            let v = word(if i % 2 == 0 { 2 } else { 0 });
            words.insert(i, k);
            words.insert(100 + i, v);
            branch.store(&words, i, 100 + i);
            expected.set(k, v);
            let shared = i < 2 * DEFERRED as u32;
            assert_eq!(Rc::ptr_eq(&branch.base, &original.base), shared);
            assert_eq!(branch.get(&words, &k), v);
            assert_eq!(original.get(&words, &k), word(1));
            let changes = branch.pending(&words);
            assert!(branch.base.equal_after(&expected, &changes, &[]));
            assert!(!branch.base.equal_after(&original.base, &changes, &[]));
            assert_eq!(branch.clone().finish(&words), expected);
        }
    }

    #[test]
    fn deferred_stores_survive_choices_reads_and_later_writes() -> Result<(), Error> {
        let mut cx = Context::new();
        let w = Width::W8;
        let a = cx.array_symbol("a", w, w)?;
        let i = cx.symbol("i", w)?;
        let j = cx.symbol("j", w)?;
        let cond = cx.symbol("cond", Width::W1)?;
        let zero = cx.constant_u64(w, 0)?;
        let one = cx.constant_u64(w, 1)?;
        let two = cx.constant_u64(w, 2)?;
        let left = cx.array_store(a, i, zero)?;
        let right = cx.array_store(a, j, one)?;
        let choose = cx.array_ite(cond, left, right)?;
        let next = cx.array_store(choose, j, two)?;
        let read = cx.array_select(choose, i)?;
        let compare = cx.array_eq(next, right)?;
        let aliased = cx.array_eq(left, right)?;
        let word = |x| BitVec::wrapping_from_u64(w, x);
        let mut base = ConcreteArray::constant(w, word(0));
        for k in 0..128 {
            base.entries.insert(word(k), word(1));
        }
        let arrays = [(SymbolKey::from("a"), base.clone())];
        for j in [3, 5, 200] {
            for c in [false, true] {
                let env = [
                    (SymbolKey::from("cond"), BitVec::from_bool(c)),
                    (SymbolKey::from("i"), word(3)),
                    (SymbolKey::from("j"), word(j)),
                ];
                let l = base.store(word(3), word(0));
                let r = base.store(word(j), word(1));
                let chosen = if c { &l } else { &r };
                let expected = chosen.store(word(j), word(2));
                assert_eq!(cx.eval_array(choose, &env[..], &arrays)?, *chosen);
                assert_eq!(cx.eval_array(next, &env[..], &arrays)?, expected);
                assert_eq!(
                    cx.eval_with_arrays(&[read, compare, aliased], &env[..], &arrays)?,
                    [
                        chosen.get(&word(3)),
                        BitVec::from_bool(false),
                        BitVec::from_bool(false)
                    ]
                );
            }
        }
        Ok(())
    }

    #[test]
    fn array_schedules_refresh_bindings_and_clear_reused_indices() -> Result<(), Error> {
        let mut cx = Context::new();
        let w = Width::W8;
        let env: &[(SymbolKey, BitVec)] = &[];
        for name in ["x", "z"] {
            let a = cx.array_symbol(name, w, w)?;
            let k = cx.zero(w)?;
            let v = cx.array_select(a, k)?;
            for byte in [5, 8] {
                let value = BitVec::wrapping_from_u64(w, byte);
                let arrays = [(SymbolKey::from(name), ConcreteArray::constant(w, value))];
                assert_eq!(cx.eval_with_arrays(&[v], env, &arrays)?, [value]);
                assert!(cx.eval_plan.as_ref().unwrap().arrays.is_some());
            }
            assert_eq!(cx.eval(&[k], env)?, [BitVec::zero(w)]);
            assert_eq!(cx.eval_with_arrays(&[v], env, &[])?, [BitVec::zero(w)]);
            cx.clear();
            assert!(cx.eval_plan.as_ref().unwrap().arrays.is_none());
        }
        Ok(())
    }

    #[test]
    fn stopped_array_replay_exposes_no_partial_values() -> Result<(), Error> {
        use crate::engine::{Clock, Deadline};
        use core::cell::Cell;
        struct Counter(Cell<u64>);
        impl Clock for Counter {
            fn now_ticks(&self) -> u64 {
                self.0.set(self.0.get() + 1);
                self.0.get()
            }
        }
        let clock = Counter(Cell::new(0));
        let mut cx = Context::new();
        let base = cx.array_symbol("a", Width::W8, Width::W1)?;
        let mut writes = base;
        let v = cx.bool(true)?;
        for i in 0..64 {
            let at = cx.constant_u64(Width::W8, i)?;
            writes = cx.array_store(writes, at, v)?;
        }
        let eq = cx.array_eq(base, writes)?;
        // First pass records last uses. Stop partway through actual stores.
        let deadline = Deadline::new(&clock, 175).with_check_every(1);
        let empty: &[(SymbolKey, BitVec)] = &[];
        assert!(
            cx.eval_with_arrays_until(&[eq], empty, &[], Some(deadline))?
                .is_none()
        );
        assert_eq!(
            cx.eval_with_arrays(&[eq], empty, &[])?,
            [BitVec::from_bool(false)]
        );
        Ok(())
    }

    #[test]
    fn evaluation_plans_agree_with_interpretation_at_width_boundaries() {
        for bits in [1, 7, 8, 31, 63, 64, 65, 127, 128, 129, 512] {
            let w = Width::new(bits).unwrap();
            let mut cx = Context::new();
            let a = cx.symbol("a", w).unwrap();
            let b = cx.symbol("b", w).unwrap();
            let c = cx.symbol("c", Width::W1).unwrap();
            let mut roots = vec![a, cx.select(c, a, b).unwrap()];
            let mut fallback = Vec::new();
            for op in OpCode::ALL {
                if let Some(u) = op.as_un() {
                    if u != UnOp::Bswap || bits % 8 == 0 {
                        roots.push(cx.un(u, a).unwrap());
                    }
                } else if let Some(bin) = op.as_bin() {
                    let e = cx.bin(bin, a, b).unwrap();
                    if bits > 64 && matches!(bin, BinOp::UMulHi | BinOp::SMulHi) {
                        fallback.push(e);
                    } else {
                        roots.push(e);
                    }
                } else if let Some(cmp) = op.as_cmp() {
                    roots.push(cx.cmp(cmp, a, b).unwrap());
                }
            }
            if bits > 1 {
                let half = Width::new(bits / 2).unwrap();
                let low = cx.extract(a, 0, half).unwrap();
                let high = cx
                    .extract(b, bits / 2, Width::new(bits - bits / 2).unwrap())
                    .unwrap();
                roots.extend([
                    low,
                    high,
                    cx.concat(high, low).unwrap(),
                    cx.zext(low, w).unwrap(),
                    cx.sext(low, w).unwrap(),
                ]);
            }
            let wide = cx.zero(Width::W512).unwrap();
            let mut mixed = roots.clone();
            mixed.push(wide);
            let points = [
                BitVec::zero(w),
                BitVec::one(w),
                BitVec::ones(w),
                BitVec::smin(w),
                BitVec::wrapping_from_limbs(w, &[0xaaaa_aaaa_aaaa_aaaa; 8]),
            ];
            for (i, &av) in points.iter().enumerate() {
                for (j, &bv) in points.iter().enumerate() {
                    let env: HashMap<_, _> = [
                        (SymbolKey::from("a"), av),
                        (SymbolKey::from("b"), bv),
                        (SymbolKey::from("c"), BitVec::from_bool((i + j) % 2 == 0)),
                    ]
                    .into_iter()
                    .collect();
                    let want = interpreted(&mut cx, &roots, &env);
                    assert_eq!(cx.eval(&roots, &env).unwrap(), want, "width {bits}");
                    assert_eq!(cx.eval(&roots, &env).unwrap(), want, "warm width {bits}");
                    assert_eq!(cx.eval_plan.as_ref().unwrap().narrow, bits <= 128);
                    let mut mixed_want = want.clone();
                    mixed_want.push(BitVec::zero(Width::W512));
                    assert_eq!(
                        cx.eval(&mixed, &env).unwrap(),
                        mixed_want,
                        "mixed width {bits}"
                    );
                    assert_eq!(
                        cx.eval(&mixed, &env).unwrap(),
                        mixed_want,
                        "warm mixed width {bits}"
                    );
                    if !fallback.is_empty() {
                        let want = interpreted(&mut cx, &fallback, &env);
                        assert_eq!(cx.eval(&fallback, &env).unwrap(), want);
                        assert!(!cx.eval_plan.as_ref().unwrap().narrow);
                    }
                }
            }
        }
    }

    #[test]
    fn evaluation_plans_refresh_inputs_roots_and_context_generations() {
        let mut cx = Context::new();
        let x = cx.symbol("x", Width::W8).unwrap();
        let y = cx.symbol("y", Width::W8).unwrap();
        let sum = cx.add(x, y).unwrap();
        let env = |a, b| {
            FnEnv(move |k: &SymbolKey, w| {
                Some(BitVec::wrapping_from_u64(
                    w,
                    if k == &SymbolKey::from("x") { a } else { b },
                ))
            })
        };
        assert_eq!(
            cx.eval(&[sum, x, sum], &env(2, 3))
                .unwrap()
                .iter()
                .map(BitVec::to_u64)
                .collect::<Vec<_>>(),
            vec![Some(5), Some(2), Some(5)]
        );
        assert_eq!(
            cx.eval(&[sum, x, sum], &env(7, 9)).unwrap()[0].to_u64(),
            Some(16)
        );
        assert!(
            cx.eval(&[sum, x, sum], &FnEnv(|_: &SymbolKey, _| None))
                .is_err()
        );
        assert!(matches!(
            cx.eval(
                &[sum, x, sum],
                &FnEnv(|_: &SymbolKey, _| Some(BitVec::zero(Width::W16)))
            ),
            Err(Error::EnvWidth { .. })
        ));
        assert_eq!(
            cx.eval(&[sum, x, sum], &env(1, 4)).unwrap()[0].to_u64(),
            Some(5)
        );
        assert_eq!(cx.eval(&[y, sum], &env(1, 4)).unwrap()[0].to_u64(), Some(4));
        assert!(cx.eval(&[], &env(1, 4)).unwrap().is_empty());
        cx.clear();
        let x2 = cx.symbol("x", Width::W8).unwrap();
        let y2 = cx.symbol("y", Width::W8).unwrap();
        let product = cx.bin(BinOp::Mul, x2, y2).unwrap();
        assert_eq!(product.index(), sum.index());
        assert!(matches!(cx.eval(&[sum], &env(2, 3)), Err(Error::StaleExpr)));
        assert_eq!(
            cx.eval(&[product], &env(2, 3)).unwrap()[0].to_u64(),
            Some(6)
        );
    }

    #[test]
    fn sparse_evaluation_plans_only_store_reachable_values_and_read_shared_symbols_once() {
        let mut cx = Context::new();
        let x = cx.symbol("x", Width::W64).unwrap();
        let y = cx.symbol("y", Width::W64).unwrap();
        let sum = cx.add(x, y).unwrap();
        for i in 0..10_000 {
            cx.symbol(SymbolKey::U64(i), Width::W512).unwrap();
        }
        let reads = std::cell::RefCell::new(Vec::new());
        let env = FnEnv(|key: &SymbolKey, w| {
            reads.borrow_mut().push(key.clone());
            Some(BitVec::one(w))
        });
        let want_order = cx
            .post_order(&[sum, x, sum])
            .unwrap()
            .into_iter()
            .filter_map(|e| cx.symbol_id(e).unwrap())
            .map(|s| cx.symbol_key(s).unwrap().clone())
            .collect::<Vec<_>>();
        for _ in 0..2 {
            reads.borrow_mut().clear();
            cx.eval(&[sum, x, sum], &env).unwrap();
            assert_eq!(*reads.borrow(), want_order);
            let plan = cx.eval_plan.as_ref().unwrap();
            assert_eq!(plan.instructions.len(), 3);
            assert_eq!(plan.words.len(), 3);
            assert!(plan.values.is_empty());
        }
    }

    #[test]
    fn mixed_evaluation_plans_only_materialize_values_needed_by_fallbacks() {
        let mut cx = Context::new();
        let x = cx.symbol("x", Width::W64).unwrap();
        let one = cx.one(Width::W64).unwrap();
        let mut root = x;
        for _ in 0..1000 {
            root = cx.add(root, one).unwrap();
        }
        let wide = cx.zero(Width::W512).unwrap();
        let reads = std::cell::Cell::new(0);
        let env = FnEnv(|_: &SymbolKey, w| {
            reads.set(reads.get() + 1);
            Some(BitVec::one(w))
        });
        let expected = BitVec::from_u64(Width::W64, 1001).unwrap();
        for _ in 0..2 {
            let values = cx.eval(&[root, wide, root], &env).unwrap();
            assert_eq!(values, [expected, BitVec::zero(Width::W512), expected]);
            let plan = cx.eval_plan.as_ref().unwrap();
            // The independent wide root must not require a BitVec for every narrow node.
            assert_eq!(plan.values.len(), 1);
        }
        assert_eq!(reads.get(), 2);
        assert!(matches!(
            cx.eval(&[root, wide, root], &FnEnv(|_: &SymbolKey, _| None)),
            Err(Error::UnboundSymbol { .. })
        ));
        assert!(matches!(
            cx.eval(
                &[root, wide, root],
                &FnEnv(|_: &SymbolKey, _| Some(BitVec::one(Width::W128)))
            ),
            Err(Error::EnvWidth { .. })
        ));
        assert_eq!(
            cx.eval(&[root, wide, root], &env).unwrap()[0].to_u64(),
            Some(1001)
        );
        assert_eq!(cx.eval(&[root], &env).unwrap()[0].to_u64(), Some(1001));
        assert!(cx.eval_plan.as_ref().unwrap().narrow);
    }

    #[test]
    fn mixed_evaluation_plans_cross_width_and_kernel_boundaries() {
        for bits in [129, 192, 255, 256, 511, 512] {
            let w = Width::new(bits).unwrap();
            let mut cx = Context::new();
            let x = cx.symbol("x", w).unwrap();
            let y = cx.symbol("y", Width::W64).unwrap();
            let lo = cx.extract(x, 0, Width::W64).unwrap();
            let hi = cx.extract(x, bits - 64, Width::W64).unwrap();
            let sum = cx.add(lo, y).unwrap();
            let extended = cx.sext(sum, w).unwrap();
            let wide = cx.add(x, extended).unwrap();
            let predicate = cx.cmp(crate::CmpOpExt::Slt, x, wide).unwrap();
            let selected = cx.select(predicate, sum, hi).unwrap();
            let wide_selected = cx.select(predicate, wide, extended).unwrap();
            let truncated = cx.extract(wide_selected, bits - 64, Width::W64).unwrap();
            let round_trip = cx.add(truncated, selected).unwrap();
            let lhs = cx.concat(hi, lo).unwrap();
            let rhs = cx.sext(sum, Width::W128).unwrap();
            let mut roots = vec![sum, wide, predicate, selected, wide_selected, round_trip];
            for op in [BinOp::UMulHi, BinOp::SMulHi] {
                let product = cx.bin(op, lhs, rhs).unwrap();
                let resumed = cx.add(product, lhs).unwrap();
                roots.extend([product, resumed]);
            }
            let roots2 = roots
                .iter()
                .rev()
                .copied()
                .chain([round_trip, sum])
                .collect::<Vec<_>>();
            for value in [
                BitVec::zero(w),
                BitVec::one(w),
                BitVec::ones(w),
                BitVec::smin(w),
                BitVec::wrapping_from_limbs(w, &[0x0123_4567_89ab_cdef; 8]),
            ] {
                let env = [
                    (SymbolKey::from("x"), value),
                    (
                        SymbolKey::from("y"),
                        BitVec::wrapping_from_u64(Width::W64, value.limbs()[0]),
                    ),
                ];
                for roots in [&roots, &roots, &roots2, &roots2] {
                    let want = interpreted(&mut cx, roots, &env[..]);
                    assert_eq!(cx.eval(roots, &env[..]).unwrap(), want, "width {bits}");
                }
            }
        }
    }

    #[test]
    fn mixed_evaluation_plans_cross_floating_point_boundaries() {
        use crate::fp::{FpCmpOp, FpFormat, FpOp, RoundingMode};
        for format in [FpFormat::F32, FpFormat::F64, FpFormat::F128] {
            let mut cx = Context::new();
            let x = cx.symbol("x", Width::W64).unwrap();
            let y = cx.symbol("y", format.width()).unwrap();
            let one = cx.one(Width::W64).unwrap();
            let incremented = cx.add(x, one).unwrap();
            let f = cx
                .fp(FpOp::FromUInt(RoundingMode::Rne), format, &[incremented])
                .unwrap();
            let fsum = cx
                .fp(FpOp::Add(RoundingMode::Rne), format, &[f, y])
                .unwrap();
            let fma = cx
                .fp(FpOp::Fma(RoundingMode::Rne), format, &[f, y, fsum])
                .unwrap();
            let converted = cx
                .fp(
                    FpOp::Convert {
                        to: FpFormat::F32,
                        rm: RoundingMode::Rne,
                    },
                    format,
                    &[fma],
                )
                .unwrap();
            let raw_bits = cx.extract(converted, 0, Width::W8).unwrap();
            let resumed = cx.add(raw_bits, raw_bits).unwrap();
            let integer = cx
                .fp(FpOp::ToUInt(RoundingMode::Rtz, Width::W64), format, &[fsum])
                .unwrap();
            let predicate = cx.fp_cmp(format, FpCmpOp::Lt, y, f).unwrap();
            let selected = cx.select(predicate, integer, incremented).unwrap();
            let result = cx.add(selected, one).unwrap();
            let roots = [
                incremented,
                fsum,
                fma,
                converted,
                resumed,
                integer,
                predicate,
                result,
            ];
            for fv in [
                format.zero(false),
                format.zero(true),
                format.inf(false),
                format.nan(),
                format.from_uint(
                    RoundingMode::Rne,
                    &BitVec::from_u64(Width::W64, 17).unwrap(),
                ),
            ] {
                let env = [
                    (
                        SymbolKey::from("x"),
                        BitVec::from_u64(Width::W64, 42).unwrap(),
                    ),
                    (SymbolKey::from("y"), fv),
                ];
                let want = interpreted(&mut cx, &roots, &env[..]);
                for _ in 0..2 {
                    assert_eq!(cx.eval(&roots, &env[..]).unwrap(), want, "{format:?}");
                }
            }
        }
    }

    #[test]
    fn mixed_evaluation_plans_cross_extension_boundaries() {
        use crate::ext::{ExtOp, ExtSig, Registry};
        struct WidePair;
        impl ExtOp for WidePair {
            fn name(&self) -> &str {
                "test.widepair"
            }
            fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
                match args {
                    [w] => Ok(ExtSig::new(&[("wide", Width::W512), ("inverted", *w)])),
                    _ => Err("one argument".into()),
                }
            }
            fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
                out[0] = args[0].zext(Width::W512).unwrap();
                out[1] = BitVec::apply_un(UnOp::Not, &args[0]).unwrap();
            }
        }
        let registry = std::sync::Arc::new(Registry::builder().register(WidePair).unwrap().build());
        let op = registry.id("test.widepair").unwrap();
        let mut cx = Context::with_registry(crate::ContextConfig::default(), registry);
        let x = cx.symbol("x", Width::W64).unwrap();
        let one = cx.one(Width::W64).unwrap();
        let incremented = cx.add(x, one).unwrap();
        let outputs = cx.ext(op, &[incremented]).unwrap();
        let low = cx.extract(outputs[0], 0, Width::W64).unwrap();
        let sum = cx.add(low, outputs[1]).unwrap();
        let again = cx.ext(op, &[sum]).unwrap();
        let roots = [incremented, outputs[0], outputs[1], sum, again[0], again[1]];
        for value in [0, 1, u64::MAX, 0x0123_4567_89ab_cdef] {
            let env = [(
                SymbolKey::from("x"),
                BitVec::from_u64(Width::W64, value).unwrap(),
            )];
            let want = interpreted(&mut cx, &roots, &env[..]);
            for _ in 0..2 {
                assert_eq!(cx.eval(&roots, &env[..]).unwrap(), want);
            }
        }
    }
}
