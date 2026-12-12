//! The bitwise pass: a pure bitwise function (`& | ^ ~`, with `0` and all-ones) of at most
//! three atoms is determined by its 8-entry truth table, and is replaced by a minimum-size
//! expression for that table when that is smaller.
//!
//! Bitwise functions act on each bit position independently, so the truth table over single
//! bits (W = 1) determines the function at every width: the table is exact, not an
//! approximation. The minimum forms are found once by a breadth-first search over expression
//! sizes (an immutable cache, computed on first use) and verified exhaustively by the tests.
//!
//! *Constants.* A function of at most three atoms and some constants (masks, `(y & C) ^ C`) is,
//! on each class of bit positions where every constant is 0 or all-ones, a function of the
//! atoms alone: one truth table per class. Bit positions are independent, so the tables
//! determine the function exactly. When the classes take at most two tables, `t` on the bits of
//! a mask `M` and `u` elsewhere, it is written as the cheapest of `f_t & M` (`u` zero),
//! `f_t | ~M` (`u` all-ones), `f_u ^ M` (`t` the complement of `u`) and `f_u ^ (f_{t^u} & M)`,
//! with `f` the minimum forms (and the same with the roles swapped). The compares pass decides
//! `a == b` by the same tables: equal tables in every class, or complementary ones in some.
//!
//! *Wider regions.* Above three atoms a region is an atom of the regions over it, which can
//! hide that a function depends on few of the atoms below: a node one of whose atoms is such a
//! region is read again over up to six atoms (a 64-entry table, one `u64`), through every
//! region of at most six, and when its table depends on three atoms or fewer it is written as
//! their minimum form. So masking that cancels over more atoms comes apart:
//! `((a ^ m) & (b ^ n)) ^ ((a ^ m) & n) ^ (m & (b ^ n)) ^ (m & n)` is `a & b`. Constants are
//! atoms there, so a node of more than three atoms is read by classes first.
//!
//! *Chains.* A chain of `&` or of `|` over three operands or more is written with its operands
//! in the context's order, each once ([`sort_chain`](super::sort_chain)): one node however it
//! was parenthesized and ordered, also over more atoms than a table reads, so
//! `(a & b & … & g) ^ (g & … & b & a)` is 0. An operand beside its complement decides the chain.

use std::sync::OnceLock;

use super::{Fin, PassKind, Runner, Step, Stop, finish, worth_building};
use crate::BitVec;
use crate::engine::budget::Counter;
use crate::expr::{Context, OpCode};
use crate::ops::{BinOp, UnOp};

/// The truth tables of the three atoms: bit `i` is the atom's value in combination `i`, where
/// atom `k` is 1 exactly when bit `k` of `i` is.
const VARS: [u8; 3] = [0xAA, 0xCC, 0xF0];

/// The most atoms of a wide description: its table has 2^6 entries, one `u64`.
const WIDE: usize = 6;

/// The truth tables of six atoms, as [`VARS`] for three.
const WIDE_VARS: [u64; WIDE] = [
    0xAAAA_AAAA_AAAA_AAAA,
    0xCCCC_CCCC_CCCC_CCCC,
    0xF0F0_F0F0_F0F0_F0F0,
    0xFF00_FF00_FF00_FF00,
    0xFFFF_0000_FFFF_0000,
    0xFFFF_FFFF_0000_0000,
];

/// A node of a minimum-form template.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(crate) enum T {
    Var(u8),
    Zero,
    Ones,
    Not(u16),
    Bin(BinOp, u16, u16),
}

/// For every truth table: a template (nodes in post-order; the last is the root) and its size
/// in operators.
pub(crate) struct MinForms {
    pub(crate) forms: Vec<(Vec<T>, u8)>,
    /// Per truth table, more templates of the same size, for renderings that share subterms
    /// with others: the first [`ALTERNATIVES`] found, then as many again each with a subterm
    /// (by table) the ones before lack.
    #[cfg_attr(not(feature = "mba"), allow(dead_code))]
    pub(crate) alts: Vec<Vec<Vec<T>>>,
}

/// The most other templates of minimum size kept per truth table in order found (and again as
/// many for new subterms).
pub(crate) const ALTERNATIVES: usize = 8;

/// The minimum forms, computed on first use.
pub(crate) fn min_forms() -> &'static MinForms {
    static FORMS: OnceLock<MinForms> = OnceLock::new();
    FORMS.get_or_init(search)
}

/// Breadth-first search over expression sizes: every function of size `c` is `~f` with
/// `size(f) = c - 1`, or `f op g` with `size(f) + size(g) = c - 1`. Ties keep the first found
/// (a fixed enumeration order), so the table is deterministic.
fn search() -> MinForms {
    // best[tt] = (template, size)
    let mut best: Vec<Option<(Vec<T>, u8)>> = vec![None; 256];
    let mut alts: Vec<Vec<Vec<T>>> = vec![Vec::new(); 256];
    // Per table, the subterm tables of its form and alternatives.
    let mut covered: Vec<Vec<u8>> = vec![Vec::new(); 256];
    best[0x00] = Some((vec![T::Zero], 0));
    best[0xFF] = Some((vec![T::Ones], 0));
    for (k, &v) in VARS.iter().enumerate() {
        best[v as usize] = Some((vec![T::Var(k as u8)], 0));
    }
    let concat = |a: &[T], b: &[T], op: BinOp| -> Vec<T> {
        let off = a.len() as u16;
        let mut out = a.to_vec();
        out.extend(b.iter().map(|t| match *t {
            T::Not(x) => T::Not(x + off),
            T::Bin(o, x, y) => T::Bin(o, x + off, y + off),
            other => other,
        }));
        out.push(T::Bin(op, off - 1, out.len() as u16 - 1));
        out
    };
    let mut size = 1u8;
    while best.iter().any(Option::is_none) {
        let mut found: Vec<(usize, Vec<T>)> = Vec::new();
        for f in 0..256usize {
            let Some((tf, sf)) = &best[f] else { continue };
            if *sf + 1 == size {
                let mut t = tf.clone();
                t.push(T::Not(t.len() as u16 - 1));
                found.push((!(f as u8) as usize, t));
            }
            for (g, bg) in best.iter().enumerate().skip(f) {
                let Some((tg, sg)) = bg else { continue };
                if sf + sg + 1 != size {
                    continue;
                }
                for (op, v) in [(BinOp::And, f & g), (BinOp::Or, f | g), (BinOp::Xor, f ^ g)] {
                    found.push((v, concat(tf, tg, op)));
                }
            }
        }
        // For the tables first reached at this size, also the combinations of the operands'
        // other forms (after the forms' own, which decide the form): `(x & y) | ~(y ^ z)` from
        // `~(y ^ z)`, the other form of `~z ^ y`.
        let fresh: Vec<bool> = best.iter().map(Option::is_none).collect();
        let all = |f: usize| -> Vec<&Vec<T>> {
            best[f]
                .iter()
                .map(|(t, _)| t)
                .chain(alts[f].iter())
                .collect()
        };
        let mut more: Vec<(usize, Vec<T>)> = Vec::new();
        for f in 0..256usize {
            let Some((_, sf)) = &best[f] else { continue };
            if *sf + 1 == size && fresh[usize::from(!(f as u8))] {
                for tf in all(f).into_iter().skip(1) {
                    let mut t = tf.clone();
                    t.push(T::Not(t.len() as u16 - 1));
                    more.push((usize::from(!(f as u8)), t));
                }
            }
            for (g, bg) in best.iter().enumerate().skip(f) {
                let Some((_, sg)) = bg else { continue };
                if sf + sg + 1 != size {
                    continue;
                }
                for (op, v) in [(BinOp::And, f & g), (BinOp::Or, f | g), (BinOp::Xor, f ^ g)] {
                    if !fresh[v] {
                        continue;
                    }
                    for (i, tf) in all(f).into_iter().enumerate() {
                        for (j, tg) in all(g).into_iter().enumerate() {
                            if i > 0 || j > 0 {
                                more.push((v, concat(tf, tg, op)));
                            }
                        }
                    }
                }
            }
        }
        found.extend(more);
        // The first template found at a table's size is its form; others of that size are
        // kept as alternatives, the first few found and then those with a subterm (by table) the
        // ones kept so far lack (the forms of the level before stay as they are).
        for (v, t) in found {
            if best[v].is_none() {
                covered[v] = subtables(&t);
                best[v] = Some((t, size));
            } else if fresh[v] && alts[v].len() < 2 * ALTERNATIVES && !alts[v].contains(&t) {
                let subs = subtables(&t);
                let new = subs.iter().any(|s| !covered[v].contains(s));
                if alts[v].len() < ALTERNATIVES && best[v].as_ref().is_some_and(|(b, _)| *b != t)
                    || new
                {
                    covered[v].extend(subs);
                    alts[v].push(t);
                }
            }
        }
        size += 1;
    }
    MinForms {
        forms: best
            .into_iter()
            .map(|b| b.unwrap_or((vec![T::Zero], 0)))
            .collect(),
        alts,
    }
}

/// The truth tables of a template's operators but its root.
pub(crate) fn subtables(t: &[T]) -> Vec<u8> {
    let mut vals: Vec<u8> = Vec::with_capacity(t.len());
    for n in t {
        vals.push(match *n {
            T::Var(k) => VARS[usize::from(k)],
            T::Zero => 0,
            T::Ones => 0xFF,
            T::Not(a) => !vals[usize::from(a)],
            T::Bin(op, a, b) => {
                let (x, y) = (vals[usize::from(a)], vals[usize::from(b)]);
                match op {
                    BinOp::And => x & y,
                    BinOp::Or => x | y,
                    _ => x ^ y,
                }
            }
        });
    }
    let mut out: Vec<u8> = t
        .iter()
        .zip(&vals)
        .take(t.len().saturating_sub(1))
        .filter(|(n, _)| matches!(n, T::Not(_) | T::Bin(..)))
        .map(|(_, &v)| v)
        .collect();
    out.sort_unstable();
    out.dedup();
    out
}

/// A node's bitwise description: its atoms (sorted by index, at most three) and its truth
/// table over them; `None` for a node with more than three atoms.
pub(crate) type Info = Option<(Vec<u32>, u8)>;

/// A node's description over at most [`WIDE`] atoms, read through every bitwise region of at
/// most that many: its atoms (sorted by index) and its table over them, entries past the atoms
/// repeating (over three atoms or fewer, its first eight entries are a table as [`Info`] has).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Wide {
    atoms: [u32; WIDE],
    len: u8,
    tt: u64,
}

impl Wide {
    fn atoms(&self) -> &[u32] {
        &self.atoms[..usize::from(self.len)]
    }
}

/// Drops the atoms `tt` does not depend on.
fn prune(atoms: Vec<u32>, tt: u8) -> (Vec<u32>, u8) {
    let mut keep: Vec<u32> = Vec::new();
    for (k, &a) in atoms.iter().enumerate() {
        let flip = |i: usize| (tt >> (i ^ (1 << k))) & 1 != (tt >> i) & 1;
        if (0..8).any(flip) {
            keep.push(a);
        }
    }
    let tt = remap_down(tt, &atoms, &keep);
    (keep, tt)
}

/// Re-expresses `tt` over `from` as a table over `to`, a subset the function depends on only.
fn remap_down(tt: u8, from: &[u32], to: &[u32]) -> u8 {
    let mut out = 0u8;
    for i in 0..8usize {
        // Place combination `i` of `to` into `from`, with the dropped atoms at 0.
        let mut j = 0usize;
        for (k, a) in to.iter().enumerate() {
            let p = from.iter().position(|b| b == a).unwrap_or(0);
            j |= ((i >> k) & 1) << p;
        }
        out |= ((tt >> j) & 1) << i;
    }
    // Entries for combinations beyond the atoms repeat the pattern (the table is over three
    // variables, unused ones included).
    out
}

/// Re-expresses truth table `tt` over atoms `from` as a table over `to` (a superset).
fn remap(tt: u8, from: &[u32], to: &[u32]) -> u8 {
    let pos: Vec<usize> = from
        .iter()
        .map(|a| to.iter().position(|b| b == a).unwrap_or(0))
        .collect();
    let mut out = 0u8;
    for i in 0..8usize {
        let mut j = 0usize;
        for (k, &p) in pos.iter().enumerate() {
            j |= ((i >> p) & 1) << k;
        }
        out |= ((tt >> j) & 1) << i;
    }
    out
}

fn bitwise_op(op: OpCode) -> bool {
    matches!(op, OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Not)
}

/// Maps a 1-bit comparison leaf to a live canonical counterpart `(id, inverted)` in the current
/// active DAG (`Ne(a, b) -> !Eq(a, b)`, `Ule(a, b) -> !Ult(b, a)`, `Sle(a, b) -> !Slt(b, a)`),
/// never consulting dead arena nodes or raw node-index ordering.
fn canonical_cmp_leaf(r: &Runner<'_, '_>, cx: &Context, i: u32) -> (u32, bool) {
    if super::alone(r) || !r.life.uses_on {
        return (i, false);
    }
    let n = cx.node(i);
    if n.width != 1 {
        return (i, false);
    }
    let is_live = |id: u32| -> bool {
        !r.life.dead.contains(id)
            && (r.life.live.uses(id).is_some_and(|u| u > 0) || r.life.live_roots.contains(&id))
    };
    match n.op {
        OpCode::Ne => {
            if let Some(eq) = cx
                .find(&crate::expr::Node::new(OpCode::Eq, 1, n.a, n.b, 0))
                .or_else(|| cx.find(&crate::expr::Node::new(OpCode::Eq, 1, n.b, n.a, 0)))
                .filter(|&id| is_live(id))
            {
                return (eq, true);
            }
            (i, false)
        }
        OpCode::Ule => {
            if let Some(lt) = cx
                .find(&crate::expr::Node::new(OpCode::Ult, 1, n.b, n.a, 0))
                .filter(|&id| is_live(id))
            {
                return (lt, true);
            }
            (i, false)
        }
        OpCode::Sle => {
            if let Some(lt) = cx
                .find(&crate::expr::Node::new(OpCode::Slt, 1, n.b, n.a, 0))
                .filter(|&id| is_live(id))
            {
                return (lt, true);
            }
            (i, false)
        }
        _ => (i, false),
    }
}

/// The description of `root`, computing (iteratively) and caching those below it.
fn info_of(r: &mut Runner<'_, '_>, cx: &Context, root: u32) -> Result<Info, Stop> {
    if !super::alone(r) {
        super::refresh_uses(r, cx)?;
    }
    let mut stack: Vec<(u32, bool)> = vec![(root, false)];
    while let Some((i, expanded)) = stack.pop() {
        if r.bitwise.info.contains_key(&i) {
            continue;
        }
        let node = cx.node(i);
        let leaf = |r: &Runner<'_, '_>, i: u32| -> Info {
            match cx.const_val(i) {
                Some(v) if v.is_zero() => Some((Vec::new(), 0x00)),
                Some(v) if v.is_ones() => Some((Vec::new(), 0xFF)),
                _ => {
                    let (canon, inv) = canonical_cmp_leaf(r, cx, i);
                    Some((vec![canon], if inv { !VARS[0] } else { VARS[0] }))
                }
            }
        };
        if !bitwise_op(node.op) {
            let l = leaf(r, i);
            r.bitwise.info.insert(i, l);
            continue;
        }
        if !expanded {
            stack.push((i, true));
            for c in node.children() {
                if !r.bitwise.info.contains_key(&c) {
                    stack.push((c, false));
                }
            }
            continue;
        }
        r.meter.charge(Counter::PassWork, 1)?;
        let kids: Vec<Info> = node
            .children()
            .map(|c| r.bitwise.info[&c].clone())
            .collect();
        let info = if kids.iter().any(Option::is_none) {
            None
        } else {
            let mut atoms: Vec<u32> = kids
                .iter()
                .flat_map(|k| k.as_ref().map_or(Vec::new(), |k| k.0.clone()))
                .collect();
            atoms.sort_unstable();
            atoms.dedup();
            if atoms.len() > 3 {
                None
            } else {
                let t: Vec<u8> = kids
                    .iter()
                    .map(|k| {
                        let (a, tt) = k.as_ref().map_or((&[][..], 0), |k| (&k.0[..], k.1));
                        remap(tt, a, &atoms)
                    })
                    .collect();
                let tt = match node.op {
                    OpCode::Not => !t[0],
                    OpCode::And => t[0] & t[1],
                    OpCode::Or => t[0] | t[1],
                    _ => t[0] ^ t[1],
                };
                Some(prune(atoms, tt))
            }
        };
        let info = if info.is_none() {
            r.stats.passes.entry("bitwise").or_default().atomized += 1;
            leaf(r, i)
        } else {
            info
        };
        r.bitwise.info.insert(i, info);
    }
    Ok(r.bitwise.info[&root].clone())
}

/// Table `tt` with its variables `a < b` exchanged (a delta swap of the entries that differ).
fn swap_vars(tt: u64, a: usize, b: usize) -> u64 {
    let d = (1u32 << b) - (1u32 << a);
    // Each entry with `a` set and `b` clear, and its partner `d` above.
    let t = ((tt >> d) ^ tt) & WIDE_VARS[a] & !WIDE_VARS[b];
    tt ^ t ^ (t << d)
}

/// Re-expresses wide table `tt` over atoms `from` as a table over `to` (a superset; both sorted
/// by index): each atom's variable moves up to its place in `to`, the highest first, onto a
/// variable the table does not read.
fn remap_wide(tt: u64, from: &[u32], to: &[u32]) -> u64 {
    let mut tt = tt;
    let mut p = to.len();
    for (k, a) in from.iter().enumerate().rev() {
        while to[p - 1] != *a {
            p -= 1;
        }
        p -= 1;
        if p > k {
            tt = swap_vars(tt, k, p);
        }
    }
    tt
}

/// Drops the atoms of `atoms` (sorted by index) that table `tt` does not depend on: each kept
/// atom's variable moves down to its place among them, the lowest first.
fn prune_wide(atoms: &[u32], tt: u64) -> Wide {
    let mut out = Wide {
        atoms: [0; WIDE],
        len: 0,
        tt,
    };
    for (k, &a) in atoms.iter().enumerate() {
        // The table with atom `k` flipped.
        let (v, s) = (WIDE_VARS[k], 1u32 << k);
        if (tt & v) >> s | (tt & !v) << s == tt {
            continue;
        }
        let m = usize::from(out.len);
        if m < k {
            out.tt = swap_vars(out.tt, m, k);
        }
        out.atoms[m] = a;
        out.len += 1;
    }
    out
}

/// The wide description of node `i` as an atom (or a constant).
fn wide_leaf(r: &Runner<'_, '_>, cx: &Context, i: u32) -> Wide {
    let mut w = Wide {
        atoms: [0; WIDE],
        len: 0,
        tt: 0,
    };
    match cx.const_val(i) {
        Some(v) if v.is_zero() => {}
        Some(v) if v.is_ones() => w.tt = u64::MAX,
        _ => {
            let (canon, inv) = canonical_cmp_leaf(r, cx, i);
            (w.atoms[0], w.len, w.tt) = (canon, 1, if inv { !WIDE_VARS[0] } else { WIDE_VARS[0] });
        }
    }
    w
}

/// The wide description of bitwise node `i` from its operands' (`b` is `a` for `~`); over more
/// than [`WIDE`] atoms, `i` is an atom.
fn wide_op(r: &Runner<'_, '_>, cx: &Context, i: u32, a: Wide, b: Wide) -> Wide {
    // The operands' atoms merged, in index order.
    let mut atoms = [0u32; 2 * WIDE];
    let (mut n, mut x, mut y) = (0, a.atoms().iter().peekable(), b.atoms().iter().peekable());
    while let Some(&next) = match (x.peek(), y.peek()) {
        (Some(&&p), Some(&&q)) if p == q => {
            y.next();
            x.next()
        }
        (Some(&&p), Some(&&q)) if q < p => y.next(),
        (Some(_), _) => x.next(),
        (None, _) => y.next(),
    } {
        atoms[n] = next;
        n += 1;
    }
    if n > WIDE {
        return wide_leaf(r, cx, i);
    }
    let atoms = &atoms[..n];
    let (ta, tb) = (
        remap_wide(a.tt, a.atoms(), atoms),
        remap_wide(b.tt, b.atoms(), atoms),
    );
    let tt = match cx.node(i).op {
        OpCode::Not => !ta,
        OpCode::And => ta & tb,
        OpCode::Or => ta | tb,
        _ => ta ^ tb,
    };
    prune_wide(atoms, tt)
}

fn wide_select(r: &Runner<'_, '_>, cx: &Context, i: u32, c: Wide, t: Wide, f: Wide) -> Wide {
    let mut atoms = [0u32; 3 * WIDE];
    let mut vec_atoms = Vec::with_capacity(c.atoms().len() + t.atoms().len() + f.atoms().len());
    vec_atoms.extend_from_slice(c.atoms());
    vec_atoms.extend_from_slice(t.atoms());
    vec_atoms.extend_from_slice(f.atoms());
    vec_atoms.sort_unstable();
    vec_atoms.dedup();
    if vec_atoms.len() > WIDE {
        return wide_leaf(r, cx, i);
    }
    atoms[..vec_atoms.len()].copy_from_slice(&vec_atoms);
    let atoms = &atoms[..vec_atoms.len()];
    let tc = remap_wide(c.tt, c.atoms(), atoms);
    let tt = remap_wide(t.tt, t.atoms(), atoms);
    let tf = remap_wide(f.tt, f.atoms(), atoms);
    prune_wide(atoms, (tc & tt) | (!tc & tf))
}

fn wide_region_op(cx: &Context, i: u32) -> bool {
    let n = cx.node(i);
    bitwise_op(n.op) || (n.op == OpCode::Select && n.width == 1)
}

/// The wide description of `i` if it needs no computing: cached, an atom, or the three-atom
/// reading's where that reads no region of more than three atoms (the same atoms and function,
/// its table repeated).
fn known_wide(r: &Runner<'_, '_>, cx: &Context, i: u32) -> Option<Wide> {
    if !wide_region_op(cx, i) {
        return Some(wide_leaf(r, cx, i));
    }
    if let Some(&w) = r.bitwise.wide.get(&i) {
        return Some(w);
    }
    match r.bitwise.info.get(&i) {
        Some(Some((atoms, tt)))
            if atoms[..] != [i] && atoms.iter().all(|&a| !wide_region_op(cx, a)) =>
        {
            let mut w = Wide {
                atoms: [0; WIDE],
                len: atoms.len() as u8,
                tt: u64::from(*tt) * 0x0101_0101_0101_0101,
            };
            w.atoms[..atoms.len()].copy_from_slice(atoms);
            Some(w)
        }
        _ => None,
    }
}

/// The wide description of `root`, computing (iteratively) and caching those below it that
/// [`known_wide`] does not give.
fn wide_of(r: &mut Runner<'_, '_>, cx: &Context, root: u32) -> Result<Wide, Stop> {
    if !super::alone(r) {
        super::refresh_uses(r, cx)?;
    }
    if let Some(w) = known_wide(r, cx, root) {
        return Ok(w);
    }
    let mut stack: Vec<(u32, bool)> = vec![(root, false)];
    while let Some((i, expanded)) = stack.pop() {
        if r.bitwise.wide.contains_key(&i) {
            continue;
        }
        let node = cx.node(i);
        if !expanded {
            stack.push((i, true));
            for c in node.children() {
                if known_wide(r, cx, c).is_none() {
                    stack.push((c, false));
                }
            }
            continue;
        }
        r.meter.charge(Counter::PassWork, 1)?;
        let known = |r: &Runner<'_, '_>, c: u32| known_wide(r, cx, c).expect("operands come first");
        let w = if node.op == OpCode::Select {
            let (ca, cb, cc) = (known(r, node.a), known(r, node.b), known(r, node.c));
            wide_select(r, cx, i, ca, cb, cc)
        } else {
            let a = known(r, node.a);
            let b = if node.op == OpCode::Not {
                a
            } else {
                known(r, node.b)
            };
            wide_op(r, cx, i, a, b)
        };
        r.bitwise.wide.insert(i, w);
    }
    Ok(r.bitwise.wide[&root])
}

/// Builds the minimum form of `tt` over `atoms` (in the order the table's variables use).
pub(super) fn emit(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    tt: u8,
    atoms: &[u32],
) -> Result<u32, Stop> {
    let (tmpl, _) = &min_forms().forms[tt as usize];
    let w = cx.width_of(atoms.first().copied().unwrap_or(0));
    let mut built: Vec<u32> = Vec::with_capacity(tmpl.len());
    for t in tmpl {
        r.meter.charge(Counter::PassWork, 1)?;
        let id = match *t {
            T::Var(k) => atoms[k as usize],
            T::Zero => r.build(cx, |cx| cx.mk_const(&crate::BitVec::zero(w)))?,
            T::Ones => r.build(cx, |cx| cx.mk_const(&crate::BitVec::ones(w)))?,
            T::Not(a) => {
                let a = built[a as usize];
                r.build(cx, |cx| cx.c_un(UnOp::Not, a))?
            }
            T::Bin(op, a, b) => {
                let (a, b) = (built[a as usize], built[b as usize]);
                r.build(cx, |cx| cx.c_bin(op, a, b))?
            }
        };
        built.push(id);
    }
    r.meter.check()?;
    Ok(*built.last().unwrap_or(&atoms[0]))
}

/// The most distinct constants (other than 0 and all-ones) a masked description splits on.
const MAX_MASKS: usize = 3;

/// The most nodes a masked description walks.
const MAX_MASKED_REGION: usize = 32;

/// Bitwise functions of at most three atoms and some constants (see the module notes): the atoms
/// (sorted by index), and per class of bit positions with one table for each root, the class's
/// positions (classes with equal tables merged) and the tables.
pub(crate) struct Masked {
    atoms: Vec<u32>,
    consts: Vec<u32>,
    classes: Vec<(BitVec, Vec<u8>)>,
    /// The region's operators.
    ops: u32,
    /// Finality of any known-bit facts read on the atoms.
    fin: Fin,
    /// Whether any atom's known bits folded a class.
    used_known: bool,
    /// Known bits of each atom in `atoms` order (populated when `use_known` is set).
    atom_known: [Option<(crate::facts::KnownBits, Fin)>; 3],
}

impl Masked {
    /// The atoms, and each class of bit positions with the first root's table there.
    pub(crate) fn atoms_classes(&self) -> (&[u32], impl Iterator<Item = (&BitVec, u8)>) {
        (&self.atoms, self.classes.iter().map(|(m, t)| (m, t[0])))
    }
}

/// The masked description of `roots` (of one width), if their bitwise region below has at most
/// three atoms and [`MAX_MASKS`] constants.
pub(in crate::engine) fn masked(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    roots: &[u32],
) -> Result<Option<Masked>, Stop> {
    masked_with(r, cx, roots, false)
}

fn masked_with(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    roots: &[u32],
    use_known: bool,
) -> Result<Option<Masked>, Stop> {
    /// A region node: an atom (its index), a constant (its index), or an operator over slots.
    #[derive(Clone, Copy)]
    enum Slot {
        Atom(usize),
        Const(usize),
        Op(OpCode, usize, usize),
    }
    // The region in post-order (a node's slot after its operands'), at most
    // `MAX_MASKED_REGION` nodes: small enough to search.
    // Fixed buffers: a region visits at most `MAX_MASKED_REGION` nodes, each pushing itself
    // and at most two operands.
    let mut ids = [0u32; MAX_MASKED_REGION];
    let mut slots = [Slot::Atom(0); MAX_MASKED_REGION];
    let mut len = 0usize;
    let (mut atoms, mut consts) = (Vec::with_capacity(3), Vec::with_capacity(2));
    let slot_of = |ids: &[u32], i: u32| ids.iter().position(|&j| j == i);
    let mut stack = [(0u32, false); 3 * MAX_MASKED_REGION + 2];
    let mut top = 0usize;
    for &n in roots.iter().rev() {
        stack[top] = (n, false);
        top += 1;
    }
    let mut visits = 0usize;
    let beyond = loop {
        if top == 0 {
            break false;
        }
        top -= 1;
        let (i, expanded) = stack[top];
        if slot_of(&ids[..len], i).is_some() {
            continue;
        }
        let node = cx.node(i);
        if expanded {
            let a = slot_of(&ids[..len], node.a).unwrap_or(0);
            let b = if node.op == OpCode::Not {
                a
            } else {
                slot_of(&ids[..len], node.b).unwrap_or(0)
            };
            ids[len] = i;
            slots[len] = Slot::Op(node.op, a, b);
            len += 1;
            continue;
        }
        visits += 1;
        if visits > MAX_MASKED_REGION || r.bitwise.beyond.contains_key(&i) {
            break true;
        }
        if !bitwise_op(node.op) {
            let slot = if cx.const_val(i).is_some() {
                consts.push(i);
                Slot::Const(consts.len() - 1)
            } else {
                atoms.push(i);
                Slot::Atom(atoms.len() - 1)
            };
            if atoms.len() > 3 || consts.len() > MAX_MASKS + 2 {
                break true;
            }
            ids[len] = i;
            slots[len] = slot;
            len += 1;
            continue;
        }
        stack[top] = (i, true);
        top += 1;
        for c in node.children() {
            if slot_of(&ids[..len], c).is_none() {
                stack[top] = (c, false);
                top += 1;
            }
        }
    };
    let (ids, slots) = (&ids[..len], &slots[..len]);
    if beyond {
        // So are the regions above a lone root (they contain its region).
        if let [n] = roots {
            r.bitwise.beyond.insert(*n, ());
        }
        r.meter.charge(Counter::PassWork, visits as u64)?;
        return Ok(None);
    }
    r.meter.charge(Counter::PassWork, visits as u64)?;
    // Atoms in index order: the tables' variables.
    let mut by_index: Vec<usize> = (0..atoms.len()).collect();
    by_index.sort_unstable_by_key(|&k| atoms[k]);
    let mut var = [0u8; 3];
    for (v, &k) in by_index.iter().enumerate() {
        var[k] = VARS[v];
    }
    let w = cx.width_of(roots[0]);
    let values: Vec<BitVec> = consts
        .iter()
        .map(|&c| cx.const_val(c).unwrap_or(BitVec::zero(w)))
        .collect();
    // The constants that split: neither 0 nor all-ones.
    let mut splits: Vec<BitVec> = Vec::new();
    for v in &values {
        if !v.is_zero() && !v.is_ones() && !splits.contains(v) {
            splits.push(*v);
        }
    }
    if splits.len() > MAX_MASKS {
        if let [n] = roots {
            r.bitwise.beyond.insert(*n, ());
        }
        return Ok(None);
    }
    let mut atom_known: [Option<(crate::facts::KnownBits, Fin)>; 3] = [None, None, None];
    if use_known {
        for (k, &a) in atoms.iter().enumerate() {
            if r.assumptions.is_none() && cx.node(a).op == OpCode::Sym {
                continue;
            }
            let (kb, f) = super::known(r, cx, a)?;
            if let Some(kb) = kb
                && !kb.known().is_zero()
            {
                atom_known[k] = Some((kb, f));
            }
        }
    }
    let mut sorted_known: [Option<(crate::facts::KnownBits, Fin)>; 3] = [None, None, None];
    for (v, &k) in by_index.iter().enumerate() {
        sorted_known[v] = atom_known[k];
    }
    atoms.sort_unstable();
    // Without constant masks, split on partial known-bit masks of up to two atoms so
    // disjoint-bit combinations (e.g. `(x >>u 5) | (y << 3)`) can still collapse.
    if use_known && splits.is_empty() {
        for (kb, _) in atom_known.iter().flatten() {
            let m = kb.known();
            if !m.is_zero() && !m.is_ones() && !splits.contains(&m) {
                splits.push(m);
                if splits.len() == 2 {
                    break;
                }
            }
        }
    }
    let mut fin = Fin::FINAL;
    let mut used_known = false;
    let mut classes: Vec<(BitVec, Vec<u8>)> = Vec::new();
    let mut vals: Vec<u8> = vec![0; slots.len()];
    for pattern in 0..1usize << splits.len() {
        // The class's positions: each splitting constant set (or clear) as the pattern says.
        let mut mask = BitVec::ones(w);
        for (k, v) in splits.iter().enumerate() {
            let v = if pattern >> k & 1 == 1 {
                *v
            } else {
                BitVec::un_unchecked(UnOp::Not, v)
            };
            mask = BitVec::bin_unchecked(BinOp::And, &mask, &v);
        }
        if mask.is_zero() {
            continue;
        }
        r.meter
            .charge(Counter::PassWork, slots.len() as u64 / 4 + 1)?;
        // Every slot's table in this class (a constant is all-ones on a class exactly when its
        // bits there are set: the class lies within it or outside it). An atom whose known
        // bits fix every position of this class folds to 0x00 or 0xFF here.
        for (k, slot) in slots.iter().enumerate() {
            vals[k] = match *slot {
                Slot::Atom(a) => match &atom_known[a] {
                    Some((kb, f))
                        if BitVec::bin_unchecked(BinOp::And, &kb.known_zero(), &mask) == mask =>
                    {
                        fin = fin.and(*f);
                        used_known = true;
                        0x00
                    }
                    Some((kb, f))
                        if BitVec::bin_unchecked(BinOp::And, &kb.known_one(), &mask) == mask =>
                    {
                        fin = fin.and(*f);
                        used_known = true;
                        0xFF
                    }
                    _ => var[a],
                },
                Slot::Const(c) => {
                    if BitVec::bin_unchecked(BinOp::And, &values[c], &mask) == mask {
                        0xFF
                    } else {
                        0x00
                    }
                }
                Slot::Op(OpCode::Not, a, _) => !vals[a],
                Slot::Op(OpCode::And, a, b) => vals[a] & vals[b],
                Slot::Op(OpCode::Or, a, b) => vals[a] | vals[b],
                Slot::Op(_, a, b) => vals[a] ^ vals[b],
            };
        }
        let tables: Vec<u8> = roots
            .iter()
            .map(|&n| vals[slot_of(ids, n).unwrap_or(0)])
            .collect();
        match classes.iter_mut().find(|(_, t)| *t == tables) {
            Some((m, _)) => *m = BitVec::bin_unchecked(BinOp::Or, m, &mask),
            None => classes.push((mask, tables)),
        }
    }
    let ops = slots.iter().filter(|s| matches!(s, Slot::Op(..))).count() as u32;
    Ok(Some(Masked {
        atoms,
        consts,
        classes,
        ops,
        fin,
        used_known,
        atom_known: sorted_known,
    }))
}

/// Whether `a == b` (of one width) always (`Some(true)`) or never (`Some(false)`) holds, by
/// their masked descriptions: equal tables in every class, or complementary ones in a class.
pub(super) fn equal(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    a: u32,
    b: u32,
) -> Result<(Option<bool>, Fin), Stop> {
    if !bitwise_op(cx.node(a).op) && !bitwise_op(cx.node(b).op) {
        return Ok((None, Fin::FINAL));
    }
    let Some(m) = masked_with(r, cx, &[a, b], true)? else {
        return Ok((None, Fin::FINAL));
    };
    if m.classes.iter().all(|(_, t)| t[0] == t[1]) {
        return Ok((Some(true), m.fin));
    }
    if m.classes.iter().any(|(_, t)| t[0] == !t[1]) {
        return Ok((Some(false), m.fin));
    }
    Ok((None, m.fin.unchanged()))
}

/// The operators and constants a template adds.
fn cost(tt: u8) -> u32 {
    min_forms().forms[tt as usize]
        .0
        .iter()
        .filter(|t| !matches!(t, T::Var(_)))
        .count() as u32
}

/// How a function of two classes is written (see the module notes): `t` on the mask's bits,
/// `u` elsewhere.
#[derive(Clone, Copy)]
enum Split {
    /// A single form valid on every bit position (no mask needed).
    Direct(u8),
    /// `f_t & mask`.
    And(u8),
    /// `f_t | mask` (the mask's bits all-ones).
    Or(u8),
    /// `f_u ^ mask`.
    Xor(u8),
    /// `f_u ^ (f_g & mask)`.
    Blend(u8, u8),
}

/// The bitwise pass at `n` for a function with constants: its masked description written
/// as the module notes say, when that is smaller.
fn masked_step(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    require_known: bool,
) -> Result<Step, Stop> {
    let Some(m) = masked_with(r, cx, &[n], true)? else {
        return Ok(Step::Normal(Fin::FINAL));
    };
    if (require_known && !m.used_known) || m.classes.len() > 2 {
        return Ok(Step::Normal(m.fin.unchanged()));
    }
    // A rewrite frees at most the region's operators: a form needing as many is not smaller.
    let floor = match &m.classes[..] {
        [(_, t)] => cost(t[0]),
        [(_, t), (_, u)] => cost(t[0]).min(cost(u[0])),
        _ => u32::MAX,
    };
    if floor >= m.ops {
        return Ok(Step::Normal(m.fin.unchanged()));
    }
    let mut canon = m.atoms.clone();
    canon.sort_by(|a, b| cx.order(*a, *b));
    let tt = |t: u8| remap(t, &m.atoms, &canon);
    let w = cx.width_of(n);
    let mut canon_known: [Option<(crate::facts::KnownBits, Fin)>; 3] = [None, None, None];
    if m.classes.len() == 2 {
        for (k, &a) in canon.iter().enumerate() {
            if let Some(p) = m.atoms.iter().position(|&b| b == a) {
                canon_known[k] = m.atom_known[p];
            }
        }
    }
    // Each candidate: the function, its mask, and the nodes it adds (a mask that is not one of
    // the constants already there is one more).
    let is_old = |v: &BitVec| {
        m.consts
            .iter()
            .any(|&c| cx.const_val(c).as_ref() == Some(v))
    };
    let mut best: Option<(u32, Option<(Split, BitVec)>)> = None;
    let mut offer = |c: u32, s: Option<(Split, BitVec)>| {
        if best.as_ref().is_none_or(|(b, _)| c < *b) {
            best = Some((c, s));
        }
    };
    let mut fin = m.fin;
    if let [(_, t)] = &m.classes[..] {
        offer(cost(tt(t[0])), None);
    } else {
        for (x, y) in [(0, 1), (1, 0)] {
            let (mask, t) = (m.classes[x].0, tt(m.classes[x].1[0]));
            let (other, u) = (m.classes[y].0, tt(m.classes[y].1[0]));
            // If an atom is already known zero on `other` (or known one on `mask`), it agrees
            // with the constant class without needing an explicit `& mask` / `| mask`.
            if u == 0x00
                && let Some(v) = VARS[..canon.len()].iter().position(|&b| b == t)
                && let Some((kb, f)) = &canon_known[v]
                && BitVec::bin_unchecked(BinOp::And, &kb.known_zero(), &other) == other
            {
                fin = fin.and(*f);
                offer(0, Some((Split::Direct(t), mask)));
            }
            if t == 0xFF
                && let Some(v) = VARS[..canon.len()].iter().position(|&b| b == u)
                && let Some((kb, f)) = &canon_known[v]
                && BitVec::bin_unchecked(BinOp::And, &kb.known_one(), &mask) == mask
            {
                fin = fin.and(*f);
                offer(0, Some((Split::Direct(u), mask)));
            }
            if m.consts.is_empty() {
                continue;
            }
            let extra = 1 + u32::from(!is_old(&mask));
            if u == 0x00 {
                offer(cost(t) + extra, Some((Split::And(t), mask)));
            }
            if t == 0xFF {
                offer(cost(u) + extra, Some((Split::Or(u), mask)));
            }
            if t == !u {
                offer(cost(u) + extra, Some((Split::Xor(u), mask)));
            }
            offer(
                cost(u) + cost(t ^ u) + extra + 1,
                Some((Split::Blend(u, t ^ u), mask)),
            );
        }
    }
    let Some((estimate, split)) = best else {
        return Ok(Step::Normal(fin.unchanged()));
    };
    if estimate >= m.ops {
        return Ok(Step::Normal(fin.unchanged()));
    }
    let mut bounds = m.atoms.clone();
    bounds.extend(&m.consts);
    if let Some(f) = worth_building(r, cx, n, &bounds, estimate)? {
        r.stats.passes.entry("bitwise").or_default().rejected_cost += 1;
        return Ok(Step::Normal(fin.unchanged().and(f)));
    }
    let before = cx.len() as u32;
    let form = |r: &mut Runner<'_, '_>, cx: &mut Context, t: u8| -> Result<u32, Stop> {
        if canon.is_empty() || t == 0x00 || t == 0xFF {
            let v = if t == 0xFF {
                BitVec::ones(w)
            } else {
                BitVec::zero(w)
            };
            r.build(cx, |cx| cx.mk_const(&v))
        } else {
            emit(r, cx, t, &canon)
        }
    };
    let e = match split {
        None => form(r, cx, tt(m.classes[0].1[0]))?,
        Some((Split::Direct(t), _)) => form(r, cx, t)?,
        Some((split, mask)) => {
            let k = r.build(cx, |cx| cx.mk_const(&mask))?;
            match split {
                Split::Direct(_) => unreachable!(),
                Split::And(t) => {
                    let f = form(r, cx, t)?;
                    r.build(cx, |cx| cx.c_bin(BinOp::And, f, k))?
                }
                Split::Or(u) => {
                    let f = form(r, cx, u)?;
                    r.build(cx, |cx| cx.c_bin(BinOp::Or, f, k))?
                }
                Split::Xor(u) => {
                    let f = form(r, cx, u)?;
                    r.build(cx, |cx| cx.c_bin(BinOp::Xor, f, k))?
                }
                Split::Blend(u, g) => {
                    let (f, g) = (form(r, cx, u)?, form(r, cx, g)?);
                    let gm = r.build(cx, |cx| cx.c_bin(BinOp::And, g, k))?;
                    r.build(cx, |cx| cx.c_bin(BinOp::Xor, f, gm))?
                }
            }
        }
    };
    finish(r, cx, PassKind::Bitwise, n, e, before, &bounds, fin)
}

/// The most nodes a one-atom region walks.
const ONE_ATOM_REGION: usize = 64;

/// The bitwise pass at `n` for a function of one atom and any constants: `(x & a) ^ b`, when
/// that is smaller. Each bit of such a function is 0, 1, the atom's bit or its complement,
/// whatever the constants are, so its value at 0 (`b`) and where that differs from its value
/// at all-ones (`a`) say what it is; the classes of [`masked`] (at most [`MAX_MASKS`]
/// constants, two tables) are not needed.
fn one_atom_step(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let w = cx.width_of(n);
    // The region, operands first; its one atom and its constants.
    let mut order: Vec<u32> = Vec::new();
    let mut seen: crate::hash::IdMap<u32, ()> = crate::hash::IdMap::default();
    let mut stack: Vec<(u32, bool)> = vec![(n, false)];
    let (mut atom, mut consts, mut ops) = (None, Vec::new(), 0u32);
    while let Some((i, expanded)) = stack.pop() {
        if expanded {
            order.push(i);
            continue;
        }
        if seen.insert(i, ()).is_some() {
            continue;
        }
        if seen.len() > ONE_ATOM_REGION {
            r.meter.charge(Counter::PassWork, seen.len() as u64)?;
            return Ok(Step::Normal(Fin::FINAL));
        }
        let node = cx.node(i);
        if bitwise_op(node.op) {
            ops += 1;
            stack.push((i, true));
            stack.extend(node.children().map(|c| (c, false)));
        } else if cx.const_val(i).is_some() {
            consts.push(i);
        } else if atom.is_some_and(|a| a != i) {
            r.meter.charge(Counter::PassWork, seen.len() as u64)?;
            return Ok(Step::Normal(Fin::FINAL));
        } else {
            atom = Some(i);
        }
    }
    r.meter.charge(Counter::PassWork, 2 * seen.len() as u64)?;
    let Some(x) = atom else {
        return Ok(Step::Normal(Fin::FINAL));
    };
    // The function at `x = v`.
    let at = |v: BitVec| -> BitVec {
        let mut vals: crate::hash::IdMap<u32, BitVec> = crate::hash::IdMap::default();
        vals.insert(x, v);
        for &c in &consts {
            vals.insert(c, cx.const_val(c).unwrap_or(BitVec::zero(w)));
        }
        for &i in &order {
            let node = cx.node(i);
            let v = match node.op {
                OpCode::Not => BitVec::un_unchecked(UnOp::Not, &vals[&node.a]),
                OpCode::And => BitVec::bin_unchecked(BinOp::And, &vals[&node.a], &vals[&node.b]),
                OpCode::Or => BitVec::bin_unchecked(BinOp::Or, &vals[&node.a], &vals[&node.b]),
                _ => BitVec::bin_unchecked(BinOp::Xor, &vals[&node.a], &vals[&node.b]),
            };
            vals.insert(i, v);
        }
        vals[&n]
    };
    let b = at(BitVec::zero(w));
    let a = BitVec::bin_unchecked(BinOp::Xor, &b, &at(BitVec::ones(w)));
    // The nodes the form adds: a constant alone, else `& a` unless every bit follows the
    // atom, and `^ b` (`~` for all ones) unless no bit is flipped or set.
    let is_old = |v: &BitVec| consts.iter().any(|&c| cx.const_val(c).as_ref() == Some(v));
    let estimate = if a.is_zero() {
        1
    } else {
        let masked = if a.is_ones() {
            0
        } else {
            1 + u32::from(!is_old(&a))
        };
        let flipped = match (b.is_zero(), b.is_ones()) {
            (true, _) => 0,
            (_, true) => 1,
            _ => 1 + u32::from(!is_old(&b)),
        };
        masked + flipped
    };
    if estimate >= ops {
        return Ok(Step::Normal(Fin::FINAL));
    }
    let mut bounds = vec![x];
    bounds.extend(&consts);
    if let Some(f) = worth_building(r, cx, n, &bounds, estimate)? {
        r.stats.passes.entry("bitwise").or_default().rejected_cost += 1;
        return Ok(Step::Normal(Fin::FINAL.and(f)));
    }
    let before = cx.len() as u32;
    let e = r.build(cx, |cx| {
        let ka = cx.mk_const(&a)?;
        let kb = cx.mk_const(&b)?;
        let masked = cx.c_bin(BinOp::And, x, ka)?;
        cx.c_bin(BinOp::Xor, masked, kb)
    })?;
    finish(r, cx, PassKind::Bitwise, n, e, before, &bounds, Fin::FINAL)
}

/// Writes the function `tt` of `atoms` (at most three, sorted by index) at `n` as its minimum
/// form, when that is smaller; `fin` is what the node's candidates declined so far contribute.
fn write(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    atoms: &[u32],
    tt: u8,
    fin: Fin,
) -> Result<Step, Stop> {
    // Canonical variable order: the context's order of the atoms, independent of indices.
    let mut canon = atoms.to_vec();
    canon.sort_by(|a, b| cx.order(*a, *b));
    let tt_c = remap(tt, atoms, &canon);
    // When 1-bit comparison atoms may stand for complementary `Ne`/`Ule`/`Sle` leaves inside `n`,
    // include their comparands in `bounds` so region traversal stops at the comparands rather than
    // walking below them, and only include the canonical comparison node itself in `bounds` when it
    // is already live in the DAG.
    let mut cmp_bounds: Option<Vec<u32>> = None;
    if cx.wid(n) == 1
        && atoms.iter().any(|&a| {
            matches!(
                cx.node(a).op,
                OpCode::Eq | OpCode::Ne | OpCode::Ult | OpCode::Slt
            )
        })
    {
        if !super::alone(r) {
            super::refresh_uses(r, cx)?;
        }
        let mut b = Vec::with_capacity(atoms.len() * 3);
        for &a in atoms {
            let an = cx.node(a);
            if matches!(an.op, OpCode::Eq | OpCode::Ne | OpCode::Ult | OpCode::Slt) {
                let a_live = !super::alone(r)
                    && !r.life.dead.contains(a)
                    && (r.life.live.uses(a).is_some_and(|u| u > 0)
                        || r.life.live_roots.contains(&a));
                if a_live {
                    b.push(a);
                }
                b.push(an.a);
                b.push(an.b);
            } else {
                b.push(a);
            }
        }
        b.sort_unstable();
        b.dedup();
        cmp_bounds = Some(b);
    }
    let bounds: &[u32] = cmp_bounds.as_deref().unwrap_or(atoms);
    // Upper bound on new nodes: the template's operators and constants.
    if let Some(f) = worth_building(r, cx, n, bounds, cost(tt_c))? {
        r.stats.passes.entry("bitwise").or_default().rejected_cost += 1;
        return Ok(Step::Normal(fin.and(f)));
    }
    let before = cx.len() as u32;
    // A constant needs a width: when the function ignores every atom, use the node's.
    let e = if canon.is_empty() {
        let w = cx.width_of(n);
        let v = if tt == 0 {
            BitVec::zero(w)
        } else {
            BitVec::ones(w)
        };
        r.build(cx, |cx| cx.mk_const(&v))?
    } else {
        emit(r, cx, tt_c, &canon)?
    };
    r.explain_with(|| crate::engine::Explanation::Bitwise {
        atoms: atoms.iter().map(|&a| cx.handle(a)).collect(),
        table: u64::from(tt),
    });
    finish(r, cx, PassKind::Bitwise, n, e, before, bounds, fin)
}

/// The most nodes of a bitwise tree [`hoist_cast`] reads.
const HOIST_NODES: usize = 64;

/// The low bits of values as a sum of multiples of the low bits of atoms, modulo a power of
/// two (see [`low_form`]).
#[derive(Default)]
struct Low {
    konst: u64,
    terms: Vec<(u32, u64)>,
    visited: usize,
    arithmetic: bool,
}

/// The most nodes [`low_form`] reads for one sum.
const LOW_NODES: usize = 64;

/// Adds `k` times the low `bits` bits of node `i` to `out`, modulo `2^bits` (at most 63):
/// through sums, products and left shifts by constants, and through truncations, extensions
/// and masks that keep those bits; anything else is an atom. `false` past [`LOW_NODES`].
fn low_form(cx: &Context, i: u32, k: u64, bits: u16, out: &mut Low) -> bool {
    let m = (1u64 << bits) - 1;
    let mut todo = vec![(i, k & m)];
    let limit = out.visited + LOW_NODES;
    while let Some((i, k)) = todo.pop() {
        out.visited += 1;
        if out.visited > limit {
            return false;
        }
        if k == 0 {
            continue;
        }
        let n = cx.node(i);
        let low = |c: u32| {
            cx.const_val(c)
                .map(|v| v.limbs().first().copied().unwrap_or(0) & m)
        };
        let keeps = |x: u32| cx.wid(x) >= bits;
        out.arithmetic |= matches!(
            n.op,
            OpCode::Add | OpCode::Sub | OpCode::Neg | OpCode::Mul | OpCode::Shl
        );
        match n.op {
            OpCode::Const => {
                out.konst = out.konst.wrapping_add(k.wrapping_mul(low(i).unwrap_or(0))) & m
            }
            OpCode::Add => todo.extend([(n.a, k), (n.b, k)]),
            // Only modulo two are XOR and addition interchangeable.
            OpCode::Xor if bits == 1 => todo.extend([(n.a, k), (n.b, k)]),
            OpCode::Not if bits == 1 => {
                out.konst ^= k;
                todo.push((n.a, k));
            }
            OpCode::Sub => todo.extend([(n.a, k), (n.b, k.wrapping_neg() & m)]),
            OpCode::Neg => todo.push((n.a, k.wrapping_neg() & m)),
            OpCode::Mul if low(n.b).is_some() => {
                todo.push((n.a, k.wrapping_mul(low(n.b).unwrap_or(0)) & m))
            }
            OpCode::Mul if low(n.a).is_some() => {
                todo.push((n.b, k.wrapping_mul(low(n.a).unwrap_or(0)) & m))
            }
            OpCode::Shl
                if cx
                    .const_val(n.b)
                    .and_then(|v| v.to_u64())
                    .is_some_and(|s| s < 64) =>
            {
                let s = cx.const_val(n.b).and_then(|v| v.to_u64()).unwrap_or(0);
                todo.push((n.a, (k << s) & m));
            }
            OpCode::Extract if n.b == 0 => todo.push((n.a, k)),
            OpCode::Zext | OpCode::Sext if keeps(n.a) => todo.push((n.a, k)),
            OpCode::And if low(n.b) == Some(m) => todo.push((n.a, k)),
            OpCode::And if low(n.a) == Some(m) => todo.push((n.b, k)),
            _ => match out.terms.iter_mut().find(|t| t.0 == i) {
                Some(t) => t.1 = t.1.wrapping_add(k) & m,
                None => out.terms.push((i, k)),
            },
        }
    }
    true
}

/// Normalize the affine terms of a word where a mask or extract observes only bit zero.
fn observed_low_bit(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    word: u32,
) -> Result<Step, Stop> {
    let node = cx.node(n);
    if !matches!(
        cx.node(word).op,
        OpCode::Xor
            | OpCode::Add
            | OpCode::Sub
            | OpCode::Neg
            | OpCode::Not
            | OpCode::Mul
            | OpCode::Shl
    ) {
        return Ok(Step::Normal(Fin::FINAL));
    }
    let mut form = Low::default();
    let complete = low_form(cx, word, 1, 1, &mut form);
    r.meter.charge(Counter::PassWork, form.visited as u64)?;
    if !complete || !form.arithmetic {
        return Ok(Step::Normal(Fin::FINAL));
    }
    let mut atoms: Vec<_> = form
        .terms
        .into_iter()
        .filter_map(|(id, k)| (k == 1).then_some(id))
        .collect();
    atoms.sort_by(|&a, &b| cx.order(a, b));
    let before = cx.len() as u32;
    let result = if let Some((&first, rest)) = atoms.split_first() {
        // Keep equal-width terms wide so (x ^ y) & 1 needs only one mask.
        // Atoms reached through casts may have different widths. Combine those at one bit.
        let w = cx.wid(first);
        let same_width = rest.iter().all(|&id| cx.wid(id) == w);
        let mut acc = if same_width {
            first
        } else {
            r.build(cx, |cx| cx.c_extract(first, 0, 1))?
        };
        for &id in rest {
            let term = if same_width {
                id
            } else {
                r.build(cx, |cx| cx.c_extract(id, 0, 1))?
            };
            acc = r.build(cx, |cx| cx.c_bin(BinOp::Xor, acc, term))?;
        }
        if form.konst != 0 {
            acc = r.build(cx, |cx| cx.c_un(UnOp::Not, acc))?;
        }
        if node.op == OpCode::And && cx.wid(acc) == node.width {
            let mask = if node.a == word { node.b } else { node.a };
            r.build(cx, |cx| cx.c_bin(BinOp::And, acc, mask))?
        } else {
            let bit = r.build(cx, |cx| cx.c_extract(acc, 0, 1))?;
            r.build(cx, |cx| cx.c_zext(bit, node.width))?
        }
    } else {
        let c = BitVec::wrapping_from_u64(cx.width_of(n), form.konst);
        r.build(cx, |cx| cx.mk_const(&c))?
    };
    finish(
        r,
        cx,
        PassKind::Bitwise,
        n,
        result,
        before,
        &atoms,
        Fin::FINAL,
    )
}

/// `x << a | x >>u b` (or joined by `^`: the halves share no bit) with counts below the width
/// whose sum is the width or nothing: `rotl(x, a)`. The counts are compared at the width's
/// logarithm as sums of multiples of what they are made of ([`low_form`]), so two spellings
/// of one count meet (`trunc<6>(u·83)` and `trunc<6>(u·109)`, extended, at 64 bits: `u·192`
/// has no low six bits). Constant counts are a rule's.
fn rotation(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let node = cx.node(n);
    let w = node.width;
    if !matches!(node.op, OpCode::Or | OpCode::Xor) || !w.is_power_of_two() || w < 2 {
        return Ok(Step::Normal(Fin::FINAL));
    }
    let (l, s) = match (cx.node(node.a).op, cx.node(node.b).op) {
        (OpCode::Shl, OpCode::LShr) => (cx.node(node.a), cx.node(node.b)),
        (OpCode::LShr, OpCode::Shl) => (cx.node(node.b), cx.node(node.a)),
        _ => return Ok(Step::Normal(Fin::FINAL)),
    };
    let (x, a, b) = (l.a, l.b, s.b);
    if s.a != x || cx.const_val(a).is_some() || cx.const_val(b).is_some() {
        return Ok(Step::Normal(Fin::FINAL));
    }
    r.meter.charge(Counter::PassWork, 1)?;
    // Exact integer-complement shifts `a + b == W` (mod `2^W`, with `W >= 2` power-of-two):
    // whenever `a <=_u W` (including `a == 0, b == W` where `x >>u W == 0`), both `(x << a) |
    // (x >>u b)` and `(x << a) ^ (x >>u b)` equal `rotl(x, a)` identically; and symmetrically
    // `rotr(x, b)` when `b <=_u W`.
    let width = cx.width_of(n);
    let w_bv = BitVec::wrapping_from_u64(width, u64::from(w));
    if super::shift_count_sum(cx, a, b, width) == Some(w_bv) {
        let (fa, ga) = super::facts(r, cx, a)?;
        if fa.is_some_and(|f| !BitVec::cmp_unchecked(crate::ops::CmpOp::Ult, &w_bv, &f.urange.hi()))
        {
            let before = cx.len() as u32;
            let e = r.build(cx, |cx| cx.c_bin(BinOp::RotL, x, a))?;
            return finish(r, cx, PassKind::Bitwise, n, e, before, &[x, a], ga);
        }
        let (fb, gb) = super::facts(r, cx, b)?;
        if fb.is_some_and(|f| !BitVec::cmp_unchecked(crate::ops::CmpOp::Ult, &w_bv, &f.urange.hi()))
        {
            let before = cx.len() as u32;
            let e = r.build(cx, |cx| cx.c_bin(BinOp::RotR, x, b))?;
            return finish(r, cx, PassKind::Bitwise, n, e, before, &[x, b], gb);
        }
    }
    // Both counts below the width. When `a == 0` and `b == 0`, `(x << 0) | (x >>u 0) == x`,
    // whereas `(x << 0) ^ (x >>u 0) == 0 != rotl(x, 0)`. For `Xor`, require at least one count to
    // be proved nonzero so the two halves are strictly disjoint.
    let bits = w.trailing_zeros() as u16;
    let mut fin = Fin::FINAL;
    let mut any_nonzero = false;
    for count in [a, b] {
        let (f, g) = super::facts(r, cx, count)?;
        fin = fin.and(g);
        let below = f.is_some_and(|f| (bits..w).all(|i| f.known.known_zero().bit(i) == Some(true)));
        if !below {
            return Ok(Step::Normal(fin));
        }
        if f.is_some_and(|f| !f.urange.lo().is_zero() || !f.known.known_one().is_zero()) {
            any_nonzero = true;
        }
    }
    if node.op == OpCode::Xor && !any_nonzero {
        return Ok(Step::Normal(fin));
    }
    // And their sum nothing at the low bits.
    let mut sum = Low::default();
    if !(low_form(cx, a, 1, bits, &mut sum) && low_form(cx, b, 1, bits, &mut sum))
        || sum.konst != 0
        || sum.terms.iter().any(|&(_, k)| k != 0)
    {
        return Ok(Step::Normal(fin));
    }
    let before = cx.len() as u32;
    let e = r.build(cx, |cx| cx.c_bin(BinOp::RotL, x, a))?;
    finish(r, cx, PassKind::Bitwise, n, e, before, &[x, a], fin)
}

/// A bitwise tree (`& | ^ ~`) whose leaves are extensions of one kind from one width `W`, and
/// constants, is the extension of the tree over the operands: `zext(a) & ~zext(b)` is
/// `zext(a & ~b)`, `~zext(a) & lowmask(W)` is `zext(~a)`, `sext(a) | sext(b)` is `sext(a | b)`.
/// Bitwise operators act by position, and a sign extension replicates one position, so a sign
/// extension of the narrow tree is the tree of the sign extensions when every constant's bits
/// from `W − 1` on agree (the tree's bit there is then the narrow result's sign). Above `W`
/// every zero extension is 0, so the wide tree is a constant bit there: 0 gives `zext(f)`, all
/// ones `~zext(~f)`. Committed when smaller: with two or more extensions, or one and a
/// constant it absorbs.
fn hoist_cast(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let u = cx.width_of(n);
    let node = cx.node(n);
    // A bitwise tree masked by `1` (`tree & 1`) observes only bit 0 of each leaf: hoist
    // `zext`/`sext` of 1-bit conditions and constant right shifts (`x >>u k` -> `extract<k, 1>(x)`)
    // into a 1-bit bitwise tree under a single `zext`, so majority/carry expressions unify.
    let is_one_const = |id: u32| cx.const_val(id).and_then(|v| v.to_u64()) == Some(1);
    if node.op == OpCode::And && u.bits() > 1 && (is_one_const(node.a) || is_one_const(node.b)) {
        let inner = if is_one_const(node.b) { node.a } else { node.b };
        if bitwise_op(cx.node(inner).op) {
            let mut b_order: Vec<u32> = Vec::new();
            let mut b_seen: Vec<u32> = Vec::new();
            let mut b_stack: Vec<(u32, bool)> = vec![(inner, false)];
            let mut b_casts = 0usize;
            let mut b_shifts = 0usize;
            let mut b_stops: Vec<u32> = Vec::new();
            let mut ok = true;
            while let Some((i, expanded)) = b_stack.pop() {
                if expanded {
                    b_order.push(i);
                    continue;
                }
                if b_seen.contains(&i) {
                    continue;
                }
                b_seen.push(i);
                if b_seen.len() > HOIST_NODES {
                    ok = false;
                    break;
                }
                let li = cx.node(i);
                if cx.const_val(i).is_some() {
                    continue;
                }
                match li.op {
                    OpCode::Zext | OpCode::Sext if cx.wid(li.a) == 1 => {
                        b_casts += 1;
                        b_stops.push(li.a);
                    }
                    OpCode::LShr
                        if cx
                            .const_val(li.b)
                            .and_then(|v| v.to_u64())
                            .is_some_and(|s| s < u64::from(cx.wid(li.a))) =>
                    {
                        b_shifts += 1;
                        b_stops.push(li.a);
                    }
                    op if bitwise_op(op) => {
                        b_stack.push((i, true));
                        for c in li.children() {
                            b_stack.push((c, false));
                        }
                    }
                    _ => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok && b_casts >= 1 && b_casts + b_shifts >= 2 {
                r.meter.charge(Counter::PassWork, b_order.len() as u64)?;
                let before = cx.len() as u32;
                let mut bit_map: crate::hash::IdMap<u32, u32> = crate::hash::IdMap::default();
                for &i in &b_seen {
                    let li = cx.node(i);
                    if let Some(c) = cx.const_val(i) {
                        let t = c
                            .trunc(crate::Width::W1)
                            .map_err(|e| Stop::Error(e.into()))?;
                        bit_map.insert(i, r.build(cx, |cx| cx.mk_const(&t))?);
                    } else if matches!(li.op, OpCode::Zext | OpCode::Sext) && cx.wid(li.a) == 1 {
                        bit_map.insert(i, li.a);
                    } else if li.op == OpCode::LShr {
                        let s = cx.const_val(li.b).unwrap().to_u64().unwrap() as u16;
                        let ex = r.build(cx, |cx| cx.c_extract(li.a, s, 1))?;
                        bit_map.insert(i, ex);
                    }
                }
                for &i in &b_order {
                    let li = cx.node(i);
                    let a = bit_map[&li.a];
                    let bit = if li.op == OpCode::Not {
                        r.build(cx, |cx| cx.c_un(UnOp::Not, a))?
                    } else {
                        let bin = li.op.as_bin().unwrap_or(BinOp::And);
                        let b = bit_map[&li.b];
                        r.build(cx, |cx| cx.c_bin(bin, a, b))?
                    };
                    bit_map.insert(i, bit);
                }
                let mut f = bit_map[&inner];
                if bitwise_op(cx.node(f).op)
                    && let Some(m) = masked_with(r, cx, &[f], false)?
                    && !m.atoms.is_empty()
                    && let Some((_, tables)) = m.classes.first()
                {
                    for &a in &m.atoms {
                        if a < before {
                            b_stops.push(a);
                        }
                    }
                    f = emit(r, cx, tables[0], &m.atoms)?;
                }
                let e = r.build(cx, |cx| cx.c_zext(f, u.bits()))?;
                b_stops.sort_unstable();
                b_stops.dedup();
                match super::finish_with(
                    r,
                    cx,
                    PassKind::Bitwise,
                    n,
                    e,
                    before,
                    &b_stops,
                    Fin::FINAL,
                    true,
                )? {
                    Step::Normal(_) => {}
                    done => return Ok(done),
                }
            }
        }
    }
    // The tree, operands first; its leaves.
    let mut order: Vec<u32> = Vec::new();
    let mut seen: Vec<u32> = Vec::new();
    let mut stack: Vec<(u32, bool)> = vec![(n, false)];
    let mut kind: Option<(OpCode, crate::Width)> = None;
    let mut casts = 0usize;
    let mut consts = 0usize;
    let mut narrow: Vec<u32> = Vec::new();
    while let Some((i, expanded)) = stack.pop() {
        if expanded {
            order.push(i);
            continue;
        }
        if seen.contains(&i) {
            continue;
        }
        seen.push(i);
        if seen.len() > HOIST_NODES {
            return Ok(Step::Normal(Fin::FINAL));
        }
        let node = cx.node(i);
        if cx.const_val(i).is_some() {
            consts += 1;
            continue;
        }
        match node.op {
            OpCode::Zext | OpCode::Sext => {
                let wa = cx.width_of(node.a);
                match kind {
                    Some(k) if k != (node.op, wa) => return Ok(Step::Normal(Fin::FINAL)),
                    _ => kind = Some((node.op, wa)),
                }
                casts += 1;
                narrow.push(node.a);
            }
            op if bitwise_op(op) => {
                stack.push((i, true));
                for c in node.children() {
                    stack.push((c, false));
                }
            }
            _ => return Ok(Step::Normal(Fin::FINAL)),
        }
    }
    let Some((k, w)) = kind else {
        return Ok(Step::Normal(Fin::FINAL));
    };
    if casts < 2 && consts == 0 {
        return Ok(Step::Normal(Fin::FINAL));
    }
    r.meter.charge(Counter::PassWork, order.len() as u64)?;
    // Every constant must agree with the extension: a sign extension of its low `W` bits, or
    // (for a zero extension) any bits, which decide the wide tree's value above `W`.
    let wide = |cx: &Context, i: u32| -> Option<BitVec> {
        let node = cx.node(i);
        if let Some(c) = cx.const_val(i) {
            return Some(c);
        }
        match node.op {
            OpCode::Zext | OpCode::Sext => Some(BitVec::zero(u)),
            _ => None,
        }
    };
    if k == OpCode::Sext {
        for &i in &seen {
            if let Some(c) = cx.const_val(i)
                && c.trunc(w).ok().and_then(|t| t.sext(u).ok()) != Some(c)
            {
                return Ok(Step::Normal(Fin::FINAL));
            }
        }
    }
    let before = cx.len() as u32;
    // The tree at `W` over the operands, and (for a zero extension) at the full width over
    // zeros for its value above `W`.
    let mut low: crate::hash::IdMap<u32, u32> = crate::hash::IdMap::default();
    let mut above: crate::hash::IdMap<u32, BitVec> = crate::hash::IdMap::default();
    for &i in &seen {
        let node = cx.node(i);
        if let Some(c) = cx.const_val(i) {
            let t = c.trunc(w).map_err(|e| Stop::Error(e.into()))?;
            low.insert(i, r.build(cx, |cx| cx.mk_const(&t))?);
            above.insert(i, c);
        } else if matches!(node.op, OpCode::Zext | OpCode::Sext) {
            low.insert(i, node.a);
            above.insert(i, BitVec::zero(u));
        }
    }
    for &i in &order {
        let node = cx.node(i);
        let (a, b) = (low[&node.a], node.b);
        let (va, vb) = (
            above[&node.a],
            wide(cx, node.b).or_else(|| above.get(&node.b).copied()),
        );
        let (l, v) = match node.op {
            OpCode::Not => (
                r.build(cx, |cx| cx.c_un(UnOp::Not, a))?,
                BitVec::un_unchecked(UnOp::Not, &va),
            ),
            op => {
                let bin = op.as_bin().unwrap_or(BinOp::And);
                let Some(vb) = vb else {
                    return Ok(Step::Normal(Fin::FINAL));
                };
                let lb = low[&b];
                (
                    r.build(cx, |cx| cx.c_bin(bin, a, lb))?,
                    BitVec::bin_unchecked(bin, &va, &vb),
                )
            }
        };
        low.insert(i, l);
        above.insert(i, v);
    }
    let f = low[&n];
    let e = if k == OpCode::Sext {
        r.build(cx, |cx| cx.c_sext(f, u.bits()))?
    } else {
        // The wide tree's bits above `W`.
        let v = above[&n];
        let hi = crate::facts::known::bv_lshr(&v, u32::from(w.bits()));
        let span = crate::facts::known::low_mask(u, u32::from(u.bits() - w.bits()));
        if hi.is_zero() {
            r.build(cx, |cx| cx.c_zext(f, u.bits()))?
        } else if hi == span {
            r.build(cx, |cx| {
                let nf = cx.c_un(UnOp::Not, f)?;
                let z = cx.c_zext(nf, u.bits())?;
                cx.c_un(UnOp::Not, z)
            })?
        } else {
            super::discard(r, cx, before);
            return Ok(Step::Normal(Fin::FINAL));
        }
    };
    narrow.sort_unstable();
    narrow.dedup();
    finish(r, cx, PassKind::Bitwise, n, e, before, &narrow, Fin::FINAL)
}

/// `(x | (y & m)) ^ (x & y)` is `x ^ (y & m)` if `x` has no bit
/// outside `m`: the second arm then cancels exactly the overlapping ones.
/// A truth table treating `x` as a free word cannot drop that arm.
fn masked_overlap(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let node = cx.node(n);
    let (join, meet) = match (cx.node(node.a), cx.node(node.b)) {
        (j, m) if j.op == OpCode::Or && m.op == OpCode::And => (j, m),
        (m, j) if j.op == OpCode::Or && m.op == OpCode::And => (j, m),
        _ => return Ok(Step::Normal(Fin::FINAL)),
    };
    for (x, masked) in [(join.a, join.b), (join.b, join.a)] {
        let y = if meet.a == x {
            meet.b
        } else if meet.b == x {
            meet.a
        } else {
            continue;
        };
        let field = cx.node(masked);
        if field.op != OpCode::And || field.a != y || cx.node(field.b).op != OpCode::Const {
            continue;
        }
        let (fits, fm, fx) = super::within(r, cx, field.b, x)?;
        let fin = fm.and(fx);
        if !fits {
            return Ok(Step::Normal(fin));
        }
        let before = cx.len() as u32;
        let e = r.build(cx, |cx| cx.c_bin(BinOp::Xor, x, masked))?;
        return finish(r, cx, PassKind::Bitwise, n, e, before, &[x, masked, y], fin);
    }
    Ok(Step::Normal(Fin::FINAL))
}

pub(super) use crate::expr::complementary_conds;

/// Extract `(cond, true_is_val, val)` from a branchless gated arm (`select(c, v, 0)`,
/// `select(c, 0, v)`, `v * zext(c)`, or `v & sext(c)`).
fn gated_arm(cx: &Context, id: u32) -> Option<(u32, bool, u32)> {
    let n = cx.node(id);
    let is_zero = |x: u32| cx.const_val(x).is_some_and(|v| v.is_zero());
    match n.op {
        OpCode::Select if is_zero(n.c) => Some((n.a, true, n.b)),
        OpCode::Select if is_zero(n.b) => Some((n.a, false, n.c)),
        OpCode::Mul => {
            let (na, nb) = (cx.node(n.a), cx.node(n.b));
            if nb.op == OpCode::Zext && cx.wid(nb.a) == 1 {
                Some((nb.a, true, n.a))
            } else if na.op == OpCode::Zext && cx.wid(na.a) == 1 {
                Some((na.a, true, n.b))
            } else {
                None
            }
        }
        OpCode::And => {
            let (na, nb) = (cx.node(n.a), cx.node(n.b));
            if nb.op == OpCode::Sext && cx.wid(nb.a) == 1 {
                Some((nb.a, true, n.a))
            } else if na.op == OpCode::Sext && cx.wid(na.a) == 1 {
                Some((na.a, true, n.b))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Merge `a | b`, `a ^ b`, or `a + b` when `a` and `b` are complementary gated arms
/// (`select(c, x, 0) | select(!c, y, 0)` or `x * zext(u == k) | y * zext(u != k)`) into `select(c, x, y)`.
pub(super) fn merge_complementary_arms(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    kind: PassKind,
    n: u32,
    lhs: u32,
    rhs: u32,
) -> Result<Option<Step>, Stop> {
    let (Some((c1, p1, v1)), Some((c2, p2, v2))) = (gated_arm(cx, lhs), gated_arm(cx, rhs)) else {
        return Ok(None);
    };
    let choice = if c1 == c2 && p1 != p2 {
        let (t, f) = if p1 { (v1, v2) } else { (v2, v1) };
        Some((c1, t, f))
    } else if complementary_conds(cx, c1, c2) && p1 == p2 {
        let prefer_second = matches!(cx.node(c1).op, OpCode::Not | OpCode::Ne)
            && !matches!(cx.node(c2).op, OpCode::Not | OpCode::Ne);
        if prefer_second {
            let (t, f) = if p2 { (v2, v1) } else { (v1, v2) };
            Some((c2, t, f))
        } else {
            let (t, f) = if p1 { (v1, v2) } else { (v2, v1) };
            Some((c1, t, f))
        }
    } else {
        None
    };
    let Some((cond, t, f)) = choice else {
        return Ok(None);
    };
    let before = cx.len() as u32;
    let e = r.build(cx, |cx| cx.c_select(cond, t, f))?;
    let mut stops = vec![cond, t, f];
    stops.sort_unstable();
    stops.dedup();
    finish(r, cx, kind, n, e, before, &stops, Fin::FINAL).map(Some)
}

/// Read a candidate broadcast `B(x) = (x & mask) * scale`. For example,
/// multiplying the low bits of bytes by 255 fills each corresponding byte.
fn broadcast(cx: &Context, i: u32) -> Option<(u32, u32, u32)> {
    let split = |i, op| {
        let a = cx.node(i);
        if a.op != op {
            return None;
        }
        match (cx.is_const(a.a), cx.is_const(a.b)) {
            (false, true) => Some((a.a, a.b)),
            (true, false) => Some((a.b, a.a)),
            _ => None,
        }
    };
    let (field, scale) = split(i, OpCode::Mul)?;
    let (value, mask) = split(field, OpCode::And)?;
    Some((value, mask, scale))
}

/// The full product of mask and scale starts with one unit per pair of set
/// bits. Each carry reduces their total count by one, and truncation can only
/// decrease it. Equality therefore certifies that *every* output bit is either
/// zero or a copy of exactly one input bit, even on a subset of the mask.
/// Return the number of copies per retained input bit.
fn broadcast_copies(
    r: &mut Runner<'_, '_>,
    cx: &Context,
    mask: u32,
    scale: u32,
) -> Result<Option<u32>, Stop> {
    use crate::facts::known::count_ones;

    let m = cx.const_val(mask).unwrap();
    let k = cx.const_val(scale).unwrap();
    let limbs = m.limbs().len() as u64;
    r.meter.charge(Counter::PassWork, limbs * (limbs + 3))?;
    let copies = count_ones(&k);
    let pairs = count_ones(&m) * copies;
    if copies < 2
        || pairs > u32::from(m.width().bits())
        || count_ones(&BitVec::bin_unchecked(BinOp::Mul, &m, &k)) != pairs
    {
        return Ok(None);
    }
    Ok(Some(copies))
}

/// A bitwise copy map commutes with AND, OR and XOR.
fn factor_broadcast(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    op: BinOp,
) -> Result<Option<Step>, Stop> {
    let node = cx.node(n);
    let (Some((x, mask, scale)), Some((y, m, k))) = (broadcast(cx, node.a), broadcast(cx, node.b))
    else {
        return Ok(None);
    };
    if mask != m || scale != k || broadcast_copies(r, cx, mask, scale)?.is_none() {
        return Ok(None);
    }
    let before = cx.len() as u32;
    let e = r.build(cx, |cx| {
        let joined = cx.c_bin(op, x, y)?;
        let field = cx.c_bin(BinOp::And, joined, mask)?;
        cx.c_bin(BinOp::Mul, field, scale)
    })?;
    finish(r, cx, PassKind::Bitwise, n, e, before, &[x, y], Fin::FINAL).map(Some)
}

/// The bitwise pass at `n`. What a candidate it declines contributes stays in the result (see
/// the linear pass's `step`).
pub(super) fn step(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
    let op = cx.node(n).op;
    // Collapse diamond nested selects (`select(a, select(b, x, y), x) -> select(a & ~b, y, x)`
    // and symmetric arm matches) into a single `select` over a combined 1-bit guard.
    if op == OpCode::Select {
        let node = cx.node(n);
        let (a, t, f) = (node.a, node.b, node.c);
        let an = cx.node(a);
        // Unify negative comparison guards (`!=`, `<=u`, `<=s`) with an already-live positive
        // counterpart (`==`, `<u`, `<s`) by swapping the select arms:
        // `select(x != y, t, f) -> select(x == y, f, t)` when `x == y` is live in the DAG.
        let pos_cmp = match an.op {
            OpCode::Ne => cx
                .find(&crate::expr::Node::new(OpCode::Eq, 1, an.a, an.b, 0))
                .or_else(|| cx.find(&crate::expr::Node::new(OpCode::Eq, 1, an.b, an.a, 0))),
            OpCode::Ule => cx.find(&crate::expr::Node::new(OpCode::Ult, 1, an.b, an.a, 0)),
            OpCode::Sle => cx.find(&crate::expr::Node::new(OpCode::Slt, 1, an.b, an.a, 0)),
            _ => None,
        };
        if let Some(pos_id) = pos_cmp {
            super::refresh_uses(r, cx)?;
            let pos_live = !r.life.dead.contains(pos_id)
                && (r.life.live.uses(pos_id).is_some_and(|u| u > 0)
                    || r.life.live_roots.contains(&pos_id));
            if pos_live {
                let before = cx.len() as u32;
                let e = r.build(cx, |cx| cx.c_select(pos_id, f, t))?;
                let mut stops = Vec::with_capacity(3);
                for id in [pos_id, f, t] {
                    if id < before && !cx.is_const(id) && !stops.contains(&id) {
                        stops.push(id);
                    }
                }
                match super::finish_with(
                    r,
                    cx,
                    PassKind::Bitwise,
                    n,
                    e,
                    before,
                    &stops,
                    Fin::FINAL,
                    true,
                )? {
                    Step::Normal(_) => {}
                    done => return Ok(done),
                }
            }
        }
        // Guard-implied constant arm: `select(x == k, x, f) -> select(x == k, k, f)` and
        // `select(x != k, t, x) -> select(x != k, t, k)` for constant `k`.
        if an.op == OpCode::Eq && !cx.is_const(t) {
            let k_opt = if an.a == t && cx.is_const(an.b) {
                Some(an.b)
            } else if an.b == t && cx.is_const(an.a) {
                Some(an.a)
            } else {
                None
            };
            if let Some(k) = k_opt {
                let before = cx.len() as u32;
                let e = r.build(cx, |cx| cx.c_select(a, k, f))?;
                let mut stops = Vec::with_capacity(2);
                for id in [a, f] {
                    if id < before && !cx.is_const(id) && !stops.contains(&id) {
                        stops.push(id);
                    }
                }
                match super::finish_with(
                    r,
                    cx,
                    PassKind::Bitwise,
                    n,
                    e,
                    before,
                    &stops,
                    Fin::FINAL,
                    true,
                )? {
                    Step::Normal(_) => {}
                    done => return Ok(done),
                }
            }
        } else if an.op == OpCode::Ne && !cx.is_const(f) {
            let k_opt = if an.a == f && cx.is_const(an.b) {
                Some(an.b)
            } else if an.b == f && cx.is_const(an.a) {
                Some(an.a)
            } else {
                None
            };
            if let Some(k) = k_opt {
                let before = cx.len() as u32;
                let e = r.build(cx, |cx| cx.c_select(a, t, k))?;
                let mut stops = Vec::with_capacity(2);
                for id in [a, t] {
                    if id < before && !cx.is_const(id) && !stops.contains(&id) {
                        stops.push(id);
                    }
                }
                match super::finish_with(
                    r,
                    cx,
                    PassKind::Bitwise,
                    n,
                    e,
                    before,
                    &stops,
                    Fin::FINAL,
                    true,
                )? {
                    Step::Normal(_) => {}
                    done => return Ok(done),
                }
            }
        }
        let tn = cx.node(t);
        let fn_ = cx.node(f);
        // Nested identical or complementary guard subsumption:
        // `select(a, select(a, tb, fb), f) -> select(a, tb, f)`,
        // `select(a, select(~a, tb, fb), f) -> select(a, fb, f)`,
        // `select(a, t, select(a, tb, fb)) -> select(a, t, fb)`,
        // `select(a, t, select(~a, tb, fb)) -> select(a, t, tb)`.
        let subsumed = if tn.op == OpCode::Select && tn.a == a {
            Some((tn.b, f))
        } else if tn.op == OpCode::Select && complementary_conds(cx, a, tn.a) {
            Some((tn.c, f))
        } else if fn_.op == OpCode::Select && fn_.a == a {
            Some((t, fn_.c))
        } else if fn_.op == OpCode::Select && complementary_conds(cx, a, fn_.a) {
            Some((t, fn_.b))
        } else {
            None
        };
        if let Some((nt, nf)) = subsumed {
            let before = cx.len() as u32;
            let e = r.build(cx, |cx| cx.c_select(a, nt, nf))?;
            let mut stops = Vec::with_capacity(3);
            for id in [a, nt, nf] {
                if id < before && !cx.is_const(id) && !stops.contains(&id) {
                    stops.push(id);
                }
            }
            match super::finish_with(
                r,
                cx,
                PassKind::Bitwise,
                n,
                e,
                before,
                &stops,
                Fin::FINAL,
                true,
            )? {
                Step::Normal(_) => {}
                done => return Ok(done),
            }
        }
        // Hoist shared bitwise operations out of `Select` arms:
        // - `select(a, ~x, ~y) -> ~select(a, x, y)`
        // - `select(a, x bop z, y bop z) -> select(a, x, y) bop z` for `bop ∈ {And, Or, Xor}`
        // Strict reduction in tree size (`>= 2`), unifying split-guard `Select` cones with
        // an existing `select(a, x, y)` node.
        if tn.op == OpCode::Not && fn_.op == OpCode::Not {
            let (x, y) = (tn.a, fn_.a);
            let sel_exists = cx
                .find(&crate::expr::Node::new(OpCode::Select, node.width, a, x, y))
                .is_some();
            let before = cx.len() as u32;
            let e = r.build(cx, |cx| {
                let s = cx.c_select(a, x, y)?;
                cx.c_un(UnOp::Not, s)
            })?;
            let mut stops = Vec::with_capacity(3);
            for id in [a, x, y] {
                if id < before && !cx.is_const(id) && !stops.contains(&id) {
                    stops.push(id);
                }
            }
            match super::finish_with(
                r,
                cx,
                PassKind::Bitwise,
                n,
                e,
                before,
                &stops,
                Fin::FINAL,
                sel_exists,
            )? {
                Step::Normal(_) => {}
                done => return Ok(done),
            }
        } else if tn.op == fn_.op
            && let Some(bop) = match tn.op {
                OpCode::And => Some(BinOp::And),
                OpCode::Or => Some(BinOp::Or),
                OpCode::Xor => Some(BinOp::Xor),
                _ => None,
            }
        {
            let shared = if tn.b == fn_.b {
                Some((tn.a, fn_.a, tn.b))
            } else if tn.a == fn_.a {
                Some((tn.b, fn_.b, tn.a))
            } else if tn.a == fn_.b {
                Some((tn.b, fn_.a, tn.a))
            } else if tn.b == fn_.a {
                Some((tn.a, fn_.b, tn.b))
            } else {
                None
            };
            if let Some((x, y, z)) = shared {
                let sel_exists = cx
                    .find(&crate::expr::Node::new(OpCode::Select, node.width, a, x, y))
                    .is_some();
                let before = cx.len() as u32;
                let e = r.build(cx, |cx| {
                    let s = cx.c_select(a, x, y)?;
                    cx.c_bin(bop, s, z)
                })?;
                let mut stops = Vec::with_capacity(4);
                for id in [a, x, y, z] {
                    if id < before && !cx.is_const(id) && !stops.contains(&id) {
                        stops.push(id);
                    }
                }
                match super::finish_with(
                    r,
                    cx,
                    PassKind::Bitwise,
                    n,
                    e,
                    before,
                    &stops,
                    Fin::FINAL,
                    sel_exists,
                )? {
                    Step::Normal(_) => {}
                    done => return Ok(done),
                }
            }
        } else if tn.op == fn_.op
            && matches!(tn.op, OpCode::Zext | OpCode::Sext)
            && cx.wid(tn.a) == cx.wid(fn_.a)
        {
            let (x, y) = (tn.a, fn_.a);
            let sel_exists = cx
                .find(&crate::expr::Node::new(OpCode::Select, cx.wid(x), a, x, y))
                .is_some();
            let is_zext = tn.op == OpCode::Zext;
            let before = cx.len() as u32;
            let e = r.build(cx, |cx| {
                let s = cx.c_select(a, x, y)?;
                if is_zext {
                    cx.c_zext(s, node.width)
                } else {
                    cx.c_sext(s, node.width)
                }
            })?;
            let mut stops = Vec::with_capacity(3);
            for id in [a, x, y] {
                if id < before && !cx.is_const(id) && !stops.contains(&id) {
                    stops.push(id);
                }
            }
            match super::finish_with(
                r,
                cx,
                PassKind::Bitwise,
                n,
                e,
                before,
                &stops,
                Fin::FINAL,
                sel_exists,
            )? {
                Step::Normal(_) => {}
                done => return Ok(done),
            }
        } else if tn.op == fn_.op
            && let Some(sh_op) = match tn.op {
                OpCode::Shl => Some(BinOp::Shl),
                OpCode::LShr => Some(BinOp::LShr),
                OpCode::AShr => Some(BinOp::AShr),
                OpCode::RotL => Some(BinOp::RotL),
                OpCode::RotR => Some(BinOp::RotR),
                _ => None,
            }
            && tn.b == fn_.b
            && cx.is_const(tn.b)
        {
            let (x, y, sh) = (tn.a, fn_.a, tn.b);
            let sel_exists = cx
                .find(&crate::expr::Node::new(OpCode::Select, node.width, a, x, y))
                .is_some();
            let before = cx.len() as u32;
            let e = r.build(cx, |cx| {
                let s = cx.c_select(a, x, y)?;
                cx.c_bin(sh_op, s, sh)
            })?;
            let mut stops = Vec::with_capacity(4);
            for id in [a, x, y, sh] {
                if id < before && !cx.is_const(id) && !stops.contains(&id) {
                    stops.push(id);
                }
            }
            match super::finish_with(
                r,
                cx,
                PassKind::Bitwise,
                n,
                e,
                before,
                &stops,
                Fin::FINAL,
                sel_exists,
            )? {
                Step::Normal(_) => {}
                done => return Ok(done),
            }
        }
        let diamond = if tn.op == OpCode::Select && tn.b == f {
            Some((0u8, t, tn.a, tn.c, f))
        } else if tn.op == OpCode::Select && tn.c == f {
            Some((1u8, t, tn.a, tn.b, f))
        } else if fn_.op == OpCode::Select && fn_.c == t {
            Some((2u8, f, fn_.a, fn_.b, t))
        } else if fn_.op == OpCode::Select && fn_.b == t {
            Some((3u8, f, fn_.a, t, fn_.c))
        } else {
            None
        };
        if let Some((mode, inner_sel, b, arm1, arm2)) = diamond {
            let inner_once = if super::alone(r) {
                true
            } else {
                super::refresh_uses(r, cx)?;
                !r.life.dead.contains(inner_sel)
                    && r.life.live.uses(inner_sel) == Some(1)
                    && !r.life.live_roots.contains(&inner_sel)
            };
            let before = cx.len() as u32;
            let e = r.build(cx, |cx| {
                let g = match mode {
                    0 => {
                        let nb = cx.c_un(UnOp::Not, b)?;
                        cx.c_bin(BinOp::And, a, nb)?
                    }
                    1 => cx.c_bin(BinOp::And, a, b)?,
                    2 => {
                        let na = cx.c_un(UnOp::Not, a)?;
                        cx.c_bin(BinOp::And, na, b)?
                    }
                    _ => cx.c_bin(BinOp::Or, a, b)?,
                };
                cx.c_select(g, arm1, arm2)
            })?;
            let mut stops = Vec::with_capacity(4);
            for id in [a, b, arm1, arm2] {
                if id < before && !cx.is_const(id) && !stops.contains(&id) {
                    stops.push(id);
                }
            }
            let tie = cx.meta[n as usize].tree != u32::MAX
                && cx.meta[e as usize].tree < cx.meta[n as usize].tree;
            let slack = if tie && inner_once { 2 } else { u32::from(tie) };
            return super::finish_within(
                r,
                cx,
                PassKind::Bitwise,
                n,
                e,
                before,
                &stops,
                Fin::FINAL,
                slack,
            );
        }
    }
    if op == OpCode::Extract && cx.wid(n) == 1 && cx.node(n).b == 0 {
        return observed_low_bit(r, cx, n, cx.node(n).a);
    }
    if op == OpCode::Popcnt
        && let Some((x, mask, scale)) = broadcast(cx, cx.node(n).a)
        && let Some(copies) = broadcast_copies(r, cx, mask, scale)?
    {
        // Count before multiplying. Keeping a size tie exposes the original
        // field to popcount algebra, and a power-of-two count becomes a shift.
        let before = cx.len() as u32;
        let e = r.build(cx, |cx| {
            let field = cx.c_bin(BinOp::And, x, mask)?;
            let pop = cx.c_un(UnOp::Popcnt, field)?;
            let factor = cx.mk_const(&BitVec::wrapping_from_u64(
                cx.width_of(n),
                u64::from(copies),
            ))?;
            cx.c_bin(BinOp::Mul, pop, factor)
        })?;
        return super::finish_with(
            r,
            cx,
            PassKind::Bitwise,
            n,
            e,
            before,
            &[x],
            Fin::FINAL,
            true,
        );
    }
    if !bitwise_op(op) {
        return Ok(Step::Normal(Fin::FINAL));
    }
    // Reassociate `(x op c1) op c2 -> x op (c1 op c2)` for `op ∈ {And, Or, Xor}` even when
    // `x op c1` has other users (a 1-for-1 DAG size tie that strictly reduces tree depth and
    // unifies constant masks/flips across shared subexpressions).
    if let Some(bop) = match op {
        OpCode::And => Some(BinOp::And),
        OpCode::Or => Some(BinOp::Or),
        OpCode::Xor => Some(BinOp::Xor),
        _ => None,
    } {
        let node = cx.node(n);
        let outer = match (cx.const_val(node.a), cx.const_val(node.b)) {
            (None, Some(c2)) => Some((node.a, c2)),
            (Some(c2), None) => Some((node.b, c2)),
            _ => None,
        };
        if let Some((y, c2)) = outer {
            let yn = cx.node(y);
            if yn.op == op {
                let inner = match (cx.const_val(yn.a), cx.const_val(yn.b)) {
                    (None, Some(c1)) => Some((yn.a, c1)),
                    (Some(c1), None) => Some((yn.b, c1)),
                    _ => None,
                };
                if let Some((x, c1)) = inner {
                    let c = BitVec::bin_unchecked(bop, &c1, &c2);
                    let before = cx.len() as u32;
                    let kc = r.build(cx, |cx| cx.mk_const(&c))?;
                    let e = r.build(cx, |cx| cx.c_bin(bop, x, kc))?;
                    let mut stops = vec![x, kc];
                    stops.sort_unstable();
                    stops.dedup();
                    match super::finish_with(
                        r,
                        cx,
                        PassKind::Bitwise,
                        n,
                        e,
                        before,
                        &stops,
                        Fin::FINAL,
                        true,
                    )? {
                        Step::Normal(_) => {}
                        done => return Ok(done),
                    }
                }
            }
            // Homomorphic shift/rotate reassociation:
            // `sh(x bop c1, s) bop c2 -> sh(x, s) bop (sh(c1, s) bop c2)` for constant `s` and
            // `sh ∈ {Shl, LShr, RotL, RotR}`, folding the two constants across the shift/rotate.
            if let Some(sh_op) = match yn.op {
                OpCode::Shl => Some(BinOp::Shl),
                OpCode::LShr => Some(BinOp::LShr),
                OpCode::RotL => Some(BinOp::RotL),
                OpCode::RotR => Some(BinOp::RotR),
                _ => None,
            } && let Some(s_bv) = cx.const_val(yn.b)
            {
                let inner_n = cx.node(yn.a);
                if inner_n.op == op {
                    let inner_pair = match (cx.const_val(inner_n.a), cx.const_val(inner_n.b)) {
                        (None, Some(c1)) => Some((inner_n.a, c1)),
                        (Some(c1), None) => Some((inner_n.b, c1)),
                        _ => None,
                    };
                    if let Some((x, c1)) = inner_pair {
                        let sh_c1 = BitVec::bin_unchecked(sh_op, &c1, &s_bv);
                        let c_merged = BitVec::bin_unchecked(bop, &sh_c1, &c2);
                        let before = cx.len() as u32;
                        let e = r.build(cx, |cx| {
                            let sh_x = cx.c_bin(sh_op, x, yn.b)?;
                            let kc = cx.mk_const(&c_merged)?;
                            cx.c_bin(bop, sh_x, kc)
                        })?;
                        let mut stops = vec![x, yn.b];
                        stops.sort_unstable();
                        stops.dedup();
                        match super::finish_with(
                            r,
                            cx,
                            PassKind::Bitwise,
                            n,
                            e,
                            before,
                            &stops,
                            Fin::FINAL,
                            true,
                        )? {
                            Step::Normal(_) => {}
                            done => return Ok(done),
                        }
                    }
                }
            }
        }
    }
    let mut pre_fin = Fin::FINAL;
    // Redundant known-bit field splice: `(x & m) | c -> x` (and `(x & m) ^ c -> x` when `c & m == 0`,
    // including `zext<w>(trunc<k>(x)) | c -> x`) whenever `KnownBits(x)` proves every 1-bit of `c`
    // is already 1 in `x` and every cleared bit `~m & ~c` is already 0 in `x`.
    if matches!(op, OpCode::Or | OpCode::Xor)
        && r.hooks.is_none_or(|h| h.fold_known(cx, cx.handle(n)))
    {
        let node = cx.node(n);
        let const_side = match (cx.const_val(node.a), cx.const_val(node.b)) {
            (None, Some(c)) if !c.is_zero() => Some((node.a, c)),
            (Some(c), None) if !c.is_zero() => Some((node.b, c)),
            _ => None,
        };
        if let Some((masked_id, c)) = const_side {
            let mn = cx.node(masked_id);
            let w = cx.width_of(n);
            let xm = if mn.op == OpCode::And {
                match (cx.const_val(mn.a), cx.const_val(mn.b)) {
                    (None, Some(m)) => Some((mn.a, m)),
                    (Some(m), None) => Some((mn.b, m)),
                    _ => None,
                }
            } else if mn.op == OpCode::Zext {
                let en = cx.node(mn.a);
                if en.op == OpCode::Extract && en.b == 0 && cx.wid(en.a) == w.bits() {
                    Some((en.a, crate::facts::known::low_mask(w, u32::from(en.width))))
                } else {
                    None
                }
            } else {
                None
            };
            if let Some((x, m)) = xm
                && (op == OpCode::Or || crate::facts::known::bv_and(&c, &m).is_zero())
            {
                let (kb_opt, kfin) = super::known(r, cx, x)?;
                if let Some(kb) = kb_opt {
                    let ko_ok = crate::facts::known::bv_and(
                        &c,
                        &crate::facts::known::bv_not(&kb.known_one()),
                    )
                    .is_zero();
                    let cleared_zeros = crate::facts::known::bv_and(
                        &crate::facts::known::bv_not(&m),
                        &crate::facts::known::bv_not(&c),
                    );
                    let kz_ok = crate::facts::known::bv_and(
                        &cleared_zeros,
                        &crate::facts::known::bv_not(&kb.known_zero()),
                    )
                    .is_zero();
                    if ko_ok && kz_ok {
                        let before = cx.len() as u32;
                        match finish(r, cx, PassKind::Bitwise, n, x, before, &[x], kfin)? {
                            Step::Normal(f) => pre_fin = pre_fin.and(f),
                            done => return Ok(done),
                        }
                    } else {
                        pre_fin = pre_fin.and(kfin.unchanged());
                    }
                }
            }
        }
    }
    if matches!(op, OpCode::And | OpCode::Or) {
        let node = cx.node(n);
        let (na, nb) = (cx.node(node.a), cx.node(node.b));
        let shift_simp = if op == OpCode::And {
            if super::complementary_shift_disjoint(cx, node.a, node.b) {
                Some(None)
            } else if na.op == OpCode::Not && super::complementary_shift_disjoint(cx, na.a, node.b)
            {
                Some(Some(node.b))
            } else if nb.op == OpCode::Not && super::complementary_shift_disjoint(cx, node.a, nb.a)
            {
                Some(Some(node.a))
            } else {
                None
            }
        } else if na.op == OpCode::Not && super::complementary_shift_disjoint(cx, na.a, node.b) {
            Some(Some(node.a))
        } else if nb.op == OpCode::Not && super::complementary_shift_disjoint(cx, node.a, nb.a) {
            Some(Some(node.b))
        } else {
            None
        };
        if let Some(target) = shift_simp {
            let before = cx.len() as u32;
            let (e, stops): (u32, Vec<u32>) = match target {
                None => {
                    let z = BitVec::zero(cx.width_of(n));
                    (r.build(cx, |cx| cx.mk_const(&z))?, Vec::new())
                }
                Some(keep) => (keep, vec![keep]),
            };
            match finish(r, cx, PassKind::Bitwise, n, e, before, &stops, Fin::FINAL)? {
                Step::Normal(_) => {}
                done => return Ok(done),
            }
        }
        // Known-bits absorption on non-constant `And`/`Or`:
        // - `a | b == b` when `maybe_one(a) ⊆ known_one(b)` (and symmetrically)
        // - `a & b == 0` when `maybe_one(a) & maybe_one(b) == 0`
        // - `a & b == a` when `maybe_one(a) ⊆ known_one(b)` (and symmetrically)
        if cx.const_val(node.a).is_none() && cx.const_val(node.b).is_none() {
            let (kba_opt, fa) = super::known(r, cx, node.a)?;
            let (kbb_opt, fb) = super::known(r, cx, node.b)?;
            let kfin = fa.and(fb);
            if let (Some(kba), Some(kbb)) = (kba_opt, kbb_opt) {
                let ma = kba.maybe_one();
                let mb = kbb.maybe_one();
                let a_in_ob = crate::facts::known::bv_and(
                    &ma,
                    &crate::facts::known::bv_not(&kbb.known_one()),
                )
                .is_zero();
                let b_in_oa = crate::facts::known::bv_and(
                    &mb,
                    &crate::facts::known::bv_not(&kba.known_one()),
                )
                .is_zero();
                let absorbed = if op == OpCode::Or {
                    if a_in_ob {
                        Some(Some(node.b))
                    } else if b_in_oa {
                        Some(Some(node.a))
                    } else {
                        None
                    }
                } else if crate::facts::known::bv_and(&ma, &mb).is_zero() {
                    Some(None)
                } else if a_in_ob {
                    Some(Some(node.a))
                } else if b_in_oa {
                    Some(Some(node.b))
                } else {
                    None
                };
                if let Some(target) = absorbed {
                    let before = cx.len() as u32;
                    let (e, stops): (u32, Vec<u32>) = match target {
                        None => {
                            let z = BitVec::zero(cx.width_of(n));
                            (r.build(cx, |cx| cx.mk_const(&z))?, Vec::new())
                        }
                        Some(keep) => (keep, vec![keep]),
                    };
                    match finish(r, cx, PassKind::Bitwise, n, e, before, &stops, kfin)? {
                        Step::Normal(f) => pre_fin = pre_fin.and(f),
                        done => return Ok(done),
                    }
                } else {
                    pre_fin = pre_fin.and(kfin.unchanged());
                }
            } else {
                pre_fin = pre_fin.and(kfin.unchanged());
            }
        }
    }
    // Distribute same-mask `pext`/`pdep` over `&`, `|`, `^`:
    // `pext(a, m) op pext(b, m) => pext(a op b, m)` and `pdep(a, m) op pdep(b, m) => pdep(a op b, m)`.
    if matches!(op, OpCode::And | OpCode::Or | OpCode::Xor) {
        let node = cx.node(n);
        let (na, nb) = (cx.node(node.a), cx.node(node.b));
        if matches!(na.op, OpCode::Pext | OpCode::Pdep) && na.op == nb.op && na.b == nb.b {
            let p_op = if na.op == OpCode::Pext {
                BinOp::Pext
            } else {
                BinOp::Pdep
            };
            let b_op = op.as_bin().unwrap();
            let before = cx.len() as u32;
            let e = r.build(cx, |cx| {
                let inner = cx.c_bin(b_op, na.a, nb.a)?;
                cx.c_bin(p_op, inner, na.b)
            })?;
            let mut stops = vec![na.a, nb.a];
            if !cx.is_const(na.b) && !stops.contains(&na.b) {
                stops.push(na.b);
            }
            match finish(r, cx, PassKind::Bitwise, n, e, before, &stops, Fin::FINAL)? {
                Step::Normal(f) => pre_fin = pre_fin.and(f),
                done => return Ok(done),
            }
        }
    }
    // De Morgan push under a constant XOR:
    // `(~u & (v ^ k)) ^ c => (u | (v ^ ~k)) ^ ~c`, `(~u & ~v) ^ c => (u | v) ^ ~c`, and duals for `|`.
    if op == OpCode::Xor {
        let node = cx.node(n);
        let xor_pair = match (cx.const_val(node.a), cx.const_val(node.b)) {
            (None, Some(c)) => Some((node.a, c)),
            (Some(c), None) => Some((node.b, c)),
            _ => None,
        };
        if let Some((inner, c_bv)) = xor_pair {
            let inn = cx.node(inner);
            if matches!(inn.op, OpCode::And | OpCode::Or) {
                let dual = if inn.op == OpCode::And {
                    BinOp::Or
                } else {
                    BinOp::And
                };
                for (left, right) in [(inn.a, inn.b), (inn.b, inn.a)] {
                    let ln = cx.node(left);
                    if ln.op != OpCode::Not {
                        continue;
                    }
                    let u = ln.a;
                    let rn = cx.node(right);
                    let rhs_inv: Option<(u32, Option<BitVec>)> = if rn.op == OpCode::Not {
                        Some((rn.a, None))
                    } else if rn.op == OpCode::Xor {
                        match (cx.const_val(rn.a), cx.const_val(rn.b)) {
                            (None, Some(k)) => Some((rn.a, Some(crate::facts::known::bv_not(&k)))),
                            (Some(k), None) => Some((rn.b, Some(crate::facts::known::bv_not(&k)))),
                            _ => None,
                        }
                    } else {
                        None
                    };
                    if let Some((v, v_xor_opt)) = rhs_inv {
                        let nc = crate::facts::known::bv_not(&c_bv);
                        let before = cx.len() as u32;
                        let e = r.build(cx, |cx| {
                            let rhs = match v_xor_opt {
                                None => v,
                                Some(nk) if nk.is_zero() => v,
                                Some(nk) if nk.is_ones() => cx.c_un(UnOp::Not, v)?,
                                Some(nk) => {
                                    let nkc = cx.mk_const(&nk)?;
                                    cx.c_bin(BinOp::Xor, v, nkc)?
                                }
                            };
                            let comb = cx.c_bin(dual, u, rhs)?;
                            if nc.is_zero() {
                                Ok(comb)
                            } else if nc.is_ones() {
                                cx.c_un(UnOp::Not, comb)
                            } else {
                                let ncc = cx.mk_const(&nc)?;
                                cx.c_bin(BinOp::Xor, comb, ncc)
                            }
                        })?;
                        let mut stops = vec![u];
                        if v != u {
                            stops.push(v);
                        }
                        match finish(r, cx, PassKind::Bitwise, n, e, before, &stops, Fin::FINAL)? {
                            Step::Normal(f) => pre_fin = pre_fin.and(f),
                            done => return Ok(done),
                        }
                    }
                }
            }
        }
    }
    if op == OpCode::And {
        let node = cx.node(n);
        let one = |id| cx.const_val(id).and_then(|v| v.to_u64()) == Some(1);
        let word = if one(node.b) {
            Some(node.a)
        } else if one(node.a) {
            Some(node.b)
        } else {
            None
        };
        if let Some(word) = word {
            match observed_low_bit(r, cx, n, word)? {
                Step::Normal(f) => pre_fin = pre_fin.and(f),
                done => return Ok(done),
            }
        }
        // Single-run constant-mask `pext(x, m) & c_and` / `pdep(x, m) & c_and` lowering to a
        // single shift + mask when all surviving bits share one uniform bit shift delta.
        if node.width <= 64 {
            let full = u64::MAX >> (64 - node.width);
            let p_and = match (cx.const_val(node.a), cx.const_val(node.b)) {
                (None, Some(c)) => c.to_u64().map(|cv| (node.a, cv & full)),
                (Some(c), None) => c.to_u64().map(|cv| (node.b, cv & full)),
                _ => None,
            };
            if let Some((pid, c_and)) = p_and
                && c_and != 0
            {
                let pn = cx.node(pid);
                if matches!(pn.op, OpCode::Pext | OpCode::Pdep)
                    && let Some(m_val) = cx.const_val(pn.b).and_then(|v| v.to_u64())
                {
                    let m_val = m_val & full;
                    if pn.op == OpCode::Pext {
                        let pop = m_val.count_ones();
                        let out_mask = if pop == 0 {
                            0
                        } else if pop >= 64 {
                            u64::MAX
                        } else {
                            (1u64 << pop) - 1
                        };
                        let eff = c_and & out_mask;
                        if eff == 0 {
                            let before = cx.len() as u32;
                            let e = r.build(cx, |cx| cx.mk_const_u64(node.width, 0))?;
                            match finish(r, cx, PassKind::Bitwise, n, e, before, &[], Fin::FINAL)? {
                                Step::Normal(f) => pre_fin = pre_fin.and(f),
                                done => return Ok(done),
                            }
                        } else {
                            let mut delta: Option<u32> = None;
                            let mut uniform = true;
                            let mut rem_m = m_val;
                            let mut dst_bit = 0u32;
                            while rem_m != 0 {
                                let src_bit = rem_m.trailing_zeros();
                                rem_m &= rem_m - 1;
                                if (eff >> dst_bit) & 1 != 0 {
                                    let d = src_bit - dst_bit;
                                    match delta {
                                        None => delta = Some(d),
                                        Some(prev) if prev == d => {}
                                        _ => {
                                            uniform = false;
                                            break;
                                        }
                                    }
                                }
                                dst_bit += 1;
                            }
                            if uniform && let Some(d) = delta {
                                let before = cx.len() as u32;
                                let e = r.build(cx, |cx| {
                                    let shifted = if d == 0 {
                                        pn.a
                                    } else {
                                        let sh = cx.mk_const_u64(node.width, u64::from(d))?;
                                        cx.c_bin(BinOp::LShr, pn.a, sh)?
                                    };
                                    let mc = cx.mk_const_u64(node.width, eff)?;
                                    cx.c_bin(BinOp::And, shifted, mc)
                                })?;
                                match super::finish_with(
                                    r,
                                    cx,
                                    PassKind::Bitwise,
                                    n,
                                    e,
                                    before,
                                    &[pn.a],
                                    Fin::FINAL,
                                    true,
                                )? {
                                    Step::Normal(f) => pre_fin = pre_fin.and(f),
                                    done => return Ok(done),
                                }
                            }
                        }
                    } else {
                        let eff = m_val & c_and;
                        if eff == 0 {
                            let before = cx.len() as u32;
                            let e = r.build(cx, |cx| cx.mk_const_u64(node.width, 0))?;
                            match finish(r, cx, PassKind::Bitwise, n, e, before, &[], Fin::FINAL)? {
                                Step::Normal(f) => pre_fin = pre_fin.and(f),
                                done => return Ok(done),
                            }
                        } else {
                            let mut delta: Option<u32> = None;
                            let mut uniform = true;
                            let mut rem_m = m_val;
                            let mut src_bit = 0u32;
                            while rem_m != 0 {
                                let dst_bit = rem_m.trailing_zeros();
                                rem_m &= rem_m - 1;
                                if (eff >> dst_bit) & 1 != 0 {
                                    let d = dst_bit - src_bit;
                                    match delta {
                                        None => delta = Some(d),
                                        Some(prev) if prev == d => {}
                                        _ => {
                                            uniform = false;
                                            break;
                                        }
                                    }
                                }
                                src_bit += 1;
                            }
                            if uniform && let Some(d) = delta {
                                let before = cx.len() as u32;
                                let src_mask = eff >> d;
                                let e = r.build(cx, |cx| {
                                    let mc = cx.mk_const_u64(node.width, src_mask)?;
                                    let masked = cx.c_bin(BinOp::And, pn.a, mc)?;
                                    if d == 0 {
                                        Ok(masked)
                                    } else {
                                        let sh = cx.mk_const_u64(node.width, u64::from(d))?;
                                        cx.c_bin(BinOp::Shl, masked, sh)
                                    }
                                })?;
                                match super::finish_with(
                                    r,
                                    cx,
                                    PassKind::Bitwise,
                                    n,
                                    e,
                                    before,
                                    &[pn.a],
                                    Fin::FINAL,
                                    true,
                                )? {
                                    Step::Normal(f) => pre_fin = pre_fin.and(f),
                                    done => return Ok(done),
                                }
                            }
                        }
                    }
                }
            }
        }
        // `(a + c) & low_mask(k) -> a + (c & low_mask(k))` whenever `umax(a) + (c & low_mask(k)) <= low_mask(k)`
        // (no wrap past bit `k - 1`, so masking the sum is redundant once `c`'s upper bits are cleared).
        let add_and = match (cx.const_val(node.a), cx.const_val(node.b)) {
            (None, Some(m)) => Some((node.a, m)),
            (Some(m), None) => Some((node.b, m)),
            _ => None,
        };
        if let Some((inner, m_bv)) = add_and
            && !m_bv.is_zero()
            && !m_bv.is_ones()
            && cx.node(inner).op == OpCode::Add
        {
            let w = cx.width_of(n);
            let ones = crate::facts::known::count_ones(&m_bv);
            if m_bv == crate::facts::known::low_mask(w, ones) {
                let inn = cx.node(inner);
                let add_pair = match (cx.const_val(inn.a), cx.const_val(inn.b)) {
                    (None, Some(c)) => Some((inn.a, c)),
                    (Some(c), None) => Some((inn.b, c)),
                    _ => None,
                };
                if let Some((a, c_bv)) = add_pair {
                    let c_lo = crate::facts::known::bv_and(&c_bv, &m_bv);
                    if c_lo != c_bv {
                        let (fa_opt, f_a) = super::facts(r, cx, a)?;
                        if let Some(fa) = fa_opt {
                            let hi_a = fa.urange().hi();
                            let sum = BitVec::bin_unchecked(BinOp::Add, &hi_a, &c_lo);
                            let fits = BitVec::cmp_unchecked(crate::CmpOp::Ule, &hi_a, &sum)
                                && BitVec::cmp_unchecked(crate::CmpOp::Ule, &sum, &m_bv);
                            if fits {
                                let before = cx.len() as u32;
                                let e = r.build(cx, |cx| {
                                    if c_lo.is_zero() {
                                        Ok(a)
                                    } else {
                                        let kc = cx.mk_const(&c_lo)?;
                                        cx.c_bin(BinOp::Add, a, kc)
                                    }
                                })?;
                                match finish(r, cx, PassKind::Bitwise, n, e, before, &[a], f_a)? {
                                    Step::Normal(f) => pre_fin = pre_fin.and(f),
                                    done => return Ok(done),
                                }
                            } else {
                                pre_fin = pre_fin.and(f_a.unchanged());
                            }
                        } else {
                            pre_fin = pre_fin.and(f_a.unchanged());
                        }
                    }
                }
            }
        }
        // `(x | c_or) & c_and -> (x & (c_and & ~c_or)) | (c_or & c_and)` when `c_or & c_and != 0`.
        let or_and = match (cx.node(node.a).op, cx.const_val(node.b)) {
            (OpCode::Or, Some(c_and)) => Some((node.a, c_and)),
            _ => match (cx.node(node.b).op, cx.const_val(node.a)) {
                (OpCode::Or, Some(c_and)) => Some((node.b, c_and)),
                _ => None,
            },
        };
        if let Some((or_id, c_and)) = or_and {
            let on = cx.node(or_id);
            let or_pair = match (cx.const_val(on.a), cx.const_val(on.b)) {
                (None, Some(c_or)) => Some((on.a, c_or)),
                (Some(c_or), None) => Some((on.b, c_or)),
                _ => None,
            };
            if let Some((x, c_or)) = or_pair {
                let c_keep = BitVec::bin_unchecked(BinOp::And, &c_or, &c_and);
                let c_rem = BitVec::bin_unchecked(
                    BinOp::And,
                    &c_and,
                    &BitVec::un_unchecked(UnOp::Not, &c_or),
                );
                if !c_keep.is_zero() {
                    let before = cx.len() as u32;
                    let e = r.build(cx, |cx| {
                        let kc = cx.mk_const(&c_keep)?;
                        if c_rem.is_zero() {
                            Ok(kc)
                        } else {
                            let rc = cx.mk_const(&c_rem)?;
                            let xm = cx.c_bin(BinOp::And, x, rc)?;
                            cx.c_bin(BinOp::Or, xm, kc)
                        }
                    })?;
                    let stops = if c_rem.is_zero() { vec![] } else { vec![x] };
                    match super::finish_with(
                        r,
                        cx,
                        PassKind::Bitwise,
                        n,
                        e,
                        before,
                        &stops,
                        Fin::FINAL,
                        true,
                    )? {
                        Step::Normal(f) => pre_fin = pre_fin.and(f),
                        done => return Ok(done),
                    }
                }
            }
        }
        let not_const = match (cx.node(node.a).op, cx.const_val(node.b)) {
            (OpCode::Not, Some(c)) if !c.is_zero() && !c.is_ones() => Some((cx.node(node.a).a, c)),
            _ => match (cx.node(node.b).op, cx.const_val(node.a)) {
                (OpCode::Not, Some(c)) if !c.is_zero() && !c.is_ones() => {
                    Some((cx.node(node.b).a, c))
                }
                _ => None,
            },
        };
        if let Some((x, c)) = not_const {
            let (kb_opt, kfin) = super::known(r, cx, x)?;
            if let Some(kb) = kb_opt
                && BitVec::bin_unchecked(BinOp::Or, &kb.known_zero(), &c).is_ones()
            {
                let before = cx.len() as u32;
                let kc = r.build(cx, |cx| cx.mk_const(&c))?;
                let e = r.build(cx, |cx| cx.c_bin(BinOp::Xor, x, kc))?;
                let mut stops = vec![x];
                if kc < before {
                    stops.push(kc);
                }
                match super::finish_with(
                    r,
                    cx,
                    PassKind::Bitwise,
                    n,
                    e,
                    before,
                    &stops,
                    kfin,
                    true,
                )? {
                    Step::Normal(f) => pre_fin = pre_fin.and(f),
                    done => return Ok(done),
                }
            } else {
                pre_fin = pre_fin.and(kfin.unchanged());
            }
        }
    }
    // Canonicalize 1-bit Majority `(u & v) | ((u | v) & w)` (even when `u & v` is flattened
    // across `And` leaves, e.g. `(a & x & y) | (((x & y) | a) & c)`) to the 2-node canonical
    // `select(tri[1] ^ tri[2], tri[0], tri[1])` matching `core.select_idioms::select_by_xor_bit`.
    if op == OpCode::Or && cx.wid(n) == 1 {
        let node = cx.node(n);
        let and_leaves = |root: u32| -> Option<Vec<u32>> {
            let mut out = Vec::with_capacity(4);
            let mut st = vec![root];
            while let Some(cur) = st.pop() {
                if out.len() + st.len() > 8 {
                    return None;
                }
                let cn = cx.node(cur);
                if cn.op == OpCode::And {
                    st.push(cn.b);
                    st.push(cn.a);
                } else {
                    out.push(cur);
                }
            }
            out.sort_unstable();
            out.dedup();
            Some(out)
        };
        let mut maj_triple: Option<[u32; 3]> = None;
        for (conj_side, prod_side) in [(node.a, node.b), (node.b, node.a)] {
            let pn = cx.node(prod_side);
            if cx.node(conj_side).op != OpCode::And || pn.op != OpCode::And {
                continue;
            }
            for (or_child, w_child) in [(pn.a, pn.b), (pn.b, pn.a)] {
                let on = cx.node(or_child);
                if on.op != OpCode::Or {
                    continue;
                }
                let (u, v) = (on.a, on.b);
                if let (Some(cl), Some(mut ul), Some(vl)) =
                    (and_leaves(conj_side), and_leaves(u), and_leaves(v))
                {
                    ul.extend(vl);
                    ul.sort_unstable();
                    ul.dedup();
                    if cl == ul {
                        maj_triple = Some([u, v, w_child]);
                        break;
                    }
                }
            }
            if maj_triple.is_some() {
                break;
            }
        }
        if let Some(mut tri) = maj_triple {
            tri.sort_by(|&a, &b| cx.order(a, b));
            let before = cx.len() as u32;
            let e = if tri[0] == tri[1] {
                tri[0]
            } else if tri[1] == tri[2] {
                tri[1]
            } else {
                r.build(cx, |cx| {
                    let x = cx.c_bin(BinOp::Xor, tri[1], tri[2])?;
                    cx.c_select(x, tri[0], tri[1])
                })?
            };
            let mut stops = tri.to_vec();
            stops.sort_unstable();
            stops.dedup();
            match super::finish_with(
                r,
                cx,
                PassKind::Bitwise,
                n,
                e,
                before,
                &stops,
                Fin::FINAL,
                true,
            )? {
                Step::Normal(_) => {}
                done => return Ok(done),
            }
        }
    }
    if op == OpCode::Not {
        let inner = cx.node(cx.node(n).a);
        if inner.op == OpCode::Select
            && let (Some(c1), Some(c0)) = (cx.const_val(inner.b), cx.const_val(inner.c))
        {
            let before = cx.len() as u32;
            let e = r.build(cx, |cx| {
                let t = cx.mk_const(&BitVec::un_unchecked(UnOp::Not, &c1))?;
                let f = cx.mk_const(&BitVec::un_unchecked(UnOp::Not, &c0))?;
                cx.c_select(inner.a, t, f)
            })?;
            let stops = if inner.a < before && !cx.is_const(inner.a) {
                vec![inner.a]
            } else {
                Vec::new()
            };
            match super::finish_with(
                r,
                cx,
                PassKind::Bitwise,
                n,
                e,
                before,
                &stops,
                Fin::FINAL,
                true,
            )? {
                Step::Normal(f) => pre_fin = pre_fin.and(f),
                done => return Ok(done),
            }
        }
    }
    if matches!(op, OpCode::And | OpCode::Or | OpCode::Xor) {
        let node = cx.node(n);
        let (na, nb) = (cx.node(node.a), cx.node(node.b));
        let bin_op = op.as_bin().unwrap_or(BinOp::Or);
        if na.op == OpCode::Mul
            && nb.op == OpCode::Mul
            && let Some(step) = factor_broadcast(r, cx, n, bin_op)?
        {
            match step {
                Step::Normal(f) => pre_fin = pre_fin.and(f),
                done => return Ok(done),
            }
        }
        let cond_match = if na.op == OpCode::Select && nb.op == OpCode::Select {
            if na.a == nb.a {
                Some((nb.b, nb.c))
            } else if complementary_conds(cx, na.a, nb.a) {
                Some((nb.c, nb.b))
            } else {
                None
            }
        } else {
            None
        };
        if let Some((rhs_t, rhs_f)) = cond_match {
            let before = cx.len() as u32;
            let e = r.build(cx, |cx| {
                let t = cx.c_bin(bin_op, na.b, rhs_t)?;
                let f = cx.c_bin(bin_op, na.c, rhs_f)?;
                cx.c_select(na.a, t, f)
            })?;
            let mut stops = Vec::with_capacity(5);
            for id in [na.a, na.b, na.c, rhs_t, rhs_f] {
                if id < before && !cx.is_const(id) && !stops.contains(&id) {
                    stops.push(id);
                }
            }
            match super::finish_with(
                r,
                cx,
                PassKind::Bitwise,
                n,
                e,
                before,
                &stops,
                Fin::FINAL,
                true,
            )? {
                Step::Normal(f) => pre_fin = pre_fin.and(f),
                done => return Ok(done),
            }
        } else {
            let sel_const = if na.op == OpCode::Select
                && cx.is_const(na.b)
                && cx.is_const(na.c)
                && cx.is_const(node.b)
            {
                Some((na, node.b))
            } else if nb.op == OpCode::Select
                && cx.is_const(nb.b)
                && cx.is_const(nb.c)
                && cx.is_const(node.a)
            {
                Some((nb, node.a))
            } else {
                None
            };
            if let Some((sn, k)) = sel_const
                && let (Some(c1), Some(c0), Some(ck)) =
                    (cx.const_val(sn.b), cx.const_val(sn.c), cx.const_val(k))
            {
                let before = cx.len() as u32;
                let e = r.build(cx, |cx| {
                    let t = cx.mk_const(&BitVec::bin_unchecked(bin_op, &c1, &ck))?;
                    let f = cx.mk_const(&BitVec::bin_unchecked(bin_op, &c0, &ck))?;
                    cx.c_select(sn.a, t, f)
                })?;
                let stops = if sn.a < before && !cx.is_const(sn.a) {
                    vec![sn.a]
                } else {
                    Vec::new()
                };
                match super::finish_with(
                    r,
                    cx,
                    PassKind::Bitwise,
                    n,
                    e,
                    before,
                    &stops,
                    Fin::FINAL,
                    true,
                )? {
                    Step::Normal(f) => pre_fin = pre_fin.and(f),
                    done => return Ok(done),
                }
            }
        }
    }
    if matches!(op, OpCode::Or | OpCode::Xor) {
        let node = cx.node(n);
        if let Some(step) = merge_complementary_arms(r, cx, PassKind::Bitwise, n, node.a, node.b)? {
            match step {
                Step::Normal(f) => pre_fin = pre_fin.and(f),
                done => return Ok(done),
            }
        }
    }
    if op == OpCode::Or
        && let Some(step) = packed_lane_add(r, cx, n)?
    {
        match step {
            Step::Normal(f) => pre_fin = pre_fin.and(f),
            done => return Ok(done),
        }
    }
    let hoisted = match hoist_cast(r, cx, n)? {
        Step::Normal(f) => pre_fin.and(f),
        done => return Ok(done),
    };
    let hoisted = match rotation(r, cx, n)? {
        Step::Normal(f) => hoisted.and(f),
        done => return Ok(done),
    };
    let hoisted = if cx.node(n).op == OpCode::Xor {
        match masked_overlap(r, cx, n)? {
            Step::Normal(f) => hoisted.and(f),
            done => return Ok(done),
        }
    } else {
        hoisted
    };
    let Some((atoms, tt)) = info_of(r, cx, n)? else {
        if let Some(step) = super::invert::collapse_composed(r, cx, n, PassKind::Bitwise)? {
            return Ok(match step {
                Step::Normal(f) => Step::Normal(hoisted.and(f)),
                done => done,
            });
        }
        return Ok(Step::Normal(hoisted));
    };
    // More than three atoms (constants included): `n` is an atom itself, read first by classes
    // of bit positions, where the constants are not atoms.
    let first = if atoms == [n] {
        match masked_step(r, cx, n, false)? {
            Step::Normal(f) => match one_atom_step(r, cx, n)? {
                Step::Normal(g) => Step::Normal(f.and(g)),
                done => done,
            },
            done => done,
        }
    } else {
        match write(r, cx, n, &atoms, tt, Fin::FINAL)? {
            Step::Normal(f)
                if cx.node(n).children().any(|c| bitwise_op(cx.node(c).op))
                    && (cx.node(n).op == OpCode::Xor
                        || atoms.iter().any(|&a| {
                            cx.const_val(a)
                                .is_some_and(|v| !v.is_zero() && !v.is_ones())
                        })) =>
            {
                match masked_step(r, cx, n, true)? {
                    Step::Normal(g) => {
                        let nonconst = atoms
                            .iter()
                            .filter(|&&a| !bitwise_op(cx.node(a).op) && cx.const_val(a).is_none())
                            .count();
                        if nonconst <= 1 && atoms.len() >= 3 {
                            match one_atom_step(r, cx, n)? {
                                Step::Normal(h) => Step::Normal(f.and(g).and(h)),
                                done => done,
                            }
                        } else {
                            Step::Normal(f.and(g))
                        }
                    }
                    done => done,
                }
            }
            done => done,
        }
    };
    let mut fin = match first {
        Step::Normal(f) => f.and(hoisted),
        done => return Ok(done),
    };
    // An atom that is a bitwise region of its own may hide that `n` reads three atoms or fewer
    // below it (see the module notes); read over more than six, `n` is an atom again.
    if atoms.iter().any(|&a| wide_region_op(cx, a)) {
        let wide = wide_of(r, cx, n)?;
        if wide.atoms().len() <= 3 && wide.atoms() != atoms && wide.atoms() != [n] {
            match write(r, cx, n, wide.atoms(), wide.tt as u8, fin)? {
                Step::Normal(f) => fin = f,
                done => return Ok(done),
            }
        }
    }
    if let Some(step) = super::invert::collapse_composed(r, cx, n, PassKind::Bitwise)? {
        match step {
            Step::Normal(f) => fin = fin.and(f),
            done => return Ok(done),
        }
    }
    // A chain of `&` or `|` no table reads whole, its operands in order (see `sort_chain`).
    if !matches!(cx.node(n).op, OpCode::And | OpCode::Or) {
        return Ok(Step::Normal(fin));
    }
    Ok(match super::sort_chain(r, cx, PassKind::Bitwise, n)? {
        Step::Normal(f) => Step::Normal(fin.and(f)),
        done => done,
    })
}

/// Fold an `Or` or `Concat` of disjoint contiguous bit-lanes adding constants to one word `x`
/// (`((x + C_1) & M_1) | ((x + C_2) & M_2) | … | (x & M_0)` or slice `concat` equivalents where
/// each `C_i` has zero bits below `M_i`) into SWAR carry-barrier form
/// `((x & L) + K_L) ^ ((x & H) ^ K_H)` (or for 2-variable uniform SWAR `concat(x_i ± y_i)`:
/// `((x & ~H) + (y & ~H)) ^ ((x ^ y) & H)` and `((x | H) - (y & ~H)) ^ ((x ^ ~y) & H)`),
/// supporting full widths up to 512 bits.
pub(super) fn packed_lane_add(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
) -> Result<Option<Step>, Stop> {
    let wb = cx.wid(n);
    if !(4..=512).contains(&wb) {
        return Ok(None);
    }
    if r.chain_parent
        .get(&n)
        .is_some_and(|&p| matches!(cx.node(p).op, OpCode::Or | OpCode::Concat | OpCode::Zext))
    {
        return Ok(None);
    }
    if cx.node(n).op == OpCode::Concat
        && let Some(step) = packed_lane_bin(r, cx, n)?
    {
        return Ok(Some(step));
    }
    let w = cx.width_of(n);
    let mask_of = |w_cur: crate::Width, bits: u16| -> BitVec {
        crate::facts::known::low_mask(w_cur, u32::from(bits))
    };
    let shift_mask_to_root = |m_cur: &BitVec, bit_off: i32| -> Option<BitVec> {
        // Place `m_cur` at bit offset `bit_off` inside width `w`.
        let shifted = if bit_off >= 0 {
            let wide = if m_cur.width().bits() < wb {
                m_cur.zext(w).ok()?
            } else if m_cur.width().bits() > wb {
                m_cur.trunc(w).ok()?
            } else {
                *m_cur
            };
            crate::facts::known::bv_shl(&wide, bit_off as u32)
        } else {
            let s = (-bit_off) as u32;
            let shrunk = crate::facts::known::bv_lshr(m_cur, s);
            if shrunk.width().bits() < wb {
                shrunk.zext(w).ok()?
            } else if shrunk.width().bits() > wb {
                shrunk.trunc(w).ok()?
            } else {
                shrunk
            }
        };
        Some(shifted)
    };
    let mut stack: Vec<(u32, i32, BitVec)> = vec![(n, 0, BitVec::ones(w))];
    let mut base_id: Option<u32> = None;
    let mut active_inverted: Option<bool> = None;
    let mut add_lanes: Vec<(BitVec, BitVec, u32, u32)> = Vec::new();
    let mut passthrough: Vec<(bool, BitVec, BitVec)> = Vec::new();
    let mut visited = 0usize;
    while let Some((cur, bit_off, m)) = stack.pop() {
        let cw = cx.wid(cur);
        if cw == 0 || cw > 512 {
            return Ok(None);
        }
        let w_cur = cx.width_of(cur);
        let m = if m.width() == w_cur {
            m
        } else if m.width().bits() > cw {
            let Ok(t) = m.trunc(w_cur) else {
                return Ok(None);
            };
            t
        } else {
            let Ok(z) = m.zext(w_cur) else {
                return Ok(None);
            };
            z
        };
        if m.is_zero() {
            continue;
        }
        visited += 1;
        if visited > 128 {
            return Ok(None);
        }
        let cn = cx.node(cur);
        match cn.op {
            OpCode::Or => {
                stack.push((cn.b, bit_off, m));
                stack.push((cn.a, bit_off, m));
                continue;
            }
            OpCode::Concat => {
                let lw = cx.wid(cn.b);
                let hw = cx.wid(cn.a);
                let Ok(m_lo) = m.extract(0, cx.width_of(cn.b)) else {
                    return Ok(None);
                };
                let Ok(m_hi) = m.extract(lw, cx.width_of(cn.a)) else {
                    return Ok(None);
                };
                let _ = hw;
                stack.push((cn.b, bit_off, m_lo));
                stack.push((cn.a, bit_off + i32::from(lw), m_hi));
                continue;
            }
            OpCode::Extract => {
                let sw = cx.wid(cn.a);
                if sw > 512 {
                    return Ok(None);
                }
                let lo = cn.b;
                let w_src = cx.width_of(cn.a);
                let Ok(m_wide) = m.zext(w_src) else {
                    return Ok(None);
                };
                stack.push((
                    cn.a,
                    bit_off - lo as i32,
                    crate::facts::known::bv_shl(&m_wide, lo),
                ));
                continue;
            }
            OpCode::Zext => {
                let sw = cx.wid(cn.a);
                let Ok(m_s) = m.extract(0, cx.width_of(cn.a)) else {
                    return Ok(None);
                };
                let _ = sw;
                stack.push((cn.a, bit_off, m_s));
                continue;
            }
            OpCode::And => {
                if let Some(c) = cx.const_val(cn.b) {
                    stack.push((cn.a, bit_off, crate::facts::known::bv_and(&m, &c)));
                    continue;
                }
                if let Some(c) = cx.const_val(cn.a) {
                    stack.push((cn.b, bit_off, crate::facts::known::bv_and(&m, &c)));
                    continue;
                }
            }
            OpCode::Shl => {
                if let Some(s) = cx.const_val(cn.b).and_then(|v| v.to_u64())
                    && s < u64::from(cw)
                {
                    stack.push((
                        cn.a,
                        bit_off + s as i32,
                        crate::facts::known::bv_lshr(&m, s as u32),
                    ));
                    continue;
                }
            }
            OpCode::LShr => {
                if let Some(s) = cx.const_val(cn.b).and_then(|v| v.to_u64())
                    && s < u64::from(cw)
                {
                    stack.push((
                        cn.a,
                        bit_off - s as i32,
                        crate::facts::known::bv_shl(&m, s as u32),
                    ));
                    continue;
                }
            }
            _ => {}
        }
        let set_base = |base_id: &mut Option<u32>, x: u32| -> bool {
            match *base_id {
                None => {
                    *base_id = Some(x);
                    true
                }
                Some(prev) => prev == x,
            }
        };
        // Also recognize narrow per-lane arithmetic `extract<bit_off, cw>(base) + c` inside `Concat`.
        let peel_narrow_base = |cx: &Context, id: u32, off: i32, len: u16| -> Option<u32> {
            if off == 0 && len == wb {
                return Some(id);
            }
            if off < 0 {
                return None;
            }
            let en = cx.node(id);
            if en.op == OpCode::Extract
                && en.width == len
                && en.b == off as u32
                && cx.wid(en.a) == wb
            {
                Some(en.a)
            } else {
                None
            }
        };
        let as_add = match cn.op {
            OpCode::Add => match (cx.const_val(cn.a), cx.const_val(cn.b)) {
                (None, Some(c)) => Some((cn.a, false, c)),
                (Some(c), None) => Some((cn.b, false, c)),
                _ => None,
            },
            OpCode::Sub => match (cx.const_val(cn.a), cx.const_val(cn.b)) {
                (None, Some(c)) => Some((cn.a, false, BitVec::un_unchecked(UnOp::Neg, &c))),
                (Some(k), None) => Some((
                    cn.b,
                    true,
                    BitVec::bin_unchecked(BinOp::Add, &k, &BitVec::one(w_cur)),
                )),
                _ => None,
            },
            _ => None,
        };
        if let Some((raw_x, inv, c_cur)) = as_add {
            let Some(x) = peel_narrow_base(cx, raw_x, bit_off, cw) else {
                return Ok(None);
            };
            let Some(m_root) = shift_mask_to_root(&m, bit_off) else {
                return Ok(None);
            };
            let Some(c_root) = shift_mask_to_root(&c_cur, bit_off) else {
                return Ok(None);
            };
            let tz = crate::facts::known::trailing_zeros(&m_root);
            let lz = crate::facts::known::leading_zeros(&m_root);
            let span = u32::from(wb) - lz - tz;
            let contig = crate::facts::known::bv_shl(&mask_of(w, span as u16), tz);
            if m_root != contig {
                return Ok(None);
            }
            let low = mask_of(w, tz as u16);
            if !crate::facts::known::bv_and(&c_root, &low).is_zero() || !set_base(&mut base_id, x) {
                return Ok(None);
            }
            let cm = crate::facts::known::bv_and(&c_root, &m_root);
            if cm.is_zero() || span == 1 {
                passthrough.push((inv, m_root, cm));
            } else {
                if let Some(prev_inv) = active_inverted {
                    if prev_inv != inv {
                        return Ok(None);
                    }
                } else {
                    active_inverted = Some(inv);
                }
                add_lanes.push((m_root, cm, tz, tz + span));
            }
            continue;
        }
        let (raw_x, inv, xor_cur) = match cn.op {
            OpCode::Not => (cn.a, true, BitVec::zero(w_cur)),
            OpCode::Xor => match (cx.const_val(cn.a), cx.const_val(cn.b)) {
                (None, Some(c)) => (cn.a, false, crate::facts::known::bv_and(&c, &m)),
                (Some(c), None) => (cn.b, false, crate::facts::known::bv_and(&c, &m)),
                _ => (cur, false, BitVec::zero(w_cur)),
            },
            _ => (cur, false, BitVec::zero(w_cur)),
        };
        let Some(x) = peel_narrow_base(cx, raw_x, bit_off, cw) else {
            return Ok(None);
        };
        let Some(m_root) = shift_mask_to_root(&m, bit_off) else {
            return Ok(None);
        };
        let Some(xc_root) = shift_mask_to_root(&xor_cur, bit_off) else {
            return Ok(None);
        };
        if !set_base(&mut base_id, x) {
            return Ok(None);
        }
        passthrough.push((inv, m_root, xc_root));
    }
    let Some(base) = base_id else {
        return Ok(None);
    };
    if add_lanes.len() < 2 {
        return Ok(None);
    }
    let use_not = active_inverted.unwrap_or(false);
    let mut claimed = BitVec::zero(w);
    let mut mask_l = BitVec::zero(w);
    let mut konst_l = BitVec::zero(w);
    let mut mask_h = BitVec::zero(w);
    let mut konst_h = BitVec::zero(w);
    for (m, cm, _, hi) in &add_lanes {
        if !crate::facts::known::bv_and(&claimed, m).is_zero() {
            return Ok(None);
        }
        claimed = crate::facts::known::bv_or(&claimed, m);
        let msb = crate::facts::known::bv_shl(&BitVec::one(w), hi - 1);
        let lo_m = crate::facts::known::bv_xor(m, &msb);
        mask_l = crate::facts::known::bv_or(&mask_l, &lo_m);
        konst_l = crate::facts::known::bv_or(&konst_l, &crate::facts::known::bv_and(cm, &lo_m));
        mask_h = crate::facts::known::bv_or(&mask_h, &msb);
        konst_h = crate::facts::known::bv_or(&konst_h, &crate::facts::known::bv_and(cm, &msb));
    }
    for (inv, m, xc) in &passthrough {
        if !crate::facts::known::bv_and(&claimed, m).is_zero() {
            return Ok(None);
        }
        claimed = crate::facts::known::bv_or(&claimed, m);
        mask_h = crate::facts::known::bv_or(&mask_h, m);
        let flip = if *inv != use_not { *m } else { BitVec::zero(w) };
        let term = crate::facts::known::bv_and(&crate::facts::known::bv_xor(xc, &flip), m);
        konst_h = crate::facts::known::bv_or(&konst_h, &term);
    }
    let before = cx.len() as u32;
    let e = r.build(cx, |cx| {
        let u = if use_not {
            cx.c_un(UnOp::Not, base)?
        } else {
            base
        };
        let ml = cx.mk_const(&mask_l)?;
        let kl = cx.mk_const(&konst_l)?;
        let mh = cx.mk_const(&mask_h)?;
        let kh = cx.mk_const(&konst_h)?;
        let ul = cx.c_bin(BinOp::And, u, ml)?;
        let sum_l = cx.c_bin(BinOp::Add, ul, kl)?;
        let uh = cx.c_bin(BinOp::And, u, mh)?;
        let xor_h = cx.c_bin(BinOp::Xor, uh, kh)?;
        cx.c_bin(BinOp::Xor, sum_l, xor_h)
    })?;
    let stops = if base < before && !cx.is_const(base) {
        vec![base]
    } else {
        Vec::new()
    };
    finish(r, cx, PassKind::Bitwise, n, e, before, &stops, Fin::FINAL).map(Some)
}

/// Folds 2-variable uniform SWAR lane arithmetic `concat(extract_i(x) ± extract_i(y), ...)`
/// across `N >= 3` uniform lanes of width `L >= 2` (up to 512 bits) into carry-barrier form:
/// - Add: `((x & ~H) + (y & ~H)) ^ ((x ^ y) & H)`
/// - Sub: `((x | H) - (y & ~H)) ^ ((x ^ ~y) & H)`
fn packed_lane_bin(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Option<Step>, Stop> {
    let wb = cx.wid(n);
    let w = cx.width_of(n);
    // Flatten `Concat` chain LSB-first.
    let mut lanes: Vec<(u32, u16, u16)> = Vec::new();
    let mut stack: Vec<(u32, u16)> = vec![(n, 0)];
    while let Some((cur, off)) = stack.pop() {
        let cn = cx.node(cur);
        if cn.op == OpCode::Concat {
            let lw = cx.wid(cn.b);
            stack.push((cn.a, off + lw));
            stack.push((cn.b, off));
        } else {
            lanes.push((cur, off, cx.wid(cur)));
            if lanes.len() > 64 {
                return Ok(None);
            }
        }
    }
    if lanes.len() < 3 {
        return Ok(None);
    }
    let lane_w = lanes[0].2;
    if lane_w < 2 || lanes.iter().any(|&(_, _, lw)| lw != lane_w) {
        return Ok(None);
    }
    // Unwrap `trunc<L>(x ± y)` (`Extract(Add|Sub(x, y), 0, L)`) at lane 0, which rules/casts fold
    // `extract<0, L>(x) ± extract<0, L>(y)` into.
    let unwrap_lane = |cx: &Context,
                       lane_node: u32,
                       off: u16,
                       lw: u16|
     -> Option<(OpCode, u32, u32)> {
        let ln = cx.node(lane_node);
        if off == 0 && ln.op == OpCode::Extract && ln.b == 0 && ln.width == lw && cx.wid(ln.a) == wb
        {
            let inner = cx.node(ln.a);
            if matches!(inner.op, OpCode::Add | OpCode::Sub) {
                return Some((inner.op, inner.a, inner.b));
            }
        }
        if !matches!(ln.op, OpCode::Add | OpCode::Sub) {
            return None;
        }
        let extract_src = |id: u32| -> Option<u32> {
            let en = cx.node(id);
            if en.op == OpCode::Extract
                && en.width == lw
                && en.b == u32::from(off)
                && cx.wid(en.a) == wb
            {
                Some(en.a)
            } else {
                None
            }
        };
        Some((ln.op, extract_src(ln.a)?, extract_src(ln.b)?))
    };
    let Some((first_op, _, _)) = unwrap_lane(cx, lanes[0].0, lanes[0].1, lanes[0].2) else {
        return Ok(None);
    };
    let is_sub = first_op == OpCode::Sub;
    let mut x_id: Option<u32> = None;
    let mut y_id: Option<u32> = None;
    for &(lane_node, off, lw) in &lanes {
        let Some((op, sa, sb)) = unwrap_lane(cx, lane_node, off, lw) else {
            return Ok(None);
        };
        if op != first_op {
            return Ok(None);
        }
        match (x_id, y_id) {
            (None, None) => {
                x_id = Some(sa);
                y_id = Some(sb);
            }
            (Some(x), Some(y)) => {
                if (sa == x && sb == y) || (!is_sub && sa == y && sb == x) {
                    continue;
                }
                return Ok(None);
            }
            _ => return Ok(None),
        }
    }
    let (Some(x), Some(y)) = (x_id, y_id) else {
        return Ok(None);
    };
    if x == y {
        return Ok(None);
    }
    // Build lane-MSB mask `H`.
    let mut h_mask = BitVec::zero(w);
    let mut bit = u32::from(lane_w) - 1;
    while bit < u32::from(wb) {
        h_mask =
            crate::facts::known::bv_or(&h_mask, &crate::facts::known::bv_shl(&BitVec::one(w), bit));
        bit += u32::from(lane_w);
    }
    let l_mask = crate::facts::known::bv_not(&h_mask);
    let before = cx.len() as u32;
    let e = r.build(cx, |cx| {
        let h = cx.mk_const(&h_mask)?;
        let l = cx.mk_const(&l_mask)?;
        let yl = cx.c_bin(BinOp::And, y, l)?;
        if !is_sub {
            let xl = cx.c_bin(BinOp::And, x, l)?;
            let sum_l = cx.c_bin(BinOp::Add, xl, yl)?;
            let xy = cx.c_bin(BinOp::Xor, x, y)?;
            let hi = cx.c_bin(BinOp::And, xy, h)?;
            cx.c_bin(BinOp::Xor, sum_l, hi)
        } else {
            let xh = cx.c_bin(BinOp::Or, x, h)?;
            let diff_l = cx.c_bin(BinOp::Sub, xh, yl)?;
            let not_y = cx.c_un(UnOp::Not, y)?;
            let xny = cx.c_bin(BinOp::Xor, x, not_y)?;
            let hi = cx.c_bin(BinOp::And, xny, h)?;
            cx.c_bin(BinOp::Xor, diff_l, hi)
        }
    })?;
    let mut stops = Vec::with_capacity(2);
    if x < before && !cx.is_const(x) {
        stops.push(x);
    }
    if y < before && !cx.is_const(y) && !stops.contains(&y) {
        stops.push(y);
    }
    finish(r, cx, PassKind::Bitwise, n, e, before, &stops, Fin::FINAL).map(Some)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `tt` over `from` as a table over `to`, entry by entry.
    fn reference(tt: u64, from: &[u32], to: &[u32]) -> u64 {
        (0..64).fold(0, |out, i| {
            let j = from.iter().enumerate().fold(0, |j, (k, a)| {
                let p = to.iter().position(|b| b == a).unwrap();
                j | ((i >> p) & 1) << k
            });
            out | ((tt >> j) & 1) << i
        })
    }

    /// A random table over `m` variables (its entries repeating past them).
    fn table(state: &mut u64, m: usize) -> u64 {
        *state ^= *state << 13;
        *state ^= *state >> 7;
        *state ^= *state << 17;
        (0..64).fold(0, |out, i| out | ((*state >> (i % (1 << m))) & 1) << i)
    }

    /// The atoms of subset `s` of `ids`.
    fn subset(ids: &[u32], s: usize) -> Vec<u32> {
        (0..ids.len())
            .filter(|k| s >> k & 1 == 1)
            .map(|k| ids[k])
            .collect()
    }

    #[test]
    fn wide_tables_move_between_atom_sets() {
        let ids = [3, 5, 8, 9, 12, 20];
        let mut state = 0x7769_6465;
        for big in 0..64usize {
            let to = subset(&ids, big);
            // Every subset of `to`, with tables over it.
            for small in (0..64usize).filter(|s| s & !big == 0) {
                let from = subset(&ids, small);
                for _ in 0..4 {
                    let tt = table(&mut state, from.len());
                    assert_eq!(
                        remap_wide(tt, &from, &to),
                        reference(tt, &from, &to),
                        "{from:?} -> {to:?}, {tt:#x}"
                    );
                }
            }
            // A table over all six that reads exactly `to`: pruning finds `to`, and its table.
            let mut tt = table(&mut state, to.len());
            while (0..to.len()).any(|k| {
                let (v, s) = (WIDE_VARS[k], 1u32 << k);
                (tt & v) >> s | (tt & !v) << s == tt
            }) {
                tt = table(&mut state, to.len());
            }
            let p = prune_wide(&ids, reference(tt, &to, &ids));
            assert_eq!(p.atoms(), &to[..]);
            assert_eq!(p.tt, tt, "{to:?}");
        }
    }
}

/// The pass's state for a call.
#[derive(Default)]
pub(crate) struct State {
    /// The bitwise pass's truth tables, per node.
    pub(crate) info: crate::hash::IdMap<u32, Info>,
    /// The bitwise pass's tables over up to six atoms, per node (read where three hide some).
    pub(crate) wide: crate::hash::IdMap<u32, Wide>,
    /// Nodes whose bitwise region is beyond the bitwise pass's reading with constants (see
    /// `pass::bitwise`): so is every region above them.
    pub(crate) beyond: crate::hash::IdMap<u32, ()>,
    /// Candidate `(root, dominator)` pairs already tested for value-level inverse composition.
    pub(crate) composed_tried: crate::hash::IdMap<(u32, u32), ()>,
}
