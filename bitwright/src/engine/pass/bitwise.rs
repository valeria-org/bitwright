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

mod lanes;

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

/// Read several words over the same (at most three) atoms. The roots
/// already processed keep their atom indices when a later root adds an
/// atom, since unused truth-table dimensions repeat.
pub(super) fn joint_tables(
    r: &mut Runner<'_, '_>,
    cx: &Context,
    roots: &[u32],
) -> Result<Option<(usize, Vec<u8>)>, Stop> {
    if !roots.iter().any(|&x| bitwise_op(cx.node(x).op)) {
        return Ok(None);
    }
    let mut atoms = Vec::new();
    let mut tables = Vec::with_capacity(roots.len());
    for &root in roots {
        let Some((vars, tt)) = info_of(r, cx, root)? else {
            return Ok(None);
        };
        for &v in &vars {
            if !atoms.contains(&v) {
                if atoms.len() == 3 {
                    return Ok(None);
                }
                atoms.push(v);
            }
        }
        tables.push(remap(tt, &vars, &atoms));
    }
    Ok(Some((1 << atoms.len(), tables)))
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

/// Align both tables, treating shared atoms as the very same variable.
fn align_wide(a: Wide, b: Wide, atoms: &mut [u32; 2 * WIDE]) -> Option<(&[u32], u64, u64)> {
    // The operands' atoms merged, in index order.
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
        return None;
    }
    let atoms = &atoms[..n];
    Some((
        atoms,
        remap_wide(a.tt, a.atoms(), atoms),
        remap_wide(b.tt, b.atoms(), atoms),
    ))
}

/// Whether the set bits of one word are a subset of the other's in either
/// direction. Independent opaque inputs only make the test more conservative.
pub(super) fn inclusion(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    x: u32,
    y: u32,
) -> Result<(bool, bool), Stop> {
    if !wide_region_op(cx, x) && !wide_region_op(cx, y) {
        return Ok((false, false));
    }
    let a = wide_of(r, cx, x)?;
    let b = wide_of(r, cx, y)?;
    let mut support = [0; 2 * WIDE];
    let Some((atoms, tx, ty)) = align_wide(a, b, &mut support) else {
        return Ok((false, false));
    };
    let direct = (tx & !ty == 0, ty & !tx == 0);
    // Two masks need not realize all four bit pairs. On a miss, use the
    // existing column partition to check just the combinations they admit.
    if !direct.0
        && !direct.1
        && atoms.iter().filter(|&&id| cx.is_const(id)).nth(1).is_some()
        && let Some(m) = masked(r, cx, &[x, y])?
    {
        return Ok((
            m.classes.iter().all(|(_, t)| t[0] & !t[1] == 0),
            m.classes.iter().all(|(_, t)| t[1] & !t[0] == 0),
        ));
    }
    Ok(direct)
}

/// The wide description of bitwise node `i` from its operands' (`b` is `a` for `~`); over more
/// than [`WIDE`] atoms, `i` is an atom.
fn wide_op(r: &Runner<'_, '_>, cx: &Context, i: u32, a: Wide, b: Wide) -> Wide {
    let mut merged = [0u32; 2 * WIDE];
    let Some((atoms, ta, tb)) = align_wide(a, b, &mut merged) else {
        return wide_leaf(r, cx, i);
    };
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
    // Only canonical_cmp_leaf consults live uses. A multi-bit region
    // never descends into a predicate.
    if cx.wid(root) == 1 && !super::alone(r) {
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
    // `(op, src_width, extract_lo)`
    let mut kind: Option<(OpCode, crate::Width, u16)> = None;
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
                let tag = (node.op, wa, 0u16);
                match kind {
                    Some(k) if k != tag => return Ok(Step::Normal(Fin::FINAL)),
                    _ => kind = Some(tag),
                }
                casts += 1;
                narrow.push(node.a);
            }
            OpCode::Extract => {
                let wa = cx.width_of(node.a);
                let tag = (OpCode::Extract, wa, node.b as u16);
                match kind {
                    Some(k) if k != tag => return Ok(Step::Normal(Fin::FINAL)),
                    _ => kind = Some(tag),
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
    let Some((k, w, ex_lo)) = kind else {
        return Ok(Step::Normal(Fin::FINAL));
    };
    if k == OpCode::Extract {
        if casts < 2 {
            return Ok(Step::Normal(Fin::FINAL));
        }
        r.meter.charge(Counter::PassWork, order.len() as u64)?;
        let before = cx.len() as u32;
        let mut wide_map: crate::hash::IdMap<u32, u32> = crate::hash::IdMap::default();
        for &i in &seen {
            let li = cx.node(i);
            if let Some(c) = cx.const_val(i) {
                let shifted = crate::facts::known::bv_shl(
                    &c.zext(w).map_err(|e| Stop::Error(e.into()))?,
                    u32::from(ex_lo),
                );
                wide_map.insert(i, r.build(cx, |cx| cx.mk_const(&shifted))?);
            } else if li.op == OpCode::Extract {
                wide_map.insert(i, li.a);
            }
        }
        for &i in &order {
            let li = cx.node(i);
            let a = wide_map[&li.a];
            let v = if li.op == OpCode::Not {
                r.build(cx, |cx| cx.c_un(UnOp::Not, a))?
            } else {
                let bin = li.op.as_bin().unwrap_or(BinOp::And);
                let b = wide_map[&li.b];
                r.build(cx, |cx| cx.c_bin(bin, a, b))?
            };
            wide_map.insert(i, v);
        }
        let wide_raw = wide_map[&n];
        let mut f = wide_raw;
        let mut stops = narrow;
        if bitwise_op(cx.node(f).op)
            && let Some(m) = masked_with(r, cx, &[f], false)?
            && !m.atoms.is_empty()
            && m.classes.len() == 1
        {
            for &a in &m.atoms {
                if a < before {
                    stops.push(a);
                }
            }
            f = emit(r, cx, m.classes[0].1[0], &m.atoms)?;
        }
        // Only hoist `Extract` when the wide bitwise tree actually simplified (e.g. shared
        // subterms cancelled across the extract); otherwise preserve the narrower bitwise ops.
        if f == wide_raw {
            super::discard(r, cx, before);
            return Ok(Step::Normal(Fin::FINAL));
        }
        let e = r.build(cx, |cx| cx.c_extract(f, ex_lo, u.bits()))?;
        stops.sort_unstable();
        stops.dedup();
        return super::finish_with(
            r,
            cx,
            PassKind::Bitwise,
            n,
            e,
            before,
            &stops,
            Fin::FINAL,
            true,
        );
    }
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
    // A word written lane by lane is a packed byte adder (see `lanes`).
    #[cfg(feature = "prove")]
    if let Some(step) = super::lanes::step(r, cx, n)? {
        let Step::Normal(lanes) = step else {
            return Ok(step);
        };
        return Ok(match regions(r, cx, n)? {
            Step::Normal(fin) => Step::Normal(fin.and(lanes)),
            step => step,
        });
    }
    regions(r, cx, n)
}

/// [`step`] past the lane reading.
fn regions(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Step, Stop> {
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
        } else if an.op == OpCode::Or && fn_.op == OpCode::Select {
            if fn_.a == an.a || fn_.a == an.b {
                Some((t, fn_.c))
            } else if complementary_conds(cx, fn_.a, an.a) || complementary_conds(cx, fn_.a, an.b) {
                Some((t, fn_.b))
            } else {
                None
            }
        } else if an.op == OpCode::And && tn.op == OpCode::Select {
            if tn.a == an.a || tn.a == an.b {
                Some((tn.b, f))
            } else if complementary_conds(cx, tn.a, an.a) || complementary_conds(cx, tn.a, an.b) {
                Some((tn.c, f))
            } else {
                None
            }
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
        // Reassociate nested `Select` with compound `Or`/`And` guard to eliminate the boolean op:
        // - `select(x | y, select(y, A, B), C) -> select(y, A, select(x, B, C))`
        // - `select(x & y, A, select(y, B, C)) -> select(y, select(x, A, B), C)`
        // (and symmetric / complementary-condition variants). Strictly shrinks the tree by 1.
        let reassoc = if an.op == OpCode::Or && tn.op == OpCode::Select {
            let (x, y, d, a_arm, b_arm, c_arm) = (an.a, an.b, tn.a, tn.b, tn.c, f);
            if d == y {
                Some((true, y, a_arm, x, b_arm, c_arm))
            } else if d == x {
                Some((true, x, a_arm, y, b_arm, c_arm))
            } else if complementary_conds(cx, d, y) {
                Some((true, y, b_arm, x, a_arm, c_arm))
            } else if complementary_conds(cx, d, x) {
                Some((true, x, b_arm, y, a_arm, c_arm))
            } else {
                None
            }
        } else if an.op == OpCode::And && fn_.op == OpCode::Select {
            let (x, y, a_arm, d, b_arm, c_arm) = (an.a, an.b, t, fn_.a, fn_.b, fn_.c);
            if d == y {
                Some((false, y, c_arm, x, a_arm, b_arm))
            } else if d == x {
                Some((false, x, c_arm, y, a_arm, b_arm))
            } else if complementary_conds(cx, d, y) {
                Some((false, y, b_arm, x, a_arm, c_arm))
            } else if complementary_conds(cx, d, x) {
                Some((false, x, b_arm, y, a_arm, c_arm))
            } else {
                None
            }
        } else {
            None
        };
        if let Some((inner_on_false, outer_c, outer_leaf, inner_c, inner_t, inner_f)) = reassoc {
            let before = cx.len() as u32;
            let e = r.build(cx, |cx| {
                let inner = cx.c_select(inner_c, inner_t, inner_f)?;
                if inner_on_false {
                    cx.c_select(outer_c, outer_leaf, inner)
                } else {
                    cx.c_select(outer_c, inner, outer_leaf)
                }
            })?;
            let mut stops = Vec::with_capacity(5);
            for id in [outer_c, outer_leaf, inner_c, inner_t, inner_f] {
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
            let negate_bool = |cx: &mut Context, cond: u32| -> Result<(u32, bool), crate::Error> {
                use crate::ops::CmpOp;
                let cn = cx.node(cond);
                let inv = match cn.op {
                    OpCode::Not => return Ok((cn.a, true)),
                    OpCode::Eq => cx.c_cmp(CmpOp::Ne, cn.a, cn.b)?,
                    OpCode::Ne => cx.c_cmp(CmpOp::Eq, cn.a, cn.b)?,
                    OpCode::Ult => cx.c_cmp(CmpOp::Ule, cn.b, cn.a)?,
                    OpCode::Ule => cx.c_cmp(CmpOp::Ult, cn.b, cn.a)?,
                    OpCode::Slt => cx.c_cmp(CmpOp::Sle, cn.b, cn.a)?,
                    OpCode::Sle => cx.c_cmp(CmpOp::Slt, cn.b, cn.a)?,
                    _ => return Ok((cx.c_un(UnOp::Not, cond)?, false)),
                };
                Ok((inv, true))
            };
            let before = cx.len() as u32;
            let mut inv_a = false;
            let mut inv_b = false;
            let e = r.build(cx, |cx| {
                let g = match mode {
                    0 => {
                        let (nb, direct) = negate_bool(cx, b)?;
                        inv_b = direct;
                        cx.c_bin(BinOp::And, a, nb)?
                    }
                    1 => cx.c_bin(BinOp::And, a, b)?,
                    2 => {
                        let (na, direct) = negate_bool(cx, a)?;
                        inv_a = direct;
                        cx.c_bin(BinOp::And, na, b)?
                    }
                    _ => cx.c_bin(BinOp::Or, a, b)?,
                };
                cx.c_select(g, arm1, arm2)
            })?;
            let mut stops = Vec::with_capacity(6);
            let mut push_stop = |id: u32| {
                if id < before && !cx.is_const(id) && !stops.contains(&id) {
                    stops.push(id);
                }
            };
            if inv_a {
                for ch in cx.node(a).children() {
                    push_stop(ch);
                }
            } else {
                push_stop(a);
            }
            if inv_b {
                for ch in cx.node(b).children() {
                    push_stop(ch);
                }
            } else {
                push_stop(b);
            }
            push_stop(arm1);
            push_stop(arm2);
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
    // A node a field of a few bits decides is its table's smallest form (see `domain`).
    let small = match super::domain::step(r, cx, n)? {
        Step::Normal(f) => f,
        done => return Ok(done),
    };
    if !bitwise_op(op) {
        return Ok(Step::Normal(small));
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
    let mut pre_fin = small;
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
        let inner_id = cx.node(n).a;
        let inner = cx.node(inner_id);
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
        } else if matches!(inner.op, OpCode::And | OpCode::Or) {
            // De Morgan push-through: `~(l_1 & ... & l_m) -> ~l_1 | ... | ~l_m` (and dual)
            // whenever every leaf of the chain inverts with zero extra `Not` nodes (`Not(x)`,
            // `Const(k)`, or constant-arm `Select(c, k1, k2)`) and at least one is a `Select`.
            let chain_op = inner.op;
            let dual_op = if chain_op == OpCode::And {
                BinOp::Or
            } else {
                BinOp::And
            };
            let mut leaves: Vec<u32> = Vec::new();
            let mut stack = vec![inner_id];
            let mut ok = true;
            let mut has_sel = false;
            while let Some(cur) = stack.pop() {
                let cn = cx.node(cur);
                if cn.op == chain_op {
                    if leaves.len() + stack.len() >= 16 {
                        ok = false;
                        break;
                    }
                    stack.push(cn.b);
                    stack.push(cn.a);
                } else if cn.op == OpCode::Not || cx.is_const(cur) {
                    leaves.push(cur);
                } else if cn.op == OpCode::Select && cx.is_const(cn.b) && cx.is_const(cn.c) {
                    has_sel = true;
                    leaves.push(cur);
                } else {
                    ok = false;
                    break;
                }
            }
            if ok && has_sel && leaves.len() >= 2 {
                let before = cx.len() as u32;
                let mut stops: Vec<u32> = Vec::with_capacity(leaves.len());
                let e = r.build(cx, |cx| {
                    let mut inv_leaves: Vec<u32> = Vec::with_capacity(leaves.len());
                    for &lf in &leaves {
                        let ln = cx.node(lf);
                        let inv = if ln.op == OpCode::Not {
                            if ln.a < before && !cx.is_const(ln.a) && !stops.contains(&ln.a) {
                                stops.push(ln.a);
                            }
                            ln.a
                        } else if let Some(v) = cx.const_val(lf) {
                            cx.mk_const(&BitVec::un_unchecked(UnOp::Not, &v))?
                        } else {
                            let c1 = cx.const_val(ln.b).unwrap();
                            let c0 = cx.const_val(ln.c).unwrap();
                            let t = cx.mk_const(&BitVec::un_unchecked(UnOp::Not, &c1))?;
                            let f = cx.mk_const(&BitVec::un_unchecked(UnOp::Not, &c0))?;
                            if ln.a < before && !cx.is_const(ln.a) && !stops.contains(&ln.a) {
                                stops.push(ln.a);
                            }
                            cx.c_select(ln.a, t, f)?
                        };
                        inv_leaves.push(inv);
                    }
                    let mut acc = inv_leaves[0];
                    for &item in &inv_leaves[1..] {
                        acc = cx.c_bin(dual_op, acc, item)?;
                    }
                    Ok(acc)
                })?;
                match super::finish(r, cx, PassKind::Bitwise, n, e, before, &stops, Fin::FINAL)? {
                    Step::Normal(f) => pre_fin = pre_fin.and(f),
                    done => return Ok(done),
                }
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
    if matches!(op, OpCode::Or | OpCode::Xor | OpCode::And | OpCode::Not) {
        if let Some(step) = packed_lane_add(r, cx, n)? {
            match step {
                Step::Normal(f) => pre_fin = pre_fin.and(f),
                done => return Ok(done),
            }
        } else if let Some(step) = pack_via_lane_sig(r, cx, n)? {
            match step {
                Step::Normal(f) => pre_fin = pre_fin.and(f),
                done => return Ok(done),
            }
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

/// Fold an `Or`, `Xor`, `And`, `Not`, or `Concat` of disjoint contiguous bit-lanes adding
/// constants (with optional per-lane pre-XOR / 1-bit `select` key XOR / complement) to one
/// word `x` into SWAR carry-barrier form `((u & L) + K_L) ^ (u & H) [^ K_H]`. Also absorbs
/// already-SWAR-packed subwords so mixed 32-bit SWAR + scalar high-byte lanes merge into a
/// single adder. Two-source variable assemblies are handled by [`lanes`].
pub(super) fn packed_lane_add(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
) -> Result<Option<Step>, Stop> {
    use crate::engine::dispatch::bit;
    use crate::facts::known::{
        bv_and, bv_lshr, bv_not, bv_or, bv_shl, bv_xor, leading_zeros, low_mask, trailing_zeros,
    };

    let wb = cx.wid(n);
    if !(4..=512).contains(&wb) {
        return Ok(None);
    }
    let root_op = cx.node(n).op;
    if let Some(&p) = r.chain_parent.get(&n) {
        let pop = cx.node(p).op;
        if matches!(pop, OpCode::Or | OpCode::Concat)
            || (pop == OpCode::Zext
                && r.chain_parent
                    .get(&p)
                    .is_some_and(|&gp| matches!(cx.node(gp).op, OpCode::Or | OpCode::Concat)))
        {
            return Ok(None);
        }
    }
    let ops = cx.meta[n as usize].ops;
    let arithmetic = ops & (bit(OpCode::Add) | bit(OpCode::Sub)) != 0;
    // Concatenated fields require source extracts. A masked OR of two
    // variable operands needs arithmetic and at least one mask.
    let candidate = match root_op {
        OpCode::Concat => ops & bit(OpCode::Extract) != 0,
        OpCode::Or => arithmetic && ops & bit(OpCode::And) != 0,
        _ => false,
    };
    if candidate && let Some(step) = lanes::pack(r, cx, n)? {
        return Ok(Some(step));
    }
    if !arithmetic {
        return Ok(None);
    }
    if root_op == OpCode::Not {
        let inner_op = cx.node(cx.node(n).a).op;
        if !matches!(
            inner_op,
            OpCode::Or | OpCode::Xor | OpCode::And | OpCode::Concat
        ) {
            return Ok(None);
        }
    }
    let w = cx.width_of(n);
    let mask_of = |w_cur: crate::Width, bits: u16| -> BitVec { low_mask(w_cur, u32::from(bits)) };
    let shift_mask_to_root = |m_cur: &BitVec, bit_off: i32| -> Option<BitVec> {
        let shifted = if bit_off >= 0 {
            let s = bit_off as u32;
            if s >= u32::from(wb) {
                return Some(BitVec::zero(w));
            }
            let wide = if m_cur.width().bits() < wb {
                m_cur.zext(w).ok()?
            } else if m_cur.width().bits() > wb {
                m_cur.trunc(w).ok()?
            } else {
                *m_cur
            };
            bv_shl(&wide, s)
        } else {
            let s = (-bit_off) as u32;
            if s >= u32::from(m_cur.width().bits()) {
                return Some(BitVec::zero(w));
            }
            let shrunk = bv_lshr(m_cur, s);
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
    let resize_mask = |m: BitVec, target_w: crate::Width| -> Option<BitVec> {
        if m.width() == target_w {
            Some(m)
        } else if m.width().bits() > target_w.bits() {
            m.trunc(target_w).ok()
        } else {
            m.zext(target_w).ok()
        }
    };

    // Peel casts, masks, shifts-in-place, complements, constant XORs, 1-bit `select(c, K1, K2)`
    // XORs, known-constant disjoint arms, and carry-free additions down to a common base
    // expression (of width `>= wb`) at offset 0.
    // Returns `(base, sel_xor: Option<(cond, k1_root, k2_root)>, pre_xor_root)`.
    #[allow(clippy::type_complexity)]
    let peel_lane_base =
        |r: &mut Runner<'_, '_>,
         cx: &mut Context,
         mut id: u32,
         mut off: i32,
         mut m_cur: BitVec,
         fin: &mut Fin|
         -> Result<Option<(u32, Option<(u32, BitVec, BitVec)>, BitVec)>, Stop> {
            let mut pre_xor = BitVec::zero(w);
            let mut sel_xor: Option<(u32, BitVec, BitVec)> = None;
            for _ in 0..20 {
                let cw = cx.wid(id);
                if cw == 0 || cw > 512 {
                    return Ok(None);
                }
                let w_cur = cx.width_of(id);
                let Some(m_next) = resize_mask(m_cur, w_cur) else {
                    return Ok(None);
                };
                m_cur = m_next;
                if m_cur.is_zero() {
                    return Ok(None);
                }
                let nd = cx.node(id);
                match nd.op {
                    OpCode::Extract => {
                        let sw = cx.wid(nd.a);
                        if sw > 512 {
                            return Ok(None);
                        }
                        let lo = nd.b;
                        let w_src = cx.width_of(nd.a);
                        let Ok(m_wide) = m_cur.zext(w_src) else {
                            return Ok(None);
                        };
                        m_cur = bv_shl(&m_wide, lo);
                        off -= lo as i32;
                        id = nd.a;
                    }
                    OpCode::Zext => {
                        let sw = cx.wid(nd.a);
                        let keep = mask_of(w_cur, sw);
                        if !bv_and(&m_cur, &bv_not(&keep)).is_zero() {
                            return Ok(None);
                        }
                        let Ok(m_s) = m_cur.extract(0, cx.width_of(nd.a)) else {
                            return Ok(None);
                        };
                        m_cur = m_s;
                        id = nd.a;
                    }
                    OpCode::And => {
                        let pair = match (cx.const_val(nd.a), cx.const_val(nd.b)) {
                            (None, Some(c)) => Some((nd.a, c)),
                            (Some(c), None) => Some((nd.b, c)),
                            _ => None,
                        };
                        if let Some((a, c)) = pair {
                            if bv_and(&m_cur, &c) == m_cur {
                                id = a;
                                continue;
                            }
                            break;
                        }
                        let mut peeled = false;
                        for (other, test) in [(nd.b, nd.a), (nd.a, nd.b)] {
                            let (ft, gt) = super::facts(r, cx, test)?;
                            *fin = fin.and(gt);
                            if let Some(ft) = ft
                                && bv_and(&ft.known().known_one(), &m_cur) == m_cur
                            {
                                id = other;
                                peeled = true;
                                break;
                            }
                        }
                        if peeled {
                            continue;
                        }
                        break;
                    }
                    OpCode::Or => {
                        if let Some((a, c)) = match (cx.const_val(nd.a), cx.const_val(nd.b)) {
                            (None, Some(c)) => Some((nd.a, c)),
                            (Some(c), None) => Some((nd.b, c)),
                            _ => None,
                        } {
                            if bv_and(&m_cur, &c).is_zero() {
                                id = a;
                                continue;
                            }
                            break;
                        }
                        let mut peeled = false;
                        for (other, test) in [(nd.b, nd.a), (nd.a, nd.b)] {
                            let (ft, gt) = super::facts(r, cx, test)?;
                            *fin = fin.and(gt);
                            if let Some(ft) = ft
                                && bv_and(&ft.known().known_zero(), &m_cur) == m_cur
                            {
                                id = other;
                                peeled = true;
                                break;
                            }
                        }
                        if peeled {
                            continue;
                        }
                        break;
                    }
                    OpCode::Add | OpCode::Sub => {
                        let pair = match (nd.op, cx.const_val(nd.a), cx.const_val(nd.b)) {
                            (OpCode::Add, None, Some(c)) => Some((nd.a, c)),
                            (OpCode::Add, Some(c), None) => Some((nd.b, c)),
                            (OpCode::Sub, None, Some(c)) => {
                                Some((nd.a, BitVec::un_unchecked(UnOp::Neg, &c)))
                            }
                            _ => None,
                        };
                        if let Some((a, c_add)) = pair {
                            let s = trailing_zeros(&m_cur);
                            let hi_m = u32::from(cw) - leading_zeros(&m_cur);
                            let span = bv_shl(&mask_of(w_cur, (hi_m - s) as u16), s);
                            if bv_and(&c_add, &span).is_zero() {
                                let no_carry = if s == 0 || trailing_zeros(&c_add) >= s {
                                    true
                                } else if c_add.bit((s - 1) as u16) == Some(false) {
                                    let (fa, ga) = super::facts(r, cx, a)?;
                                    *fin = fin.and(ga);
                                    fa.is_some_and(|f| {
                                        f.known().known_zero().bit((s - 1) as u16) == Some(true)
                                    })
                                } else {
                                    false
                                };
                                if no_carry {
                                    id = a;
                                    continue;
                                }
                            }
                        }
                        break;
                    }
                    OpCode::Shl => {
                        if let Some(s) = cx.const_val(nd.b).and_then(|v| v.to_u64())
                            && s < u64::from(cw)
                            && bv_and(&m_cur, &mask_of(w_cur, s as u16)).is_zero()
                        {
                            m_cur = bv_lshr(&m_cur, s as u32);
                            off += s as i32;
                            id = nd.a;
                            continue;
                        }
                        break;
                    }
                    OpCode::LShr => {
                        if let Some(s) = cx.const_val(nd.b).and_then(|v| v.to_u64())
                            && s < u64::from(cw)
                            && bv_and(&m_cur, &bv_not(&mask_of(w_cur, cw - s as u16))).is_zero()
                        {
                            m_cur = bv_shl(&m_cur, s as u32);
                            off -= s as i32;
                            id = nd.a;
                            continue;
                        }
                        break;
                    }
                    OpCode::Not => {
                        let Some(mr) = shift_mask_to_root(&m_cur, off) else {
                            return Ok(None);
                        };
                        pre_xor = bv_xor(&pre_xor, &mr);
                        id = nd.a;
                    }
                    OpCode::Xor => {
                        if let Some((a, c)) = match (cx.const_val(nd.a), cx.const_val(nd.b)) {
                            (None, Some(c)) => Some((nd.a, c)),
                            (Some(c), None) => Some((nd.b, c)),
                            _ => None,
                        } {
                            let Some(cr) = shift_mask_to_root(&bv_and(&c, &m_cur), off) else {
                                return Ok(None);
                            };
                            pre_xor = bv_xor(&pre_xor, &cr);
                            id = a;
                            continue;
                        }
                        let sel_side =
                            [(nd.a, nd.b), (nd.b, nd.a)]
                                .into_iter()
                                .find_map(|(s, other)| {
                                    let sn = cx.node(s);
                                    if sn.op == OpCode::Select
                                        && cx.wid(sn.a) == 1
                                        && let (Some(k1), Some(k2)) =
                                            (cx.const_val(sn.b), cx.const_val(sn.c))
                                    {
                                        Some((other, sn.a, k1, k2))
                                    } else {
                                        None
                                    }
                                });
                        if let Some((other, cond, k1, k2)) = sel_side {
                            let Some(k1r) = shift_mask_to_root(&bv_and(&k1, &m_cur), off) else {
                                return Ok(None);
                            };
                            let Some(k2r) = shift_mask_to_root(&bv_and(&k2, &m_cur), off) else {
                                return Ok(None);
                            };
                            // Canonicalize `select(cond, k1, k2) == select(cond, 0, k1 ^ k2) ^ k1`
                            // so `pre_xor` is independent of how constants were split across `select`/`xor`.
                            pre_xor = bv_xor(&pre_xor, &k1r);
                            let diff = bv_xor(&k1r, &k2r);
                            if !diff.is_zero() {
                                match &mut sel_xor {
                                    None => sel_xor = Some((cond, BitVec::zero(w), diff)),
                                    Some((sc, _, s2)) if *sc == cond => {
                                        *s2 = bv_xor(s2, &diff);
                                    }
                                    _ => break,
                                }
                            }
                            id = other;
                            continue;
                        }
                        let mut peeled = false;
                        for (other, test) in [(nd.b, nd.a), (nd.a, nd.b)] {
                            let (ft, gt) = super::facts(r, cx, test)?;
                            *fin = fin.and(gt);
                            if let Some(ft) = ft {
                                let known =
                                    bv_or(&ft.known().known_zero(), &ft.known().known_one());
                                if bv_and(&known, &m_cur) == m_cur {
                                    let ones_m = bv_and(&ft.known().known_one(), &m_cur);
                                    if !ones_m.is_zero() {
                                        let Some(or_r) = shift_mask_to_root(&ones_m, off) else {
                                            return Ok(None);
                                        };
                                        pre_xor = bv_xor(&pre_xor, &or_r);
                                    }
                                    id = other;
                                    peeled = true;
                                    break;
                                }
                            }
                        }
                        if peeled {
                            continue;
                        }
                        break;
                    }
                    _ => break,
                }
            }
            if off == 0 && cx.wid(id) >= wb {
                Ok(Some((id, sel_xor, pre_xor)))
            } else {
                Ok(None)
            }
        };

    // `(cur, bit_off, m_cur, inv, pending_add_at_cur_width)`
    let mut stack: Vec<(u32, i32, BitVec, bool, Option<BitVec>)> =
        vec![(n, 0, BitVec::ones(w), false, None)];
    let mut base_id: Option<u32> = None;
    let mut sel_cond: Option<u32> = None;
    let mut sel_k1 = BitVec::zero(w);
    let mut sel_k2 = BitVec::zero(w);
    struct LaneFrag {
        /// Demanded root bits covered by this fragment (subset of `[lo..hi)`).
        demanded: BitVec,
        /// Carry-chain start bit (zero carry enters bit `lo`).
        lo: u32,
        /// Carry-chain end bit + 1 (highest bit is `hi - 1`).
        hi: u32,
        /// Pre-XOR constant on `[lo..hi)` (shifted to root).
        pre: BitVec,
        /// Addend constant on `[lo..hi)` (shifted to root).
        cm: BitVec,
    }
    let mut frags: Vec<LaneFrag> = Vec::new();
    let mut add_sources: Vec<u32> = Vec::new();
    let mut orig_swar_lo_mask: Option<BitVec> = None;
    // `(m_root, pre_xor_root)`
    let mut passthrough: Vec<(BitVec, BitVec)> = Vec::new();
    let mut global_post = BitVec::zero(w);
    let mut fin = Fin::FINAL;
    let mut visited = 0usize;

    let accept_base = |base_id: &mut Option<u32>,
                       sel_cond: &mut Option<u32>,
                       sel_k1: &mut BitVec,
                       sel_k2: &mut BitVec,
                       x: u32,
                       sel: Option<(u32, BitVec, BitVec)>|
     -> bool {
        match *base_id {
            None => *base_id = Some(x),
            Some(prev) if prev != x => return false,
            _ => {}
        }
        if let Some((cond, k1, k2)) = sel {
            match *sel_cond {
                None => {
                    *sel_cond = Some(cond);
                    *sel_k1 = bv_or(sel_k1, &k1);
                    *sel_k2 = bv_or(sel_k2, &k2);
                }
                Some(prev) if prev == cond => {
                    *sel_k1 = bv_or(sel_k1, &k1);
                    *sel_k2 = bv_or(sel_k2, &k2);
                }
                _ => return false,
            }
        }
        true
    };

    while let Some((cur, bit_off, m, inv, pending_add)) = stack.pop() {
        let cw = cx.wid(cur);
        if cw == 0 || cw > 512 {
            return Ok(None);
        }
        let w_cur = cx.width_of(cur);
        let Some(m) = resize_mask(m, w_cur) else {
            return Ok(None);
        };
        if m.is_zero() {
            continue;
        }
        visited += 1;
        if visited > 128 {
            return Ok(None);
        }
        if pending_add.is_none()
            && let Some(kv) = cx.const_val(cur)
        {
            let v = if inv { bv_not(&kv) } else { kv };
            let Some(vr) = shift_mask_to_root(&bv_and(&v, &m), bit_off) else {
                return Ok(None);
            };
            global_post = bv_xor(&global_post, &vr);
            continue;
        }
        let cn = cx.node(cur);
        if pending_add.is_none() {
            match cn.op {
                OpCode::Not => {
                    stack.push((cn.a, bit_off, m, !inv, None));
                    continue;
                }
                OpCode::Xor => {
                    // Flatten the associative/commutative `Xor` spine (peeling `Xor`, `Not`, and
                    // constants) so SWAR pairs `(((x & L) ^ k_out) + K) [& out_m] ^ (x & H) [^ select]`
                    // and pairwise-disjoint arms are found regardless of tree nesting.
                    let mut xor_const = if inv {
                        BitVec::ones(w_cur)
                    } else {
                        BitVec::zero(w_cur)
                    };
                    let mut arms: Vec<u32> = Vec::new();
                    let mut xstack = vec![cn.b, cn.a];
                    while let Some(xid) = xstack.pop() {
                        if let Some(c) = cx.const_val(xid) {
                            xor_const = bv_xor(&xor_const, &c);
                            continue;
                        }
                        let xn = cx.node(xid);
                        if xn.op == OpCode::Not && arms.len() + xstack.len() < 24 {
                            xor_const = bv_not(&xor_const);
                            xstack.push(xn.a);
                        } else if xn.op == OpCode::Xor && arms.len() + xstack.len() + 2 <= 24 {
                            xstack.push(xn.b);
                            xstack.push(xn.a);
                        } else {
                            arms.push(xid);
                        }
                    }
                    let post_c = bv_and(&xor_const, &m);
                    if !post_c.is_zero() {
                        let Some(pr) = shift_mask_to_root(&post_c, bit_off) else {
                            return Ok(None);
                        };
                        global_post = bv_xor(&global_post, &pr);
                    }
                    if arms.is_empty() {
                        continue;
                    }
                    if arms.len() == 1 {
                        stack.push((arms[0], bit_off, m, false, None));
                        continue;
                    }
                    // Check for a SWAR adder arm `((((x_lo & lo_m) ^ k_out) + k_lo) & out_m)` in `arms`,
                    // paired with an `x_hi & hi_m` arm (plus optional `select(cond, k1, k2)` arm).
                    let parse_swar_add =
                        |cx: &Context, s: u32| -> Option<(u32, BitVec, BitVec, BitVec, BitVec)> {
                            let (add_id, out_m) = if cx.node(s).op == OpCode::And {
                                let an = cx.node(s);
                                match (cx.const_val(an.a), cx.const_val(an.b)) {
                                    (None, Some(c)) => (an.a, c),
                                    (Some(c), None) => (an.b, c),
                                    _ => return None,
                                }
                            } else {
                                (s, BitVec::ones(w_cur))
                            };
                            let sn = cx.node(add_id);
                            if sn.op != OpCode::Add {
                                return None;
                            }
                            let (mut masked_lo, mut k_lo) =
                                match (cx.const_val(sn.a), cx.const_val(sn.b)) {
                                    (None, Some(k)) => (sn.a, k),
                                    (Some(k), None) => (sn.b, k),
                                    _ => return None,
                                };
                            let mut k_out = BitVec::zero(w_cur);
                            if cx.node(masked_lo).op == OpCode::Xor {
                                let xn = cx.node(masked_lo);
                                if let Some((inner, kc)) =
                                    match (cx.const_val(xn.a), cx.const_val(xn.b)) {
                                        (None, Some(c)) => Some((xn.a, c)),
                                        (Some(c), None) => Some((xn.b, c)),
                                        _ => None,
                                    }
                                {
                                    masked_lo = inner;
                                    k_out = kc;
                                }
                            }
                            let mn = cx.node(masked_lo);
                            if mn.op != OpCode::And {
                                return None;
                            }
                            let (x_lo, lo_m) = match (cx.const_val(mn.a), cx.const_val(mn.b)) {
                                (None, Some(lm)) => (mn.a, lm),
                                (Some(lm), None) => (mn.b, lm),
                                _ => return None,
                            };
                            let disjoint_add = bv_and(&k_out, &bv_not(&lo_m));
                            if !disjoint_add.is_zero() {
                                k_lo = BitVec::bin_unchecked(BinOp::Add, &k_lo, &disjoint_add);
                            }
                            let pre_lo_extra = bv_and(&k_out, &lo_m);
                            if lo_m.is_zero() || !bv_and(&k_lo, &bv_not(&lo_m)).is_zero() {
                                return None;
                            }
                            Some((x_lo, lo_m, pre_lo_extra, k_lo, out_m))
                        };
                    // Compute known-bits info for all arms up front.
                    let mut arm_var: Vec<BitVec> = Vec::with_capacity(arms.len());
                    let mut arm_one: Vec<BitVec> = Vec::with_capacity(arms.len());
                    for &aid in &arms {
                        let (fa, ga) = super::facts(r, cx, aid)?;
                        fin = fin.and(ga);
                        let Some(fa) = fa else {
                            return Ok(None);
                        };
                        let known = bv_or(&fa.known().known_zero(), &fa.known().known_one());
                        arm_var.push(bv_and(&bv_not(&known), &m));
                        arm_one.push(bv_and(&fa.known().known_one(), &m));
                    }
                    let mut used_arm = vec![false; arms.len()];
                    let mut m_rem = m;
                    // First absorb any SWAR-packed adder arms (paired with their MSB `x_hi & hi_m`
                    // and optional `select(cond, k1, k2)` arms if present).
                    for i in 0..arms.len() {
                        if used_arm[i] {
                            continue;
                        }
                        let Some((x_lo, lo_m, pre_lo_extra, k_lo, out_m)) =
                            parse_swar_add(cx, arms[i])
                        else {
                            continue;
                        };
                        let m_add = bv_and(&m_rem, &out_m);
                        if m_add.is_zero() {
                            continue;
                        }
                        let mut runs: Vec<(u32, u32, bool)> = Vec::new();
                        let mut pos = 0u32;
                        let cw32 = u32::from(cw);
                        let mut needed_msbs = BitVec::zero(w_cur);
                        let mut all_runs_mask = BitVec::zero(w_cur);
                        while pos < cw32 {
                            if lo_m.bit(pos as u16) != Some(true) {
                                pos += 1;
                                continue;
                            }
                            let start = pos;
                            while pos < cw32 && lo_m.bit(pos as u16) == Some(true) {
                                pos += 1;
                            }
                            if pos >= cw32 {
                                // Top-of-word run `[start..cw32)` wraps mod `2^cw` with no
                                // external MSB barrier needed.
                                let lane_m = bv_shl(&mask_of(w_cur, (cw32 - start) as u16), start);
                                all_runs_mask = bv_or(&all_runs_mask, &lane_m);
                                runs.push((start, cw32, false));
                                break;
                            }
                            let msb_bit = bv_shl(&BitVec::one(w_cur), pos);
                            if !bv_and(&m_add, &msb_bit).is_zero() {
                                needed_msbs = bv_or(&needed_msbs, &msb_bit);
                            }
                            let lane_m = bv_shl(&mask_of(w_cur, (pos + 1 - start) as u16), start);
                            all_runs_mask = bv_or(&all_runs_mask, &lane_m);
                            runs.push((start, pos + 1, true));
                            pos += 1;
                        }
                        if runs.is_empty() {
                            continue;
                        }
                        // Find a companion `x_hi & hi_m` arm providing `needed_msbs` (if any MSBs are demanded).
                        let hi_pair = if needed_msbs.is_zero() {
                            None
                        } else {
                            let found = (0..arms.len()).find_map(|j| {
                                if j == i || used_arm[j] {
                                    return None;
                                }
                                let hn = cx.node(arms[j]);
                                let (x_hi, hi_m) = if hn.op == OpCode::And {
                                    match (cx.const_val(hn.a), cx.const_val(hn.b)) {
                                        (None, Some(hm)) => (hn.a, hm),
                                        (Some(hm), None) => (hn.b, hm),
                                        _ => return None,
                                    }
                                } else {
                                    return None;
                                };
                                if bv_and(&hi_m, &needed_msbs) == needed_msbs
                                    && bv_and(&bv_and(&m_add, &lo_m), &hi_m).is_zero()
                                {
                                    Some((j, x_hi, hi_m))
                                } else {
                                    None
                                }
                            });
                            if found.is_none() {
                                continue;
                            }
                            found
                        };
                        // Also check if another arm is a constant `select(cond, k1, k2)` touching ONLY
                        // `needed_msbs` (e.g. `select(%0, 32768, 0)` XORed onto byte 1's MSB!).
                        let sel_msb_arm = if needed_msbs.is_zero() {
                            None
                        } else {
                            (0..arms.len()).find_map(|k| {
                                if k == i || used_arm[k] || hi_pair.is_some_and(|(j, _, _)| j == k)
                                {
                                    return None;
                                }
                                let sn = cx.node(arms[k]);
                                if sn.op == OpCode::Select
                                    && cx.wid(sn.a) == 1
                                    && let (Some(k1), Some(k2)) =
                                        (cx.const_val(sn.b), cx.const_val(sn.c))
                                    && bv_and(&bv_or(&k1, &k2), &bv_not(&needed_msbs)).is_zero()
                                {
                                    Some((k, sn.a, k1, k2))
                                } else {
                                    None
                                }
                            })
                        };
                        // Verify no *other* unused arm has variable bits overlapping `m_add & all_runs_mask`.
                        let covered_here = bv_and(&m_add, &all_runs_mask);
                        let overlap_other = (0..arms.len()).any(|k| {
                            !used_arm[k]
                                && k != i
                                && hi_pair.is_none_or(|(j, _, _)| j != k)
                                && sel_msb_arm.is_none_or(|(s, _, _, _)| s != k)
                                && !bv_and(&arm_var[k], &covered_here).is_zero()
                        });
                        if overlap_other {
                            continue;
                        }
                        // Fold any known-1 bits from ALL other remaining arms on `covered_here` into `global_post`.
                        let mut other_ones = BitVec::zero(w_cur);
                        for k in 0..arms.len() {
                            if !used_arm[k]
                                && k != i
                                && hi_pair.is_none_or(|(j, _, _)| j != k)
                                && sel_msb_arm.is_none_or(|(s, _, _, _)| s != k)
                            {
                                other_ones =
                                    bv_xor(&other_ones, &bv_and(&arm_one[k], &covered_here));
                            }
                        }
                        if !other_ones.is_zero() {
                            let Some(pr) = shift_mask_to_root(&other_ones, bit_off) else {
                                return Ok(None);
                            };
                            global_post = bv_xor(&global_post, &pr);
                        }
                        for &(r_lo, r_end, has_msb_barrier) in &runs {
                            let lane_m = bv_shl(&mask_of(w_cur, (r_end - r_lo) as u16), r_lo);
                            let inter = bv_and(&covered_here, &lane_m);
                            if inter.is_zero() {
                                continue;
                            }
                            let lo_run = if has_msb_barrier {
                                bv_shl(&mask_of(w_cur, (r_end - r_lo - 1) as u16), r_lo)
                            } else {
                                lane_m
                            };
                            let msb_bit = bv_shl(&BitVec::one(w_cur), r_end - 1);
                            let Some((bx_lo, sel_lo, pre_lo_raw)) =
                                peel_lane_base(r, cx, x_lo, bit_off, lo_run, &mut fin)?
                            else {
                                return Ok(None);
                            };
                            let Some(pre_extra_root) =
                                shift_mask_to_root(&bv_and(&pre_lo_extra, &lo_run), bit_off)
                            else {
                                return Ok(None);
                            };
                            let pre_lo = bv_xor(&pre_lo_raw, &pre_extra_root);
                            let reads_msb = has_msb_barrier && !bv_and(&inter, &msb_bit).is_zero();
                            if !accept_base(
                                &mut base_id,
                                &mut sel_cond,
                                &mut sel_k1,
                                &mut sel_k2,
                                bx_lo,
                                sel_lo,
                            ) {
                                return Ok(None);
                            }
                            let pre_hi = if reads_msb {
                                let (_, x_hi, _) = hi_pair.unwrap();
                                let Some((bx_hi, mut sel_hi, mut pre_hi)) =
                                    peel_lane_base(r, cx, x_hi, bit_off, msb_bit, &mut fin)?
                                else {
                                    return Ok(None);
                                };
                                if bx_lo != bx_hi {
                                    return Ok(None);
                                }
                                if let Some((_, sc, sk1, sk2)) = &sel_msb_arm {
                                    let mk1 = bv_and(sk1, &msb_bit);
                                    let mk2 = bv_and(sk2, &msb_bit);
                                    if !mk1.is_zero() || !mk2.is_zero() {
                                        let Some(rk1) = shift_mask_to_root(&mk1, bit_off) else {
                                            return Ok(None);
                                        };
                                        let Some(rk2) = shift_mask_to_root(&mk2, bit_off) else {
                                            return Ok(None);
                                        };
                                        pre_hi = bv_xor(&pre_hi, &rk1);
                                        let diff = bv_xor(&rk1, &rk2);
                                        if !diff.is_zero() {
                                            sel_hi = match sel_hi {
                                                None => Some((*sc, BitVec::zero(w), diff)),
                                                Some((c0, a0, b0)) if c0 == *sc => {
                                                    Some((c0, a0, bv_xor(&b0, &diff)))
                                                }
                                                _ => return Ok(None),
                                            };
                                        }
                                    }
                                }
                                if !accept_base(
                                    &mut base_id,
                                    &mut sel_cond,
                                    &mut sel_k1,
                                    &mut sel_k2,
                                    bx_hi,
                                    sel_hi,
                                ) {
                                    return Ok(None);
                                }
                                pre_hi
                            } else {
                                BitVec::zero(w)
                            };
                            let Some(dem_root) = shift_mask_to_root(&inter, bit_off) else {
                                return Ok(None);
                            };
                            let Some(full_root) = shift_mask_to_root(&lane_m, bit_off) else {
                                return Ok(None);
                            };
                            let Some(cm) = shift_mask_to_root(&bv_and(&k_lo, &lo_run), bit_off)
                            else {
                                return Ok(None);
                            };
                            let pre_all = bv_or(&pre_lo, &pre_hi);
                            let tz_full = trailing_zeros(&full_root);
                            let hi_full = tz_full + (r_end - r_lo);
                            if cm.is_zero() || (r_end - r_lo) == 1 {
                                passthrough
                                    .push((dem_root, bv_and(&bv_xor(&pre_all, &cm), &dem_root)));
                            } else {
                                let tz_cm = trailing_zeros(&cm);
                                let below_cm = bv_and(&dem_root, &mask_of(w, tz_cm as u16));
                                if !below_cm.is_zero() {
                                    passthrough.push((below_cm, bv_and(&pre_all, &below_cm)));
                                }
                                let active_dem =
                                    bv_and(&dem_root, &bv_not(&mask_of(w, tz_cm as u16)));
                                if !active_dem.is_zero() {
                                    frags.push(LaneFrag {
                                        demanded: active_dem,
                                        lo: tz_cm,
                                        hi: hi_full,
                                        pre: pre_all,
                                        cm,
                                    });
                                }
                            }
                        }
                        if !add_sources.contains(&arms[i]) {
                            add_sources.push(arms[i]);
                            if add_sources.len() == 1
                                && let Some(lr) = shift_mask_to_root(&lo_m, bit_off)
                            {
                                orig_swar_lo_mask = Some(lr);
                            }
                        }
                        used_arm[i] = true;
                        if let Some((s_idx, _, _, _)) = sel_msb_arm {
                            used_arm[s_idx] = true;
                        }
                        // Note: do NOT mark `hi_pair`'s arm used if it STILL has live bits outside
                        // `covered_here` — instead just remove `covered_here` from `m_rem` so any
                        // remaining passthrough bits of `hi_pair` (like `0x10007000101`) are handled
                        // cleanly by the disjoint loop below!
                        m_rem = bv_and(&m_rem, &bv_not(&covered_here));
                    }
                    // All remaining unused arms must have pairwise-disjoint variable bits on `m_rem`.
                    if !m_rem.is_zero() {
                        let mut seen_var = BitVec::zero(w_cur);
                        let mut total_ones = BitVec::zero(w_cur);
                        for k in 0..arms.len() {
                            if used_arm[k] {
                                continue;
                            }
                            let vk = bv_and(&arm_var[k], &m_rem);
                            if !bv_and(&seen_var, &vk).is_zero() {
                                return Ok(None);
                            }
                            seen_var = bv_or(&seen_var, &vk);
                            total_ones = bv_xor(&total_ones, &bv_and(&arm_one[k], &m_rem));
                        }
                        // Every bit of `m_rem` has at most ONE variable arm; fold all known-1 bits
                        // from every non-variable arm at each bit into `global_post`.
                        if !total_ones.is_zero() {
                            let Some(pr) = shift_mask_to_root(&total_ones, bit_off) else {
                                return Ok(None);
                            };
                            global_post = bv_xor(&global_post, &pr);
                        }
                        for k in 0..arms.len() {
                            if used_arm[k] {
                                continue;
                            }
                            let vk = bv_and(&arm_var[k], &m_rem);
                            if !vk.is_zero() {
                                stack.push((arms[k], bit_off, vk, false, None));
                            }
                        }
                    }
                    continue;
                }
                OpCode::Or => {
                    if let Some((a, c)) = match (cx.const_val(cn.a), cx.const_val(cn.b)) {
                        (None, Some(c)) => Some((cn.a, c)),
                        (Some(c), None) => Some((cn.b, c)),
                        _ => None,
                    } {
                        let forced_ones = bv_and(&m, &c);
                        if !inv {
                            let Some(fr) = shift_mask_to_root(&forced_ones, bit_off) else {
                                return Ok(None);
                            };
                            global_post = bv_xor(&global_post, &fr);
                        }
                        stack.push((a, bit_off, bv_and(&m, &bv_not(&c)), inv, None));
                        continue;
                    }
                    let (fa, ga) = super::facts(r, cx, cn.a)?;
                    let (fb, gb) = super::facts(r, cx, cn.b)?;
                    fin = fin.and(ga).and(gb);
                    let (Some(fa), Some(fb)) = (fa, fb) else {
                        return Ok(None);
                    };
                    let kz_a = fa.known().known_zero();
                    let kz_b = fb.known().known_zero();
                    let ko_a = fa.known().known_one();
                    let ko_b = fb.known().known_one();
                    let one_bits = bv_and(&m, &bv_or(&ko_a, &ko_b));
                    let rem = bv_and(&m, &bv_not(&one_bits));
                    let live_a = bv_and(&bv_not(&kz_a), &rem);
                    let live_b = bv_and(&bv_not(&kz_b), &rem);
                    if bv_and(&live_a, &live_b).is_zero() {
                        // Bits in `one_bits` evaluate to 1 (`0` if `inv`);
                        // bits in `rem & kz_a & kz_b` evaluate to 0 (`1` if `inv`).
                        let const_one = if inv {
                            bv_and(&rem, &bv_and(&kz_a, &kz_b))
                        } else {
                            one_bits
                        };
                        if !const_one.is_zero() {
                            let Some(br) = shift_mask_to_root(&const_one, bit_off) else {
                                return Ok(None);
                            };
                            global_post = bv_xor(&global_post, &br);
                        }
                        if !live_b.is_zero() {
                            stack.push((cn.b, bit_off, live_b, inv, None));
                        }
                        if !live_a.is_zero() {
                            stack.push((cn.a, bit_off, live_a, inv, None));
                        }
                        continue;
                    }
                    return Ok(None);
                }
                OpCode::And => {
                    if let Some((a, c)) = match (cx.const_val(cn.a), cx.const_val(cn.b)) {
                        (None, Some(c)) => Some((cn.a, c)),
                        (Some(c), None) => Some((cn.b, c)),
                        _ => None,
                    } {
                        if inv {
                            let forced_ones = bv_and(&m, &bv_not(&c));
                            let Some(fr) = shift_mask_to_root(&forced_ones, bit_off) else {
                                return Ok(None);
                            };
                            global_post = bv_xor(&global_post, &fr);
                        }
                        stack.push((a, bit_off, bv_and(&m, &c), inv, None));
                        continue;
                    }
                    // Dual of disjoint `Or`: on every bit of `m` not forced 0 by either operand,
                    // at least one operand is guaranteed 1.
                    let (fa, ga) = super::facts(r, cx, cn.a)?;
                    let (fb, gb) = super::facts(r, cx, cn.b)?;
                    fin = fin.and(ga).and(gb);
                    let (Some(fa), Some(fb)) = (fa, fb) else {
                        return Ok(None);
                    };
                    let kz_a = fa.known().known_zero();
                    let kz_b = fb.known().known_zero();
                    let ko_a = fa.known().known_one();
                    let ko_b = fb.known().known_one();
                    let zero_bits = bv_and(&m, &bv_or(&kz_a, &kz_b));
                    let rem = bv_and(&m, &bv_not(&zero_bits));
                    let need_a = bv_and(&bv_not(&ko_a), &rem);
                    let need_b = bv_and(&bv_not(&ko_b), &rem);
                    if bv_and(&need_a, &need_b).is_zero() {
                        let const_one = if inv {
                            zero_bits
                        } else {
                            bv_and(&rem, &bv_and(&ko_a, &ko_b))
                        };
                        if !const_one.is_zero() {
                            let Some(br) = shift_mask_to_root(&const_one, bit_off) else {
                                return Ok(None);
                            };
                            global_post = bv_xor(&global_post, &br);
                        }
                        if !need_b.is_zero() {
                            stack.push((cn.b, bit_off, need_b, inv, None));
                        }
                        if !need_a.is_zero() {
                            stack.push((cn.a, bit_off, need_a, inv, None));
                        }
                        continue;
                    }
                    return Ok(None);
                }
                OpCode::Concat => {
                    let lw = cx.wid(cn.b);
                    let Ok(m_lo) = m.extract(0, cx.width_of(cn.b)) else {
                        return Ok(None);
                    };
                    let Ok(m_hi) = m.extract(lw, cx.width_of(cn.a)) else {
                        return Ok(None);
                    };
                    stack.push((cn.b, bit_off, m_lo, inv, None));
                    stack.push((cn.a, bit_off + i32::from(lw), m_hi, inv, None));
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
                    stack.push((cn.a, bit_off - lo as i32, bv_shl(&m_wide, lo), inv, None));
                    continue;
                }
                OpCode::Zext => {
                    let sw = cx.wid(cn.a);
                    let low_m = mask_of(w_cur, sw);
                    if inv {
                        let hi_zero = bv_and(&m, &bv_not(&low_m));
                        let Some(hr) = shift_mask_to_root(&hi_zero, bit_off) else {
                            return Ok(None);
                        };
                        global_post = bv_xor(&global_post, &hr);
                    }
                    let Ok(m_s) = m.extract(0, cx.width_of(cn.a)) else {
                        return Ok(None);
                    };
                    stack.push((cn.a, bit_off, m_s, inv, None));
                    continue;
                }
                OpCode::Shl => {
                    if let Some(s) = cx.const_val(cn.b).and_then(|v| v.to_u64())
                        && s < u64::from(cw)
                    {
                        if inv {
                            let lo_zero = bv_and(&m, &mask_of(w_cur, s as u16));
                            let Some(lr) = shift_mask_to_root(&lo_zero, bit_off) else {
                                return Ok(None);
                            };
                            global_post = bv_xor(&global_post, &lr);
                        }
                        stack.push((cn.a, bit_off + s as i32, bv_lshr(&m, s as u32), inv, None));
                        continue;
                    }
                }
                OpCode::LShr => {
                    if let Some(s) = cx.const_val(cn.b).and_then(|v| v.to_u64())
                        && s < u64::from(cw)
                    {
                        if inv {
                            let hi_zero = bv_and(&m, &bv_not(&mask_of(w_cur, cw - s as u16)));
                            let Some(hr) = shift_mask_to_root(&hi_zero, bit_off) else {
                                return Ok(None);
                            };
                            global_post = bv_xor(&global_post, &hr);
                        }
                        stack.push((cn.a, bit_off - s as i32, bv_shl(&m, s as u32), inv, None));
                        continue;
                    }
                }
                _ => {}
            }
        }
        let as_add = if let Some(c_add) = pending_add {
            Some((cur, false, c_add))
        } else {
            match cn.op {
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
            }
        };
        if let Some((mut raw_x, mut sub_inv, mut c_cur)) = as_add {
            // Fold nested constant `Add`/`Sub` chains (e.g. `(k - x) + c == ~x + (k + 1 + c)`).
            for _ in 0..8 {
                let rn = cx.node(raw_x);
                match rn.op {
                    OpCode::Add => {
                        if let Some((a, c2)) = match (cx.const_val(rn.a), cx.const_val(rn.b)) {
                            (None, Some(c)) => Some((rn.a, c)),
                            (Some(c), None) => Some((rn.b, c)),
                            _ => None,
                        } {
                            c_cur = if sub_inv {
                                BitVec::bin_unchecked(BinOp::Sub, &c_cur, &c2)
                            } else {
                                BitVec::bin_unchecked(BinOp::Add, &c_cur, &c2)
                            };
                            raw_x = a;
                            continue;
                        }
                    }
                    OpCode::Sub => {
                        if let Some(c2) = cx.const_val(rn.b) {
                            c_cur = if sub_inv {
                                BitVec::bin_unchecked(BinOp::Add, &c_cur, &c2)
                            } else {
                                BitVec::bin_unchecked(BinOp::Sub, &c_cur, &c2)
                            };
                            raw_x = rn.a;
                            continue;
                        } else if let Some(k2) = cx.const_val(rn.a) {
                            let kp1 = BitVec::bin_unchecked(BinOp::Add, &k2, &BitVec::one(w_cur));
                            c_cur = if sub_inv {
                                BitVec::bin_unchecked(BinOp::Sub, &c_cur, &kp1)
                            } else {
                                BitVec::bin_unchecked(BinOp::Add, &c_cur, &kp1)
                            };
                            sub_inv = !sub_inv;
                            raw_x = rn.b;
                            continue;
                        }
                    }
                    _ => {}
                }
                break;
            }
            // Split `(a + c)` when `a` has known low zeros below `tz_a` and `c` fills those
            // carry-free low bits (e.g. `(hi_lanes) + 0x4f00ffffffffffff`).
            if !sub_inv {
                let (fa, ga) = super::facts(r, cx, raw_x)?;
                fin = fin.and(ga);
                if let Some(fa) = fa {
                    let live_a = bv_not(&fa.known().known_zero());
                    let tz_a = trailing_zeros(&live_a);
                    let lo_a = if tz_a > 0 && tz_a < u32::from(cw) {
                        mask_of(w_cur, tz_a as u16)
                    } else {
                        BitVec::zero(w_cur)
                    };
                    let c_lo = bv_and(&c_cur, &lo_a);
                    if !c_lo.is_zero() {
                        let m_lo = bv_and(&m, &lo_a);
                        if !m_lo.is_zero() {
                            let v = if inv { bv_not(&c_lo) } else { c_lo };
                            let Some(vr) = shift_mask_to_root(&bv_and(&v, &m_lo), bit_off) else {
                                return Ok(None);
                            };
                            global_post = bv_xor(&global_post, &vr);
                        }
                        let m_hi = bv_and(&m, &bv_not(&lo_a));
                        let c_hi = bv_and(&c_cur, &bv_not(&lo_a));
                        if !m_hi.is_zero() {
                            let tz_c = trailing_zeros(&c_hi);
                            // If `raw_x` is a disjoint `Or(x1, x2)` where `c_hi` only adds at
                            // bit >= `tz_c` above one arm, split into pass-through + add.
                            let rn = cx.node(raw_x);
                            if rn.op == OpCode::Or && tz_c < u32::from(cw) {
                                let (f1, g1) = super::facts(r, cx, rn.a)?;
                                let (f2, g2) = super::facts(r, cx, rn.b)?;
                                fin = fin.and(g1).and(g2);
                                if let (Some(f1), Some(f2)) = (f1, f2) {
                                    let l1 = bv_not(&f1.known().known_zero());
                                    let l2 = bv_not(&f2.known().known_zero());
                                    if bv_and(&l1, &l2).is_zero() {
                                        let below_c = mask_of(w_cur, tz_c as u16);
                                        if bv_and(&l2, &bv_not(&below_c)).is_zero()
                                            && bv_and(&l1, &below_c).is_zero()
                                        {
                                            let m2 = bv_and(&m_hi, &below_c);
                                            let m1 = bv_and(&m_hi, &bv_not(&below_c));
                                            if !m2.is_zero() {
                                                stack.push((rn.b, bit_off, m2, inv, None));
                                            }
                                            if !m1.is_zero() {
                                                stack.push((rn.a, bit_off, m1, inv, Some(c_hi)));
                                            }
                                            continue;
                                        }
                                        if bv_and(&l1, &bv_not(&below_c)).is_zero()
                                            && bv_and(&l2, &below_c).is_zero()
                                        {
                                            let m1 = bv_and(&m_hi, &below_c);
                                            let m2 = bv_and(&m_hi, &bv_not(&below_c));
                                            if !m1.is_zero() {
                                                stack.push((rn.a, bit_off, m1, inv, None));
                                            }
                                            if !m2.is_zero() {
                                                stack.push((rn.b, bit_off, m2, inv, Some(c_hi)));
                                            }
                                            continue;
                                        }
                                    }
                                }
                            }
                            if c_hi.is_zero() {
                                stack.push((raw_x, bit_off, m_hi, inv, None));
                            } else {
                                stack.push((raw_x, bit_off, m_hi, inv, Some(c_hi)));
                            }
                            continue;
                        } else {
                            continue;
                        }
                    }
                }
            }
            let Some(m_root) = shift_mask_to_root(&m, bit_off) else {
                return Ok(None);
            };
            let Some(c_root) = shift_mask_to_root(&c_cur, bit_off) else {
                return Ok(None);
            };
            let hi = u32::from(wb) - leading_zeros(&m_root);
            let tz_m = trailing_zeros(&m_root);
            let c_up_to_hi = bv_and(&c_root, &mask_of(w, hi as u16));
            if c_up_to_hi.is_zero() {
                stack.push((raw_x, bit_off, m, inv ^ sub_inv, None));
                continue;
            }
            let tz_c = trailing_zeros(&c_up_to_hi);
            // Carry starts at `tz_c` (below `tz_c`, `c_root` is 0 so `raw_x` passes through untouched
            // and may itself be a multi-lane SWAR / Or / Xor / Concat sub-expression).
            let lo_cur = tz_c as i32 - bit_off;
            let hi_cur = hi as i32 - bit_off;
            if lo_cur < 0 || hi_cur > i32::from(cw) {
                return Ok(None);
            }
            let lane_span_cur = bv_shl(&mask_of(w_cur, (hi - tz_c) as u16), lo_cur as u32);
            let lane_span_root = bv_shl(&mask_of(w, (hi - tz_c) as u16), tz_c);
            let m_below_cur = bv_and(&m, &mask_of(w_cur, lo_cur as u16));
            if !m_below_cur.is_zero() {
                stack.push((raw_x, bit_off, m_below_cur, inv ^ sub_inv, None));
            }
            let dem_hi = bv_and(&m_root, &lane_span_root);
            if !dem_hi.is_zero() {
                let Some((bx, sel_l, mut pre_l)) =
                    peel_lane_base(r, cx, raw_x, bit_off, lane_span_cur, &mut fin)?
                else {
                    return Ok(None);
                };
                if sub_inv {
                    pre_l = bv_xor(&pre_l, &lane_span_root);
                }
                if !accept_base(
                    &mut base_id,
                    &mut sel_cond,
                    &mut sel_k1,
                    &mut sel_k2,
                    bx,
                    sel_l,
                ) {
                    return Ok(None);
                }
                if inv {
                    global_post = bv_xor(&global_post, &dem_hi);
                }
                let cm = bv_and(&c_root, &lane_span_root);
                if hi - tz_c == 1 {
                    passthrough.push((dem_hi, bv_and(&bv_xor(&pre_l, &cm), &dem_hi)));
                } else {
                    let _ = tz_m;
                    if !add_sources.contains(&cur) {
                        add_sources.push(cur);
                    }
                    frags.push(LaneFrag {
                        demanded: dem_hi,
                        lo: tz_c,
                        hi,
                        pre: bv_and(&pre_l, &lane_span_root),
                        cm,
                    });
                }
            }
            continue;
        }
        let Some((bx, sel_p, mut pre_p)) = peel_lane_base(r, cx, cur, bit_off, m, &mut fin)? else {
            return Ok(None);
        };
        let Some(m_root) = shift_mask_to_root(&m, bit_off) else {
            return Ok(None);
        };
        if inv {
            pre_p = bv_xor(&pre_p, &m_root);
        }
        if !accept_base(
            &mut base_id,
            &mut sel_cond,
            &mut sel_k1,
            &mut sel_k2,
            bx,
            sel_p,
        ) {
            return Ok(None);
        }
        passthrough.push((m_root, pre_p));
    }

    let Some(base) = base_id else {
        return Ok(None);
    };
    if frags.is_empty() || (add_sources.len() < 2 && orig_swar_lo_mask.is_none()) {
        return Ok(None);
    }
    // Combine passthrough bits first so lanes missing their carry-seed bit `lo` can reclaim it
    // directly from passthrough.
    let mut pass_mask = BitVec::zero(w);
    let mut pass_pre = BitVec::zero(w);
    for (m, pre) in &passthrough {
        if !bv_and(&pass_mask, m).is_zero() {
            return Ok(None);
        }
        pass_mask = bv_or(&pass_mask, m);
        pass_pre = bv_or(&pass_pre, &bv_and(pre, m));
    }
    // Sort fragments by `(lo asc, hi desc)` so the widest carrier lane at each `lo` is created first
    // and shorter/complementary sparse fragments at the same `lo` merge into it.
    frags.sort_by(|a, b| a.lo.cmp(&b.lo).then_with(|| b.hi.cmp(&a.hi)));
    let mut merged: Vec<LaneFrag> = Vec::new();
    let mut post_h = global_post;
    for frag in frags {
        let mut did_merge = false;
        for dst in &mut merged {
            if dst.lo != frag.lo || dst.hi < frag.hi {
                continue;
            }
            if !bv_and(&dst.demanded, &frag.demanded).is_zero() {
                return Ok(None);
            }
            let below_f = bv_shl(&mask_of(w, (frag.hi - frag.lo - 1) as u16), frag.lo);
            let f_top = bv_shl(&BitVec::one(w), frag.hi - 1);
            let same_below = bv_and(&bv_xor(&dst.pre, &frag.pre), &below_f).is_zero()
                && bv_and(&bv_xor(&dst.cm, &frag.cm), &below_f).is_zero();
            if same_below {
                let top_diff = bv_and(
                    &bv_xor(&bv_xor(&dst.pre, &dst.cm), &bv_xor(&frag.pre, &frag.cm)),
                    &f_top,
                );
                // If `frag.hi < dst.hi` (strict prefix) and `frag` demands `f_top`, `top_diff`
                // can be absorbed into `post_h` ONLY on `frag.demanded & f_top` (pure XOR at MSB!).
                let fix = bv_and(&top_diff, &frag.demanded);
                post_h = bv_xor(&post_h, &fix);
                dst.demanded = bv_or(&dst.demanded, &frag.demanded);
                did_merge = true;
                break;
            }
            // Bitwise-complement lane match on `[lo .. frag.hi - 1)`:
            // `(u + k1) + ((~u) + k2) == (1<<frag.hi) - (1<<lo)` iff
            // `pre1 ^ pre2 == below_f` and `(k1 & below_f) + (k2 & below_f) == 1 << (frag.hi - 1)`.
            if bv_and(&bv_xor(&dst.pre, &frag.pre), &below_f) == below_f {
                let ks = BitVec::bin_unchecked(
                    BinOp::Add,
                    &bv_and(&dst.cm, &below_f),
                    &bv_and(&frag.cm, &below_f),
                );
                if ks == f_top {
                    // On `frag.demanded & below_f`: `frag == ~dst`.
                    // At `f_top`: `~dst` already flips `carry_dst -> ~carry_dst == carry_frag`,
                    // leaving only `(dst.pre ^ dst.cm ^ frag.pre ^ frag.cm) & f_top`.
                    let mut fix = bv_and(&frag.demanded, &below_f);
                    let top_delta = bv_and(
                        &bv_xor(&bv_xor(&dst.pre, &dst.cm), &bv_xor(&frag.pre, &frag.cm)),
                        &bv_and(&frag.demanded, &f_top),
                    );
                    fix = bv_or(&fix, &top_delta);
                    // Wait: at `f_top`, `~dst` flips `carry_dst` without changing `pre ^ cm` parity,
                    // so `frag[f_top] == dst[f_top] ^ 1 ^ top_delta`! Flip `f_top` in `fix` too.
                    fix = bv_xor(&fix, &bv_and(&frag.demanded, &f_top));
                    post_h = bv_xor(&post_h, &fix);
                    dst.demanded = bv_or(&dst.demanded, &frag.demanded);
                    did_merge = true;
                    break;
                }
            }
        }
        if !did_merge {
            merged.push(frag);
        }
    }
    if merged.len() < 2 {
        return Ok(None);
    }
    // First reclaim any missing carry-seed bit `lo` from `passthrough` BEFORE downward expansion
    // so `lo` is still the true carry-entry bit `tz(lane.cm)`.
    for lane in &mut merged {
        let lo_bit = bv_shl(&BitVec::one(w), lane.lo);
        if bv_and(&lane.demanded, &lo_bit).is_zero() {
            if bv_and(&pass_mask, &lo_bit) != lo_bit
                || !bv_and(&bv_xor(&sel_k1, &sel_k2), &lo_bit).is_zero()
            {
                return Ok(None);
            }
            pass_mask = bv_and(&pass_mask, &bv_not(&lo_bit));
            let fix_b = bv_and(&bv_xor(&bv_xor(&pass_pre, &lane.pre), &lo_bit), &lo_bit);
            post_h = bv_xor(&post_h, &fix_b);
            lane.demanded = bv_or(&lane.demanded, &lo_bit);
        }
    }
    // Now expand each lane downward across carry-free low passthrough bits (`konst_l == 0` below `lo`)
    // to the natural byte/nibble boundary so SWAR adders canonicalize to uniform `0x7f..7f`/`0x80..80`
    // masks instead of leaving `ctz(c_j)` low bits split out into the `^` mask (`0x7e`/`0x81`, `0x78`/`0x87`).
    let mut expanded_low = BitVec::zero(w);
    let orig_ranges: Vec<(u32, u32)> = merged.iter().map(|l| (l.lo, l.hi)).collect();
    for (idx, lane) in merged.iter_mut().enumerate() {
        let align = if lane.hi.is_multiple_of(8) {
            8u32
        } else if lane.hi.is_multiple_of(4) {
            4u32
        } else {
            0u32
        };
        if align != 0 {
            let target_lo = lane.lo & !(align - 1);
            if target_lo < lane.lo {
                let span = bv_shl(&mask_of(w, (lane.lo - target_lo) as u16), target_lo);
                let overlaps_other = orig_ranges
                    .iter()
                    .enumerate()
                    .any(|(j, &(olo, ohi))| j != idx && !(ohi <= target_lo || olo >= lane.lo));
                if !overlaps_other && bv_and(&pass_mask, &span) == span {
                    pass_mask = bv_and(&pass_mask, &bv_not(&span));
                    lane.lo = target_lo;
                    lane.demanded = bv_or(&lane.demanded, &span);
                    lane.pre = bv_or(
                        &bv_and(&lane.pre, &bv_not(&span)),
                        &bv_and(&pass_pre, &span),
                    );
                    expanded_low = bv_or(&expanded_low, &span);
                }
            }
        }
    }
    let mut claimed = BitVec::zero(w);
    let mut mask_l = BitVec::zero(w);
    let mut pre_l = BitVec::zero(w);
    let mut konst_l = BitVec::zero(w);
    let mut mask_h = BitVec::zero(w);
    for lane in &merged {
        let full_m = bv_shl(&mask_of(w, (lane.hi - lane.lo) as u16), lane.lo);
        // Every bit of `[lo..hi)` must now be accounted for.
        if lane.demanded != full_m || !bv_and(&claimed, &full_m).is_zero() {
            return Ok(None);
        }
        claimed = bv_or(&claimed, &full_m);
        let msb = bv_shl(&BitVec::one(w), lane.hi - 1);
        let lo_m = bv_xor(&full_m, &msb);
        mask_l = bv_or(&mask_l, &lo_m);
        pre_l = bv_or(&pre_l, &bv_and(&lane.pre, &lo_m));
        konst_l = bv_or(&konst_l, &bv_and(&lane.cm, &lo_m));
        mask_h = bv_or(&mask_h, &msb);
        post_h = bv_xor(&post_h, &bv_and(&bv_xor(&lane.pre, &lane.cm), &msb));
    }
    if !bv_and(&claimed, &pass_mask).is_zero() {
        return Ok(None);
    }
    mask_h = bv_or(&mask_h, &pass_mask);
    post_h = bv_xor(&post_h, &bv_and(&pass_pre, &pass_mask));

    // When only one SWAR adder was present (no multi-lane merge), only commit as a strictly
    // terminating canonicalization when `mask_l` strictly expands over the input SWAR mask.
    let single_canon = add_sources.len() < 2;
    if single_canon {
        let Some(orig_lo) = orig_swar_lo_mask else {
            return Ok(None);
        };
        if bv_and(&orig_lo, &mask_l) != orig_lo || mask_l == orig_lo {
            return Ok(None);
        }
    }

    // Check whether an existing pre-XORed base `u` from `add_sources` (such as a live
    // `select(cond, c1, c2) ^ base`) already matches `(pre_l, sel_k1, sel_k2)` on the carry-active
    // bits `mask_l & !expanded_low` and has matching `cond`-delta on `mask_h | expanded_low`.
    // Reusing `u` avoids minting a duplicate `select` differing only in carry-free MSBs/low bits.
    let active = bv_or(&mask_l, &mask_h);
    let absorbable = bv_or(&mask_h, &expanded_low);
    let absorb_post = bv_and(&post_h, &bv_not(&absorbable)).is_zero();
    let strict_lo = bv_and(&mask_l, &bv_not(&expanded_low));
    let k1_base = bv_xor(&bv_and(&sel_k1, &active), &pre_l);
    let k2_base = bv_xor(&bv_and(&sel_k2, &active), &pre_l);
    let mut reused_u: Option<(u32, BitVec)> = None;
    for &src_add in &add_sources {
        let an = cx.node(src_add);
        let non_const = if cx.is_const(an.b) {
            an.a
        } else if cx.is_const(an.a) {
            an.b
        } else {
            continue;
        };
        let mn = cx.node(non_const);
        let cand_u = if mn.op == OpCode::And {
            if cx.is_const(mn.b) {
                mn.a
            } else if cx.is_const(mn.a) {
                mn.b
            } else {
                non_const
            }
        } else {
            non_const
        };
        if cx.wid(cand_u) != wb {
            continue;
        }
        let Some((ub, usel, upre)) = peel_lane_base(r, cx, cand_u, 0, active, &mut fin)? else {
            continue;
        };
        if ub != base {
            continue;
        }
        let (uk1, uk2) = match (sel_cond, usel) {
            (Some(c), Some((uc, ck1, ck2))) if uc == c => {
                (bv_xor(&ck1, &upre), bv_xor(&ck2, &upre))
            }
            (Some(c), Some((uc, ck1, ck2))) if complementary_conds(cx, c, uc) => {
                (bv_xor(&ck2, &upre), bv_xor(&ck1, &upre))
            }
            (None, None) => (upre, upre),
            (Some(_), None) => (upre, upre),
            _ => continue,
        };
        if bv_and(&uk1, &strict_lo) != bv_and(&k1_base, &strict_lo)
            || bv_and(&uk2, &strict_lo) != bv_and(&k2_base, &strict_lo)
        {
            continue;
        }
        if bv_and(&bv_xor(&uk1, &uk2), &absorbable)
            != bv_and(&bv_xor(&k1_base, &k2_base), &absorbable)
        {
            continue;
        }
        let delta = bv_and(&bv_xor(&uk1, &k1_base), &absorbable);
        let rp = bv_xor(&post_h, &delta);
        if !absorb_post || rp.is_zero() || sel_cond.is_some() {
            reused_u = Some((cand_u, rp));
            break;
        }
    }

    let before = cx.len() as u32;
    let e = r.build(cx, |cx| {
        let base_w = if cx.wid(base) > wb {
            cx.c_extract(base, 0, wb)?
        } else {
            base
        };
        let ml = cx.mk_const(&mask_l)?;
        let kl = cx.mk_const(&konst_l)?;
        let mh = cx.mk_const(&mask_h)?;
        if let Some((u, rem_post)) = reused_u {
            let ul = cx.c_bin(BinOp::And, u, ml)?;
            let sum_l = cx.c_bin(BinOp::Add, ul, kl)?;
            let uh = cx.c_bin(BinOp::And, u, mh)?;
            let comb = cx.c_bin(BinOp::Xor, sum_l, uh)?;
            return if rem_post.is_zero() {
                Ok(comb)
            } else {
                let rp = cx.mk_const(&rem_post)?;
                cx.c_bin(BinOp::Xor, comb, rp)
            };
        }
        let (pre_l_use, u_hi_mask, rem_post) = if absorb_post {
            let exp_flip = bv_and(&post_h, &expanded_low);
            let hi_flip = bv_and(&post_h, &mask_h);
            (bv_xor(&pre_l, &exp_flip), hi_flip, BitVec::zero(w))
        } else {
            (pre_l, BitVec::zero(w), post_h)
        };

        if let Some(cond) = sel_cond {
            let k1 = bv_xor(&bv_and(&sel_k1, &active), &bv_or(&pre_l_use, &u_hi_mask));
            let k2 = bv_xor(&bv_and(&sel_k2, &active), &bv_or(&pre_l_use, &u_hi_mask));
            let u = if k1 == k2 {
                if k1.is_zero() {
                    base_w
                } else {
                    let kc = cx.mk_const(&k1)?;
                    cx.c_bin(BinOp::Xor, base_w, kc)?
                }
            } else {
                let c1 = cx.mk_const(&k1)?;
                let c2 = cx.mk_const(&k2)?;
                let s = cx.c_select(cond, c1, c2)?;
                cx.c_bin(BinOp::Xor, base_w, s)?
            };
            let ul = cx.c_bin(BinOp::And, u, ml)?;
            let sum_l = cx.c_bin(BinOp::Add, ul, kl)?;
            let uh = cx.c_bin(BinOp::And, u, mh)?;
            let comb = cx.c_bin(BinOp::Xor, sum_l, uh)?;
            if rem_post.is_zero() {
                Ok(comb)
            } else {
                let rp = cx.mk_const(&rem_post)?;
                cx.c_bin(BinOp::Xor, comb, rp)
            }
        } else if absorb_post {
            let pre_all = bv_or(&pre_l_use, &u_hi_mask);
            let u = if pre_all.is_zero() {
                base_w
            } else {
                let kc = cx.mk_const(&pre_all)?;
                cx.c_bin(BinOp::Xor, base_w, kc)?
            };
            let ul = cx.c_bin(BinOp::And, u, ml)?;
            let sum_l = cx.c_bin(BinOp::Add, ul, kl)?;
            let uh = cx.c_bin(BinOp::And, u, mh)?;
            cx.c_bin(BinOp::Xor, sum_l, uh)
        } else {
            let u_lo = if pre_l_use.is_zero() {
                base_w
            } else {
                let kc = cx.mk_const(&pre_l_use)?;
                cx.c_bin(BinOp::Xor, base_w, kc)?
            };
            let ul = cx.c_bin(BinOp::And, u_lo, ml)?;
            let sum_l = cx.c_bin(BinOp::Add, ul, kl)?;
            let uh = cx.c_bin(BinOp::And, base_w, mh)?;
            let comb = cx.c_bin(BinOp::Xor, sum_l, uh)?;
            let rp = cx.mk_const(&rem_post)?;
            cx.c_bin(BinOp::Xor, comb, rp)
        }
    })?;
    let stops = collect_swar_stops(cx, before, base, sel_cond, reused_u.map(|(u, _)| u));
    super::finish_with(
        r,
        cx,
        PassKind::Bitwise,
        n,
        e,
        before,
        &stops,
        fin,
        single_canon,
    )
    .map(Some)
}

/// Collects every pre-existing non-constant node kept alive by a synthesized SWAR adder
/// (`base`, optional `cond`, and `reused_u` together with its passthrough subtree down to
/// `base`/`cond`), so `region` never counts a surviving base or selector as dying under
/// `Sharing::Ignored`.
fn collect_swar_stops(
    cx: &Context,
    before: u32,
    base: u32,
    cond: Option<u32>,
    reused_u: Option<u32>,
) -> Vec<u32> {
    let mut stops = Vec::new();
    let mut push_stop = |id: u32| {
        if id < before && !cx.is_const(id) && !stops.contains(&id) {
            stops.push(id);
        }
    };
    push_stop(base);
    if let Some(c) = cond {
        push_stop(c);
    }
    if let Some(u) = reused_u {
        let mut stack = vec![u];
        while let Some(cur) = stack.pop() {
            if cur >= before || cx.is_const(cur) || stops.contains(&cur) {
                continue;
            }
            stops.push(cur);
            if cur != base && Some(cur) != cond && stops.len() < 32 {
                stack.extend(cx.node(cur).children());
            }
        }
    }
    stops
}

/// Canonical per-bit semantics of a bit inside a width `<= 64` word built from bitwise ops,
/// shifts, slices, concats, constant adds/subs, SWAR adders, and 1-bit constant-arm `select`s
/// over a single `(base, cond)` pair.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum BitLane {
    /// Constant bit `0` or `1`.
    Const(bool),
    /// Pure passthrough of bit `src_bit` of `base`, XORed with `flip0` (`cond=false`) / `flip1` (`cond=true`).
    Pass {
        src_bit: u8,
        flip0: bool,
        flip1: bool,
    },
    /// Bit `src_bit` of `((base ^ pre) + c) ^ post` with exact carry entry bit `lo < src_bit`:
    /// - `c_low` is masked to `[lo..src_bit)` and has bit `lo` set,
    /// - `pre0_low` (`cond=false`) and `pre1_low` (`cond=true`) are masked to `[lo..src_bit)`
    ///   with bit `lo` of `pre0_low` canonicalized to `0` (complementing `[lo..src_bit)`,
    ///   negating `c_low`, and flipping `(flip0, flip1)` whenever `pre0[lo] == 1`),
    /// - `has_top`: `true` for `(base[src_bit] ^ flip) ^ carry`, `false` for `flip ^ carry`
    ///   (pure carry-out bit before SWAR MSB XOR).
    AddBit {
        src_bit: u8,
        lo: u8,
        has_top: bool,
        pre0_low: u64,
        pre1_low: u64,
        c_low: u64,
        flip0: bool,
        flip1: bool,
    },
    Opaque,
}

impl BitLane {
    #[inline]
    pub(super) fn invert(self) -> Self {
        match self {
            BitLane::Const(v) => BitLane::Const(!v),
            BitLane::Pass {
                src_bit,
                flip0,
                flip1,
            } => BitLane::Pass {
                src_bit,
                flip0: !flip0,
                flip1: !flip1,
            },
            BitLane::AddBit {
                src_bit,
                lo,
                has_top,
                pre0_low,
                pre1_low,
                c_low,
                flip0,
                flip1,
            } => BitLane::AddBit {
                src_bit,
                lo,
                has_top,
                pre0_low,
                pre1_low,
                c_low,
                flip0: !flip0,
                flip1: !flip1,
            },
            BitLane::Opaque => BitLane::Opaque,
        }
    }

    #[inline]
    pub(super) fn flip_cond(self, f0: bool, f1: bool) -> Self {
        match self {
            BitLane::Const(v) => {
                if f0 == f1 {
                    BitLane::Const(v ^ f0)
                } else {
                    BitLane::Opaque
                }
            }
            BitLane::Pass {
                src_bit,
                flip0,
                flip1,
            } => BitLane::Pass {
                src_bit,
                flip0: flip0 ^ f0,
                flip1: flip1 ^ f1,
            },
            BitLane::AddBit {
                src_bit,
                lo,
                has_top,
                pre0_low,
                pre1_low,
                c_low,
                flip0,
                flip1,
            } => BitLane::AddBit {
                src_bit,
                lo,
                has_top,
                pre0_low,
                pre1_low,
                c_low,
                flip0: flip0 ^ f0,
                flip1: flip1 ^ f1,
            },
            BitLane::Opaque => BitLane::Opaque,
        }
    }

    /// Canonical constructor for `AddBit` over `[lo..src_bit)`.
    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn make_add(
        src_bit: u8,
        lo: u8,
        has_top: bool,
        pre0: u64,
        pre1: u64,
        c: u64,
        mut flip0: bool,
        mut flip1: bool,
    ) -> Self {
        let low_span = ((1u128 << src_bit) - (1u128 << lo)) as u64;
        let mut c_low = c & low_span;
        let mut pre0_low = pre0 & low_span;
        let mut pre1_low = pre1 & low_span;
        if ((pre0_low >> lo) & 1) != 0 {
            pre0_low ^= low_span;
            pre1_low ^= low_span;
            c_low = c_low.wrapping_neg() & low_span;
            flip0 = !flip0;
            flip1 = !flip1;
        }
        BitLane::AddBit {
            src_bit,
            lo,
            has_top,
            pre0_low,
            pre1_low,
            c_low,
            flip0,
            flip1,
        }
    }

    /// Swap `cond=false` and `cond=true` branches while preserving canonical `pre0_low[lo] == 0`.
    #[inline]
    pub(super) fn swap_cond(self) -> Self {
        match self {
            BitLane::Const(v) => BitLane::Const(v),
            BitLane::Pass {
                src_bit,
                flip0,
                flip1,
            } => BitLane::Pass {
                src_bit,
                flip0: flip1,
                flip1: flip0,
            },
            BitLane::AddBit {
                src_bit,
                lo,
                has_top,
                pre0_low,
                pre1_low,
                c_low,
                flip0,
                flip1,
            } => BitLane::make_add(
                src_bit, lo, has_top, pre1_low, pre0_low, c_low, flip1, flip0,
            ),
            BitLane::Opaque => BitLane::Opaque,
        }
    }

    /// Returns `Some(false)` if `self == other` identically, `Some(true)` if `self == !other`
    /// identically, or `None` if incompatible.
    #[inline]
    pub(super) fn rel_to(self, other: Self) -> Option<bool> {
        if self == other {
            Some(false)
        } else if self == other.invert() {
            Some(true)
        } else {
            None
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct LaneSig {
    pub(super) width: u16,
    pub(super) base: Option<u32>,
    pub(super) cond: Option<u32>,
    pub(super) bits: [BitLane; 64],
}

impl LaneSig {
    fn const_sig(width: u16, v: u64) -> Self {
        let mut bits = [BitLane::Const(false); 64];
        for (i, slot) in bits.iter_mut().enumerate().take(usize::from(width)) {
            *slot = BitLane::Const(((v >> i) & 1) != 0);
        }
        Self {
            width,
            base: None,
            cond: None,
            bits,
        }
    }

    fn base_sig(id: u32, width: u16) -> Self {
        let mut bits = [BitLane::Const(false); 64];
        for (i, slot) in bits.iter_mut().enumerate().take(usize::from(width)) {
            *slot = BitLane::Pass {
                src_bit: i as u8,
                flip0: false,
                flip1: false,
            };
        }
        Self {
            width,
            base: Some(id),
            cond: None,
            bits,
        }
    }

    fn opaque_sig(width: u16) -> Self {
        let mut bits = [BitLane::Const(false); 64];
        for slot in bits.iter_mut().take(usize::from(width)) {
            *slot = BitLane::Opaque;
        }
        Self {
            width,
            base: None,
            cond: None,
            bits,
        }
    }

    fn swap_cond(&mut self, new_cond: u32) {
        self.cond = Some(new_cond);
        for slot in self.bits.iter_mut().take(usize::from(self.width)) {
            *slot = slot.swap_cond();
        }
    }

    pub(super) fn has_opaque(&self) -> bool {
        self.bits[..usize::from(self.width)]
            .iter()
            .any(|b| matches!(b, BitLane::Opaque))
    }

    pub(super) fn has_add(&self) -> bool {
        self.bits[..usize::from(self.width)]
            .iter()
            .any(|b| matches!(b, BitLane::AddBit { .. }))
    }
}

fn align_lane_sigs(
    cx: &Context,
    a: &LaneSig,
    b: &LaneSig,
) -> Option<(Option<u32>, Option<u32>, LaneSig)> {
    let base = match (a.base, b.base) {
        (None, x) | (x, None) => x,
        (Some(x), Some(y)) if x == y => Some(x),
        _ => return None,
    };
    let mut b_aligned = b.clone();
    let cond = match (a.cond, b.cond) {
        (None, c) | (c, None) => c,
        (Some(c1), Some(c2)) if c1 == c2 => Some(c1),
        (Some(c1), Some(c2)) if complementary_conds(cx, c1, c2) => {
            b_aligned.swap_cond(c1);
            Some(c1)
        }
        _ => return None,
    };
    Some((base, cond, b_aligned))
}

fn lane_add_const(a: &LaneSig, c: u64) -> LaneSig {
    #[derive(Clone, Copy)]
    enum Carry {
        Zero,
        One,
        Chain {
            lo: u8,
            src_base: u8,
            pre0: u64,
            pre1: u64,
            c: u64,
        },
        Unknown,
    }
    let w = a.width;
    let mut bits = [BitLane::Opaque; 64];
    let mut carry = Carry::Zero;
    for i in 0..usize::from(w) {
        let ci = ((c >> i) & 1) != 0;
        let ai = a.bits[i];
        match (carry, ai) {
            (Carry::Zero, BitLane::Const(v)) => {
                bits[i] = BitLane::Const(v ^ ci);
                carry = if v && ci { Carry::One } else { Carry::Zero };
            }
            (
                Carry::Zero,
                BitLane::Pass {
                    src_bit,
                    flip0,
                    flip1,
                },
            ) => {
                if !ci {
                    bits[i] = ai;
                } else {
                    bits[i] = BitLane::Pass {
                        src_bit,
                        flip0: !flip0,
                        flip1: !flip1,
                    };
                    carry = Carry::Chain {
                        lo: i as u8,
                        src_base: src_bit,
                        pre0: if flip0 { 1u64 << src_bit } else { 0 },
                        pre1: if flip1 { 1u64 << src_bit } else { 0 },
                        c: 1u64 << src_bit,
                    };
                }
            }
            (Carry::Zero, BitLane::AddBit { .. } | BitLane::Opaque) => {
                if !ci {
                    bits[i] = ai;
                } else if i + 1 == usize::from(w) {
                    // Adding 1 at the top bit `w - 1` cannot carry out: it simply flips that bit.
                    bits[i] = ai.invert();
                } else {
                    bits[i] = BitLane::Opaque;
                    carry = Carry::Unknown;
                }
            }
            (Carry::One, BitLane::Const(v)) => {
                let sum = u8::from(v) + u8::from(ci) + 1;
                bits[i] = BitLane::Const((sum & 1) != 0);
                carry = if sum >= 2 { Carry::One } else { Carry::Zero };
            }
            (
                Carry::One,
                BitLane::Pass {
                    src_bit,
                    flip0,
                    flip1,
                },
            ) => {
                if ci {
                    // `a[i] + 1 + 1 == a[i]` with carry-out proved `1`.
                    bits[i] = ai;
                } else {
                    // `a[i] + 0 + 1` starts a carry chain identical to `Carry::Zero` with `ci = 1`.
                    bits[i] = BitLane::Pass {
                        src_bit,
                        flip0: !flip0,
                        flip1: !flip1,
                    };
                    carry = Carry::Chain {
                        lo: i as u8,
                        src_base: src_bit,
                        pre0: if flip0 { 1u64 << src_bit } else { 0 },
                        pre1: if flip1 { 1u64 << src_bit } else { 0 },
                        c: 1u64 << src_bit,
                    };
                }
            }
            (Carry::One, BitLane::AddBit { .. } | BitLane::Opaque) => {
                if ci {
                    bits[i] = ai;
                } else if i + 1 == usize::from(w) {
                    bits[i] = ai.invert();
                } else {
                    bits[i] = BitLane::Opaque;
                    carry = Carry::Unknown;
                }
            }
            (
                Carry::Chain {
                    lo,
                    src_base,
                    pre0,
                    pre1,
                    c: c_acc,
                },
                BitLane::Const(v),
            ) => {
                if (!v && !ci) || (v && ci) {
                    let top_src = src_base.saturating_add(i as u8 - lo);
                    if top_src < 64 {
                        bits[i] = BitLane::make_add(
                            top_src, src_base, false, pre0, pre1, c_acc, false, false,
                        );
                    } else {
                        bits[i] = BitLane::Opaque;
                    }
                    // `0 + 0 + cin <= 1` -> carry-out `0`; `1 + 1 + cin >= 2` -> carry-out `1`.
                    carry = if v { Carry::One } else { Carry::Zero };
                } else {
                    bits[i] = BitLane::Opaque;
                    carry = Carry::Unknown;
                }
            }
            (
                Carry::Chain {
                    lo,
                    src_base,
                    mut pre0,
                    mut pre1,
                    c: mut c_acc,
                },
                BitLane::Pass {
                    src_bit,
                    flip0,
                    flip1,
                },
            ) => {
                let expected_src = src_base.saturating_add(i as u8 - lo);
                if src_bit == expected_src && src_bit < 64 {
                    bits[i] = BitLane::make_add(
                        src_bit,
                        src_base,
                        true,
                        pre0,
                        pre1,
                        c_acc,
                        flip0 ^ ci,
                        flip1 ^ ci,
                    );
                    if flip0 {
                        pre0 |= 1u64 << src_bit;
                    }
                    if flip1 {
                        pre1 |= 1u64 << src_bit;
                    }
                    if ci {
                        c_acc |= 1u64 << src_bit;
                    }
                    carry = Carry::Chain {
                        lo,
                        src_base,
                        pre0,
                        pre1,
                        c: c_acc,
                    };
                } else {
                    bits[i] = BitLane::Opaque;
                    carry = Carry::Unknown;
                }
            }
            (Carry::Chain { .. } | Carry::Unknown, _) => {
                bits[i] = BitLane::Opaque;
                carry = Carry::Unknown;
            }
        }
    }
    LaneSig {
        width: w,
        base: a.base,
        cond: a.cond,
        bits,
    }
}

fn lane_neg(a: &LaneSig) -> LaneSig {
    let mut inv = a.clone();
    for slot in inv.bits.iter_mut().take(usize::from(a.width)) {
        *slot = slot.invert();
    }
    lane_add_const(&inv, 1)
}

fn lane_sub_from_const(a: &LaneSig, k: u64) -> LaneSig {
    let mut inv = a.clone();
    for slot in inv.bits.iter_mut().take(usize::from(a.width)) {
        *slot = slot.invert();
    }
    lane_add_const(&inv, k.wrapping_add(1))
}

/// Exact bit-wise addition of two aligned `LaneSig`s whose non-constant bits are disjoint:
/// decomposes each side into `var + const_bits`, merges disjoint `var`s with zero carries, and
/// feeds the combined constant `const_a + const_b` into [`lane_add_const`].
fn lane_add_sigs(cx: &Context, a: &LaneSig, b: &LaneSig) -> LaneSig {
    let w = a.width;
    let Some((base, cond, b_al)) = align_lane_sigs(cx, a, b) else {
        return LaneSig::opaque_sig(w);
    };
    let mut merged = [BitLane::Const(false); 64];
    let mut ka = 0u64;
    let mut kb = 0u64;
    for i in 0..usize::from(w) {
        match (a.bits[i], b_al.bits[i]) {
            (BitLane::Const(va), BitLane::Const(vb)) => {
                if va {
                    ka |= 1u64 << i;
                }
                if vb {
                    kb |= 1u64 << i;
                }
            }
            (BitLane::Const(v), x) => {
                if v {
                    ka |= 1u64 << i;
                }
                merged[i] = x;
            }
            (x, BitLane::Const(v)) => {
                if v {
                    kb |= 1u64 << i;
                }
                merged[i] = x;
            }
            _ => {
                // Both sides vary at bit `i`: their sum may carry out of it, so this bit and
                // every bit above it are unknown (`lane_add_const` reads an opaque bit as one
                // operand's, which never carries without a constant bit beside it).
                merged[i..usize::from(w)].fill(BitLane::Opaque);
                break;
            }
        }
    }
    let var_sig = LaneSig {
        width: w,
        base,
        cond,
        bits: merged,
    };
    lane_add_const(&var_sig, ka.wrapping_add(kb))
}

/// Flattens an additive chain `K + Σ (+t_j) + Σ (-s_k)` rooted at `id` and evaluates it via
/// exact disjoint-variable merging: `Σ var(t_j) + Σ var(~s_k) + (K + Σ const(t_j) + Σ (const(~s_k) + 1))`.
/// Handles idioms such as `-%10 - %11 - 1 == ~(%10 | %11)` and `((x ^ c) & m) + (y | (~x & ~m) ^ d) + k`
/// where intermediate pairwise sums would carry across non-constant bits even though the total constant cancels.
fn lane_add_chain(
    cx: &Context,
    id: u32,
    w: u16,
    memo: &crate::hash::IdMap<u32, LaneSig>,
) -> Option<LaneSig> {
    let mut terms: Vec<(u32, bool)> = Vec::new();
    let mut konst = 0u64;
    let mut stack = vec![(id, false)];
    let mut steps = 0usize;
    while let Some((cur, neg)) = stack.pop() {
        steps += 1;
        if steps > 32 {
            return None;
        }
        if let Some(v) = cx.const_val(cur).and_then(|c| c.to_u64()) {
            konst = if neg {
                konst.wrapping_sub(v)
            } else {
                konst.wrapping_add(v)
            };
            continue;
        }
        let n = cx.node(cur);
        match n.op {
            OpCode::Add => {
                stack.push((n.b, neg));
                stack.push((n.a, neg));
            }
            OpCode::Sub => {
                stack.push((n.b, !neg));
                stack.push((n.a, neg));
            }
            OpCode::Neg => {
                stack.push((n.a, !neg));
            }
            _ => {
                terms.push((cur, neg));
            }
        }
    }
    if terms.len() < 2 {
        return None;
    }
    let mut base: Option<u32> = None;
    let mut cond: Option<u32> = None;
    let mut merged = [BitLane::Const(false); 64];
    for &(tid, neg) in &terms {
        let mut s = memo.get(&tid)?.clone();
        if neg {
            for slot in s.bits.iter_mut().take(usize::from(w)) {
                *slot = slot.invert();
            }
            konst = konst.wrapping_add(1);
        }
        match (base, s.base) {
            (None, b) => base = b,
            (Some(_), None) => {}
            (Some(b1), Some(b2)) if b1 == b2 => {}
            _ => return None,
        }
        match (cond, s.cond) {
            (None, c) => cond = c,
            (Some(_), None) => {}
            (Some(c1), Some(c2)) if c1 == c2 => {}
            (Some(c1), Some(c2)) if complementary_conds(cx, c1, c2) => {
                s.swap_cond(c1);
            }
            _ => return None,
        }
        let mut tk = 0u64;
        for i in 0..usize::from(w) {
            match s.bits[i] {
                BitLane::Const(false) => {}
                BitLane::Const(true) => tk |= 1u64 << i,
                BitLane::Opaque => return None,
                x => {
                    if !matches!(merged[i], BitLane::Const(false)) {
                        return None;
                    }
                    merged[i] = x;
                }
            }
        }
        konst = konst.wrapping_add(tk);
    }
    let var_sig = LaneSig {
        width: w,
        base,
        cond,
        bits: merged,
    };
    let out = lane_add_const(&var_sig, konst);
    (!out.has_opaque()).then_some(out)
}

/// Extracts a `cond`-independent modular-addition lane `u_p = ((base ^ pre)[s..s+p] + c) mod 2^p`
/// occupying bits `s..s+p` (`2 <= p <= w - s`, `p <= 8`), returning `(p, pre_eff, c_eff, flip_mask)`
/// (shifted down to bits `0..p`), where `bits[s + j]` equals `u_p[j]` if `flip_mask[j] == 0` and
/// `!u_p[j]` if `flip_mask[j] == 1`. When `allow_bit_flips == false`, requires `flip_mask == 0`.
/// Self-verified by running [`lane_add_const`] and checking [`BitLane::rel_to`] at every bit.
pub(super) fn extract_mod_add_lane(
    bits: &[BitLane; 64],
    s: usize,
    w: u16,
    max_len: usize,
    allow_bit_flips: bool,
) -> Option<(usize, u64, u64, u64)> {
    let wu = usize::from(w);
    if s >= wu || max_len < 2 {
        return None;
    }
    let max_p = (wu - s).min(8).min(max_len);
    // Find the highest `AddBit` in `s..s+max_p` whose `lo >= s` and `has_top == true`.
    let mut top_idx: Option<usize> = None;
    for (i, &bi) in bits.iter().enumerate().skip(s).take(max_p) {
        if let BitLane::AddBit {
            src_bit,
            lo,
            has_top: true,
            pre0_low,
            pre1_low,
            flip0,
            flip1,
            ..
        } = bi
            && usize::from(src_bit) == i
            && usize::from(lo) >= s
            && pre0_low == pre1_low
            && flip0 == flip1
        {
            top_idx = Some(i);
        }
    }
    let top_i = top_idx?;
    let p = top_i - s + 1;
    let BitLane::AddBit {
        lo,
        pre0_low,
        c_low,
        flip0: f_top,
        ..
    } = bits[top_i]
    else {
        return None;
    };
    let lo_us = usize::from(lo);
    let BitLane::Pass {
        src_bit: lo_sb,
        flip0: f_lo,
        flip1: f1_lo,
    } = bits[lo_us]
    else {
        return None;
    };
    if usize::from(lo_sb) != lo_us || f_lo != f1_lo {
        return None;
    }
    let span_lo_top = ((1u128 << top_i) - (1u128 << lo_us)) as u64;
    let try_polarity = |neg_u: bool| -> Option<(usize, u64, u64, u64)> {
        let (mut pre_raw, c_raw) = if !neg_u {
            (
                pre0_low & span_lo_top,
                (c_low & span_lo_top) | if f_top { 1u64 << top_i } else { 0 },
            )
        } else {
            (
                (pre0_low ^ span_lo_top) & span_lo_top,
                (c_low.wrapping_neg() & span_lo_top) | if !f_top { 1u64 << top_i } else { 0 },
            )
        };
        for (i, &bi) in bits.iter().enumerate().take(lo_us).skip(s) {
            let BitLane::Pass {
                src_bit,
                flip0,
                flip1,
            } = bi
            else {
                return None;
            };
            if usize::from(src_bit) != i || flip0 != flip1 {
                return None;
            }
            if flip0 {
                pre_raw |= 1u64 << i;
            }
        }
        // Self-verify: synthesize `((base ^ pre_raw) + c_raw)` on `s..s+p` and check `rel_to`.
        let mut synth = LaneSig::const_sig(w, 0);
        for (i, slot) in synth.bits.iter_mut().enumerate().skip(s).take(p) {
            let f = ((pre_raw >> i) & 1) != 0;
            *slot = BitLane::Pass {
                src_bit: i as u8,
                flip0: f,
                flip1: f,
            };
        }
        let added = lane_add_const(&synth, c_raw);
        let mut flip_mask = 0u64;
        for j in 0..p {
            let rel = added.bits[s + j].rel_to(bits[s + j])?;
            if rel {
                if !allow_bit_flips {
                    return None;
                }
                flip_mask |= 1u64 << j;
            }
        }
        let pmask = (1u64 << p) - 1;
        Some((p, (pre_raw >> s) & pmask, (c_raw >> s) & pmask, flip_mask))
    };
    let prefer_neg = !f_lo;
    try_polarity(prefer_neg)
        .or_else(|| allow_bit_flips.then(|| try_polarity(!prefer_neg)).flatten())
}

/// Resolves an opaque high byte/slice `[s..w)` (`1 <= w - s <= 8`) of an `Add`/`Sub` node whose
/// low bits `[0..s)` are already non-opaque, when the high slice is a mod-`2^(w-s)` linear
/// combination of a `p`-bit modular-add lane `u_p = ((y_p + c) mod 2^p)` and `y_p` with
/// `2^(w - s - p) | coeff(y_p)` (so `k * y_p == k * u_p - k * c (mod 2^(w - s))`).
fn lane_high_slice_mul_chain(
    cx: &Context,
    id: u32,
    w: u16,
    direct: &LaneSig,
    memo: &crate::hash::IdMap<u32, LaneSig>,
) -> Option<LaneSig> {
    let wu = usize::from(w);
    let s = (0..wu).find(|&i| direct.bits[i] == BitLane::Opaque)?;
    let m = wu - s;
    if s == 0 || !(2..=8).contains(&m) {
        return None;
    }
    let mmask = (1u64 << m) - 1;
    let low_zero = |nid: u32| -> bool {
        if let Some(v) = cx.const_val(nid).and_then(|c| c.to_u64()) {
            return (v & ((1u64 << s) - 1)) == 0;
        }
        memo.get(&nid)
            .is_some_and(|sig| (0..s).all(|i| sig.bits[i] == BitLane::Const(false)))
    };
    let hi_zero = |nid: u32| -> bool {
        if let Some(v) = cx.const_val(nid).and_then(|c| c.to_u64()) {
            return ((v >> s) & mmask) == 0;
        }
        memo.get(&nid)
            .is_some_and(|sig| (s..wu).all(|i| sig.bits[i] == BitLane::Const(false)))
    };

    struct HiCollect<'a> {
        leaves: Vec<(&'a LaneSig, u64)>,
        konst: u64,
    }
    #[allow(clippy::too_many_arguments)]
    fn collect<'a>(
        cx: &Context,
        cur: u32,
        s: usize,
        wu: usize,
        mmask: u64,
        scale: u64,
        depth: u8,
        memo: &'a crate::hash::IdMap<u32, LaneSig>,
        low_zero: &impl Fn(u32) -> bool,
        hi_zero: &impl Fn(u32) -> bool,
        out: &mut HiCollect<'a>,
    ) -> Option<()> {
        if scale == 0 {
            return Some(());
        }
        if depth == 0 {
            return None;
        }
        if let Some(v) = cx.const_val(cur).and_then(|c| c.to_u64()) {
            out.konst = out.konst.wrapping_add(scale.wrapping_mul((v >> s) & mmask)) & mmask;
            return Some(());
        }
        if let Some(sig) = memo.get(&cur)
            && (s..wu).all(|i| matches!(sig.bits[i], BitLane::Const(_)))
        {
            let mut v = 0u64;
            for (i, &bi) in sig.bits.iter().enumerate().take(wu).skip(s) {
                if bi == BitLane::Const(true) {
                    v |= 1u64 << (i - s);
                }
            }
            out.konst = out.konst.wrapping_add(scale.wrapping_mul(v)) & mmask;
            return Some(());
        }
        let n = cx.node(cur);
        match n.op {
            OpCode::Add if low_zero(n.a) || low_zero(n.b) => {
                collect(
                    cx,
                    n.a,
                    s,
                    wu,
                    mmask,
                    scale,
                    depth - 1,
                    memo,
                    low_zero,
                    hi_zero,
                    out,
                )?;
                collect(
                    cx,
                    n.b,
                    s,
                    wu,
                    mmask,
                    scale,
                    depth - 1,
                    memo,
                    low_zero,
                    hi_zero,
                    out,
                )
            }
            OpCode::Sub if low_zero(n.b) => {
                collect(
                    cx,
                    n.a,
                    s,
                    wu,
                    mmask,
                    scale,
                    depth - 1,
                    memo,
                    low_zero,
                    hi_zero,
                    out,
                )?;
                collect(
                    cx,
                    n.b,
                    s,
                    wu,
                    mmask,
                    scale.wrapping_neg() & mmask,
                    depth - 1,
                    memo,
                    low_zero,
                    hi_zero,
                    out,
                )
            }
            OpCode::Neg if low_zero(n.a) => collect(
                cx,
                n.a,
                s,
                wu,
                mmask,
                scale.wrapping_neg() & mmask,
                depth - 1,
                memo,
                low_zero,
                hi_zero,
                out,
            ),
            OpCode::Mul => {
                let (inner, k) = match (
                    cx.const_val(n.a).and_then(|v| v.to_u64()),
                    cx.const_val(n.b).and_then(|v| v.to_u64()),
                ) {
                    (None, Some(k)) => (n.a, k),
                    (Some(k), None) => (n.b, k),
                    _ => return None,
                };
                if !low_zero(inner) {
                    return None;
                }
                collect(
                    cx,
                    inner,
                    s,
                    wu,
                    mmask,
                    scale.wrapping_mul(k) & mmask,
                    depth - 1,
                    memo,
                    low_zero,
                    hi_zero,
                    out,
                )
            }
            OpCode::Or | OpCode::Xor => {
                if hi_zero(n.a) {
                    collect(
                        cx,
                        n.b,
                        s,
                        wu,
                        mmask,
                        scale,
                        depth - 1,
                        memo,
                        low_zero,
                        hi_zero,
                        out,
                    )
                } else if hi_zero(n.b) {
                    collect(
                        cx,
                        n.a,
                        s,
                        wu,
                        mmask,
                        scale,
                        depth - 1,
                        memo,
                        low_zero,
                        hi_zero,
                        out,
                    )
                } else {
                    let sig = memo.get(&cur)?;
                    if (s..wu).any(|i| sig.bits[i] == BitLane::Opaque) {
                        return None;
                    }
                    out.leaves.push((sig, scale));
                    Some(())
                }
            }
            _ => {
                let sig = memo.get(&cur)?;
                if (s..wu).any(|i| sig.bits[i] == BitLane::Opaque) {
                    return None;
                }
                out.leaves.push((sig, scale));
                Some(())
            }
        }
    }

    let mut out = HiCollect {
        leaves: Vec::new(),
        konst: 0,
    };
    collect(
        cx, id, s, wu, mmask, 1, 16, memo, &low_zero, &hi_zero, &mut out,
    )?;
    if out.leaves.len() < 2 {
        return None;
    }
    let mut base = direct.base;
    for &(lsig, _) in &out.leaves {
        match (base, lsig.base) {
            (None, b) => base = b,
            (Some(_), None) => {}
            (Some(b1), Some(b2)) if b1 == b2 => {}
            _ => return None,
        }
    }
    let base = base?;
    // Find a `p`-bit modular-add lane `u_p` (with `p < m` and upper bits `s+p..w` zero).
    let (u_sig, p, pre_eff, c_eff) = out.leaves.iter().find_map(|&(lsig, _)| {
        let (p, pre, c, _) = extract_mod_add_lane(&lsig.bits, s, w, m.saturating_sub(1), false)?;
        if p >= m || (s + p..wu).any(|i| lsig.bits[i] != BitLane::Const(false)) {
            return None;
        }
        Some((lsig, p, pre, c))
    })?;
    let pmask = (1u64 << p) - 1;
    let even_mask = (1u64 << (m - p)) - 1;
    let mut k_u = 0u64;
    let mut konst = out.konst;
    for &(lsig, lscale) in &out.leaves {
        if (s..wu).all(|i| lsig.bits[i] == u_sig.bits[i]) {
            k_u = k_u.wrapping_add(lscale) & mmask;
            continue;
        }
        // Check if `lsig` is `y_p` on `s..s+p` with `s+p..w` all zero and `2^(m - p) | lscale`.
        if (lscale & even_mask) != 0 || (s + p..wu).any(|i| lsig.bits[i] != BitLane::Const(false)) {
            return None;
        }
        let mut lpre = 0u64;
        for j in 0..p {
            let BitLane::Pass {
                src_bit,
                flip0,
                flip1,
            } = lsig.bits[s + j]
            else {
                return None;
            };
            if usize::from(src_bit) != s + j || flip0 != flip1 {
                return None;
            }
            if flip0 {
                lpre |= 1u64 << j;
            }
        }
        let diff = (lpre ^ pre_eff) & pmask;
        let c_adj = if diff == 0 {
            c_eff
        } else if diff == (1u64 << (p - 1)) {
            // Flipping bit `p - 1` of `y_p` shifts `y_p` by `2^(p-1) (mod 2^p)`.
            c_eff ^ (1u64 << (p - 1))
        } else {
            return None;
        };
        // `lscale * y_p == lscale * u_p - lscale * c_adj (mod 2^m)`.
        k_u = k_u.wrapping_add(lscale) & mmask;
        konst = konst.wrapping_sub(lscale.wrapping_mul(c_adj)) & mmask;
    }
    let mut res = direct.clone();
    res.base = Some(base);
    if k_u == 0 {
        for (i, slot) in res.bits.iter_mut().enumerate().take(wu).skip(s) {
            *slot = BitLane::Const(((konst >> (i - s)) & 1) != 0);
        }
        return Some(res);
    }
    if k_u == 1 {
        let mut u_hi = LaneSig::const_sig(w, 0);
        u_hi.base = Some(base);
        u_hi.bits[s..wu].copy_from_slice(&u_sig.bits[s..wu]);
        let added = lane_add_const(&u_hi, konst << s);
        if (s..wu).any(|i| added.bits[i] == BitLane::Opaque) {
            return None;
        }
        res.bits[s..wu].copy_from_slice(&added.bits[s..wu]);
        return Some(res);
    }
    if k_u == mmask {
        let mut u_inv = LaneSig::const_sig(w, 0);
        u_inv.base = Some(base);
        for i in s..wu {
            u_inv.bits[i] = u_sig.bits[i].invert();
        }
        let added = lane_add_const(&u_inv, ((konst.wrapping_add(1)) & mmask) << s);
        if (s..wu).any(|i| added.bits[i] == BitLane::Opaque) {
            return None;
        }
        res.bits[s..wu].copy_from_slice(&added.bits[s..wu]);
        return Some(res);
    }
    None
}

/// Computes the exact per-bit canonical lane-add signature of `root` (width `2..=64`) over a
/// single base word (plus optional 1-bit `select` condition), caching intermediate nodes in `memo`.
pub(super) fn lane_sig_of(
    cx: &Context,
    root: u32,
    memo: &mut crate::hash::IdMap<u32, LaneSig>,
    budget: &mut usize,
) -> Option<LaneSig> {
    let rw = cx.wid(root);
    if !(2..=64).contains(&rw) {
        return None;
    }
    if let Some(s) = memo.get(&root) {
        return Some(s.clone());
    }
    let mut stack = vec![(root, false)];
    while let Some((id, ready)) = stack.pop() {
        if memo.contains_key(&id) {
            continue;
        }
        let w = cx.wid(id);
        if w == 0 || w > 64 {
            memo.insert(id, LaneSig::opaque_sig(w.min(64)));
            continue;
        }
        if !ready {
            if *budget == 0 {
                return None;
            }
            *budget -= 1;
            stack.push((id, true));
            let n = cx.node(id);
            match n.op {
                OpCode::Not | OpCode::Neg | OpCode::Zext | OpCode::Extract => {
                    stack.push((n.a, false));
                }
                OpCode::And
                | OpCode::Or
                | OpCode::Xor
                | OpCode::Concat
                | OpCode::Add
                | OpCode::Sub => {
                    stack.push((n.b, false));
                    stack.push((n.a, false));
                }
                OpCode::Shl | OpCode::LShr if cx.is_const(n.b) => {
                    stack.push((n.a, false));
                }
                OpCode::Select if cx.wid(n.a) == 1 => {
                    stack.push((n.c, false));
                    stack.push((n.b, false));
                }
                OpCode::Mul => {
                    if cx.is_const(n.b) {
                        stack.push((n.a, false));
                    } else if cx.is_const(n.a) {
                        stack.push((n.b, false));
                    }
                }
                _ => {}
            }
            continue;
        }
        let n = cx.node(id);
        let sig = if let Some(v) = cx.const_val(id).and_then(|c| c.to_u64()) {
            LaneSig::const_sig(w, v)
        } else {
            match n.op {
                OpCode::Not => {
                    let mut s = memo.get(&n.a)?.clone();
                    for slot in s.bits.iter_mut().take(usize::from(w)) {
                        *slot = slot.invert();
                    }
                    s
                }
                OpCode::Neg => lane_neg(memo.get(&n.a)?),
                OpCode::Zext => {
                    if cx.wid(n.a) > 64 {
                        LaneSig::opaque_sig(w)
                    } else {
                        let src = memo.get(&n.a)?;
                        let mut s = LaneSig::const_sig(w, 0);
                        s.base = src.base;
                        s.cond = src.cond;
                        let sw = usize::from(src.width.min(w));
                        s.bits[..sw].copy_from_slice(&src.bits[..sw]);
                        s
                    }
                }
                OpCode::Extract => {
                    if cx.wid(n.a) > 64 {
                        LaneSig::opaque_sig(w)
                    } else {
                        let src = memo.get(&n.a)?;
                        let lo = n.b as usize;
                        let mut s = LaneSig::opaque_sig(w);
                        s.base = src.base;
                        s.cond = src.cond;
                        for i in 0..usize::from(w) {
                            if lo + i < usize::from(src.width) {
                                s.bits[i] = src.bits[lo + i];
                            }
                        }
                        s
                    }
                }
                OpCode::Concat => {
                    let hi = memo.get(&n.a)?;
                    let lo = memo.get(&n.b)?;
                    let lw = usize::from(lo.width);
                    let hw = usize::from(hi.width);
                    if let Some((base, cond, hi_al)) = align_lane_sigs(cx, lo, hi) {
                        let mut bits = [BitLane::Const(false); 64];
                        bits[..lw].copy_from_slice(&lo.bits[..lw]);
                        bits[lw..lw + hw].copy_from_slice(&hi_al.bits[..hw]);
                        LaneSig {
                            width: w,
                            base,
                            cond,
                            bits,
                        }
                    } else {
                        LaneSig::opaque_sig(w)
                    }
                }
                OpCode::Shl if cx.is_const(n.b) => {
                    let sh = cx.const_val(n.b).and_then(|v| v.to_u64()).unwrap_or(64);
                    let src = memo.get(&n.a)?;
                    let mut s = LaneSig::const_sig(w, 0);
                    if sh < u64::from(w) {
                        s.base = src.base;
                        s.cond = src.cond;
                        let sh = sh as usize;
                        for i in sh..usize::from(w) {
                            s.bits[i] = src.bits[i - sh];
                        }
                    }
                    s
                }
                OpCode::LShr if cx.is_const(n.b) => {
                    let sh = cx.const_val(n.b).and_then(|v| v.to_u64()).unwrap_or(64);
                    let src = memo.get(&n.a)?;
                    let mut s = LaneSig::const_sig(w, 0);
                    if sh < u64::from(w) {
                        s.base = src.base;
                        s.cond = src.cond;
                        let sh = sh as usize;
                        for i in 0..(usize::from(w) - sh) {
                            s.bits[i] = src.bits[i + sh];
                        }
                    }
                    s
                }
                OpCode::Add => {
                    let direct = match (
                        cx.const_val(n.a).and_then(|v| v.to_u64()),
                        cx.const_val(n.b).and_then(|v| v.to_u64()),
                    ) {
                        (None, Some(k)) => lane_add_const(memo.get(&n.a)?, k),
                        (Some(k), None) => lane_add_const(memo.get(&n.b)?, k),
                        _ => {
                            let (sa, sb) = (memo.get(&n.a)?, memo.get(&n.b)?);
                            lane_add_sigs(cx, sa, sb)
                        }
                    };
                    if !direct.has_opaque() {
                        direct
                    } else if let Some(chain) = lane_add_chain(cx, id, w, memo) {
                        chain
                    } else if let Some(hi_fixed) =
                        lane_high_slice_mul_chain(cx, id, w, &direct, memo)
                    {
                        hi_fixed
                    } else {
                        direct
                    }
                }
                OpCode::Sub => {
                    let direct = match (
                        cx.const_val(n.a).and_then(|v| v.to_u64()),
                        cx.const_val(n.b).and_then(|v| v.to_u64()),
                    ) {
                        (None, Some(k)) => lane_add_const(memo.get(&n.a)?, k.wrapping_neg()),
                        (Some(k), None) => lane_sub_from_const(memo.get(&n.b)?, k),
                        _ => {
                            let (sa, sb) = (memo.get(&n.a)?, memo.get(&n.b)?);
                            lane_add_sigs(cx, sa, &lane_neg(sb))
                        }
                    };
                    if !direct.has_opaque() {
                        direct
                    } else if let Some(chain) = lane_add_chain(cx, id, w, memo) {
                        chain
                    } else if let Some(hi_fixed) =
                        lane_high_slice_mul_chain(cx, id, w, &direct, memo)
                    {
                        hi_fixed
                    } else {
                        direct
                    }
                }
                OpCode::Mul => {
                    let inner_k = match (
                        cx.const_val(n.a).and_then(|v| v.to_u64()),
                        cx.const_val(n.b).and_then(|v| v.to_u64()),
                    ) {
                        (None, Some(k)) => Some((n.a, k)),
                        (Some(k), None) => Some((n.b, k)),
                        _ => None,
                    };
                    if let Some((inner, k)) = inner_k
                        && let Some(si) = memo.get(&inner)
                    {
                        let tz_a = (0..usize::from(w))
                            .take_while(|&i| si.bits[i] == BitLane::Const(false))
                            .count();
                        let tz_k = if k == 0 {
                            usize::from(w)
                        } else {
                            (k.trailing_zeros() as usize).min(usize::from(w))
                        };
                        let z = (tz_a + tz_k).min(usize::from(w));
                        if z > 0 {
                            let mut s = LaneSig::opaque_sig(w);
                            s.base = si.base;
                            s.cond = si.cond;
                            for slot in s.bits.iter_mut().take(z) {
                                *slot = BitLane::Const(false);
                            }
                            s
                        } else {
                            LaneSig::base_sig(id, w)
                        }
                    } else {
                        LaneSig::base_sig(id, w)
                    }
                }
                OpCode::Select if cx.wid(n.a) == 1 => {
                    let c_sel = n.a;
                    let st = memo.get(&n.b)?;
                    let sf = memo.get(&n.c)?;
                    let base = match (st.base, sf.base) {
                        (None, b) | (b, None) => b,
                        (Some(b1), Some(b2)) if b1 == b2 => Some(b1),
                        _ => None,
                    };
                    let cond_ok = |s: &LaneSig| match s.cond {
                        None => Some(false),
                        Some(c) if c == c_sel => Some(false),
                        Some(c) if complementary_conds(cx, c, c_sel) => Some(true),
                        _ => None,
                    };
                    if let (Some(swap_t), Some(swap_f)) = (cond_ok(st), cond_ok(sf))
                        && (st.base.is_none() || sf.base.is_none() || st.base == sf.base)
                    {
                        let mut bits = [BitLane::Opaque; 64];
                        for (i, slot) in bits.iter_mut().enumerate().take(usize::from(w)) {
                            let bt = if swap_t {
                                st.bits[i].swap_cond()
                            } else {
                                st.bits[i]
                            };
                            let bf = if swap_f {
                                sf.bits[i].swap_cond()
                            } else {
                                sf.bits[i]
                            };
                            *slot = match (bt, bf) {
                                (BitLane::Const(vt), BitLane::Const(vf)) if vt == vf => {
                                    BitLane::Const(vt)
                                }
                                (
                                    BitLane::Pass {
                                        src_bit: st_b,
                                        flip1: ft,
                                        ..
                                    },
                                    BitLane::Pass {
                                        src_bit: sf_b,
                                        flip0: ff,
                                        ..
                                    },
                                ) if st_b == sf_b => BitLane::Pass {
                                    src_bit: st_b,
                                    flip0: ff,
                                    flip1: ft,
                                },
                                (
                                    BitLane::AddBit {
                                        src_bit: st_b,
                                        lo: lt,
                                        has_top: ht,
                                        pre1_low: p1,
                                        c_low: ct,
                                        flip1: ft,
                                        ..
                                    },
                                    BitLane::AddBit {
                                        src_bit: sf_b,
                                        lo: lf,
                                        has_top: hf,
                                        pre0_low: p0,
                                        c_low: cf,
                                        flip0: ff,
                                        ..
                                    },
                                ) if st_b == sf_b && lt == lf && ht == hf && ct == cf => {
                                    BitLane::make_add(st_b, lt, ht, p0, p1, ct, ff, ft)
                                }
                                _ => BitLane::Opaque,
                            };
                        }
                        LaneSig {
                            width: w,
                            base,
                            cond: Some(c_sel),
                            bits,
                        }
                    } else {
                        LaneSig::base_sig(id, w)
                    }
                }
                OpCode::And => {
                    let sa = memo.get(&n.a)?;
                    let sb = memo.get(&n.b)?;
                    if let Some((base, cond, sb_al)) = align_lane_sigs(cx, sa, sb) {
                        let mut bits = [BitLane::Const(false); 64];
                        for (i, slot) in bits.iter_mut().enumerate().take(usize::from(w)) {
                            *slot = match (sa.bits[i], sb_al.bits[i]) {
                                (BitLane::Const(false), _) | (_, BitLane::Const(false)) => {
                                    BitLane::Const(false)
                                }
                                (BitLane::Const(true), x) | (x, BitLane::Const(true)) => x,
                                (x, y) if x != BitLane::Opaque && x == y => x,
                                (x, y) if x != BitLane::Opaque && x == y.invert() => {
                                    BitLane::Const(false)
                                }
                                _ => BitLane::Opaque,
                            };
                        }
                        LaneSig {
                            width: w,
                            base,
                            cond,
                            bits,
                        }
                    } else {
                        LaneSig::opaque_sig(w)
                    }
                }
                OpCode::Or => {
                    let sa = memo.get(&n.a)?;
                    let sb = memo.get(&n.b)?;
                    if let Some((base, cond, sb_al)) = align_lane_sigs(cx, sa, sb) {
                        let mut bits = [BitLane::Const(false); 64];
                        for (i, slot) in bits.iter_mut().enumerate().take(usize::from(w)) {
                            *slot = match (sa.bits[i], sb_al.bits[i]) {
                                (BitLane::Const(true), _) | (_, BitLane::Const(true)) => {
                                    BitLane::Const(true)
                                }
                                (BitLane::Const(false), x) | (x, BitLane::Const(false)) => x,
                                (x, y) if x != BitLane::Opaque && x == y => x,
                                (x, y) if x != BitLane::Opaque && x == y.invert() => {
                                    BitLane::Const(true)
                                }
                                _ => BitLane::Opaque,
                            };
                        }
                        LaneSig {
                            width: w,
                            base,
                            cond,
                            bits,
                        }
                    } else {
                        LaneSig::opaque_sig(w)
                    }
                }
                OpCode::Xor => {
                    fn const_select_of(
                        cx: &Context,
                        id: u32,
                        depth: u8,
                    ) -> Option<(u32, u64, u64)> {
                        if depth == 0 || cx.wid(id) > 64 {
                            return None;
                        }
                        let w = cx.wid(id);
                        let wmask = u64::MAX >> (64 - w);
                        let nd = cx.node(id);
                        match nd.op {
                            OpCode::Select if cx.wid(nd.a) == 1 => Some((
                                nd.a,
                                cx.const_val(nd.b)?.to_u64()? & wmask,
                                cx.const_val(nd.c)?.to_u64()? & wmask,
                            )),
                            OpCode::Zext if cx.wid(nd.a) <= 64 => {
                                const_select_of(cx, nd.a, depth - 1)
                            }
                            OpCode::Not => {
                                let (c, k1, k2) = const_select_of(cx, nd.a, depth - 1)?;
                                Some((c, (!k1) & wmask, (!k2) & wmask))
                            }
                            OpCode::And | OpCode::Or | OpCode::Xor => {
                                let (inner, km) = match (
                                    cx.const_val(nd.a).and_then(|v| v.to_u64()),
                                    cx.const_val(nd.b).and_then(|v| v.to_u64()),
                                ) {
                                    (None, Some(k)) => (nd.a, k & wmask),
                                    (Some(k), None) => (nd.b, k & wmask),
                                    _ => return None,
                                };
                                let (c, k1, k2) = const_select_of(cx, inner, depth - 1)?;
                                let apply = |x: u64| match nd.op {
                                    OpCode::And => x & km,
                                    OpCode::Or => (x | km) & wmask,
                                    OpCode::Xor => (x ^ km) & wmask,
                                    _ => unreachable!(),
                                };
                                Some((c, apply(k1), apply(k2)))
                            }
                            _ => None,
                        }
                    }
                    let sel_side = [(n.a, n.b), (n.b, n.a)].into_iter().find_map(|(s, other)| {
                        const_select_of(cx, s, 4).map(|(c, k1, k2)| (other, c, k1, k2))
                    });
                    if let Some((other, c_sel, k1, k2)) = sel_side {
                        let mut so = memo.get(&other)?.clone();
                        let ok = match so.cond {
                            None => {
                                so.cond = Some(c_sel);
                                true
                            }
                            Some(prev) if prev == c_sel => true,
                            Some(prev) if complementary_conds(cx, prev, c_sel) => {
                                so.swap_cond(c_sel);
                                true
                            }
                            _ => false,
                        };
                        if ok {
                            for (i, slot) in so.bits.iter_mut().enumerate().take(usize::from(w)) {
                                let f1 = ((k1 >> i) & 1) != 0;
                                let f0 = ((k2 >> i) & 1) != 0;
                                *slot = slot.flip_cond(f0, f1);
                            }
                            so
                        } else {
                            LaneSig::opaque_sig(w)
                        }
                    } else {
                        let sa = memo.get(&n.a)?;
                        let sb = memo.get(&n.b)?;
                        if let Some((base, cond, sb_al)) = align_lane_sigs(cx, sa, sb) {
                            let mut bits = [BitLane::Const(false); 64];
                            for (i, slot) in bits.iter_mut().enumerate().take(usize::from(w)) {
                                *slot = match (sa.bits[i], sb_al.bits[i]) {
                                    (BitLane::Const(false), x) | (x, BitLane::Const(false)) => x,
                                    (BitLane::Const(true), x) | (x, BitLane::Const(true)) => {
                                        x.invert()
                                    }
                                    (x, y) if x != BitLane::Opaque && x == y => {
                                        BitLane::Const(false)
                                    }
                                    (x, y) if x != BitLane::Opaque && x == y.invert() => {
                                        BitLane::Const(true)
                                    }
                                    // SWAR MSB completion: `(carry_out) ^ (base[src_bit] ^ g)`
                                    (
                                        BitLane::AddBit {
                                            src_bit,
                                            lo,
                                            has_top: false,
                                            pre0_low,
                                            pre1_low,
                                            c_low,
                                            flip0,
                                            flip1,
                                        },
                                        BitLane::Pass {
                                            src_bit: p_bit,
                                            flip0: g0,
                                            flip1: g1,
                                        },
                                    )
                                    | (
                                        BitLane::Pass {
                                            src_bit: p_bit,
                                            flip0: g0,
                                            flip1: g1,
                                        },
                                        BitLane::AddBit {
                                            src_bit,
                                            lo,
                                            has_top: false,
                                            pre0_low,
                                            pre1_low,
                                            c_low,
                                            flip0,
                                            flip1,
                                        },
                                    ) if src_bit == p_bit => BitLane::AddBit {
                                        src_bit,
                                        lo,
                                        has_top: true,
                                        pre0_low,
                                        pre1_low,
                                        c_low,
                                        flip0: flip0 ^ g0,
                                        flip1: flip1 ^ g1,
                                    },
                                    _ => BitLane::Opaque,
                                };
                            }
                            LaneSig {
                                width: w,
                                base,
                                cond,
                                bits,
                            }
                        } else {
                            LaneSig::opaque_sig(w)
                        }
                    }
                }
                _ => LaneSig::base_sig(id, w),
            }
        };
        memo.insert(id, sig);
    }
    memo.get(&root).cloned()
}

/// Synthesizes one canonical width-`w` (`<= 64`) SWAR adder `((u & L) + K) ^ (u & H)` matching
/// every `Some(bit)` in `anchor[0..w]` up to a returned constant XOR mask `flip_out` (so
/// `bit_i(emitted) ^ flip_out[i] == anchor[i]` for every `Some` bit `i`). When `existing`
/// contains a pure-passthrough pre-XORed base `u` (e.g. a live `select(cond, k1, k0) ^ base`)
/// compatible with every lane up to per-lane polarity reversal `(pre ^ span, -c)` and free
/// carry-less low/MSB flips, reuses `u` directly and returns `Some(u)` as the third tuple item.
pub(super) fn emit_swar_from_anchor(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    w: u16,
    base: u32,
    cond: Option<u32>,
    anchor: &[Option<BitLane>; 64],
    existing: Option<&crate::hash::IdMap<u32, LaneSig>>,
) -> Result<Option<(u32, u64, Option<u32>)>, Stop> {
    if !(2..=64).contains(&w) || cx.wid(base) < w {
        return Ok(None);
    }
    struct LaneBuild {
        lo: u8,
        orig_lo: u8,
        hi: u8,
        pre0: u64,
        pre1: u64,
        c: u64,
    }
    let mut lanes: Vec<LaneBuild> = Vec::new();
    let mut pass_mask = 0u64;
    let mut pass_f0 = 0u64;
    let mut pass_f1 = 0u64;
    for (i, slot) in anchor.iter().enumerate().take(usize::from(w)) {
        let Some(b) = *slot else { continue };
        match b {
            BitLane::Pass {
                src_bit,
                flip0,
                flip1,
            } => {
                if usize::from(src_bit) != i {
                    return Ok(None);
                }
                let bit = 1u64 << i;
                pass_mask |= bit;
                if flip0 {
                    pass_f0 |= bit;
                }
                if flip1 {
                    pass_f1 |= bit;
                }
            }
            BitLane::AddBit {
                src_bit,
                lo,
                has_top: true,
                pre0_low,
                pre1_low,
                c_low,
                ..
            } => {
                if usize::from(src_bit) != i || lo >= src_bit {
                    return Ok(None);
                }
                if let Some(existing) = lanes.iter_mut().find(|l| l.lo == lo) {
                    let prev_hi = existing.hi;
                    let overlap_hi = (prev_hi - 1).min(src_bit);
                    let ov = ((1u128 << overlap_hi) - (1u128 << lo)) as u64;
                    if (existing.pre0 & ov) != (pre0_low & ov)
                        || (existing.pre1 & ov) != (pre1_low & ov)
                        || (existing.c & ov) != (c_low & ov)
                    {
                        return Ok(None);
                    }
                    if src_bit + 1 > existing.hi {
                        existing.hi = src_bit + 1;
                        existing.pre0 = pre0_low;
                        existing.pre1 = pre1_low;
                        existing.c = c_low;
                    }
                } else {
                    lanes.push(LaneBuild {
                        lo,
                        orig_lo: lo,
                        hi: src_bit + 1,
                        pre0: pre0_low,
                        pre1: pre1_low,
                        c: c_low,
                    });
                }
            }
            _ => return Ok(None),
        }
    }
    if lanes.is_empty() {
        return Ok(None);
    }
    lanes.sort_by_key(|l| l.lo);
    for pair in lanes.windows(2) {
        if pair[0].hi > pair[1].lo {
            return Ok(None);
        }
    }
    // Expand lanes downward into carry-free low passthrough bits to byte/nibble boundaries.
    let mut mask_l = 0u64;
    let mut mask_h = 0u64;
    let mut konst_l = 0u64;
    let mut pre0_all = 0u64;
    let mut pre1_all = 0u64;
    let mut flip_out = 0u64;
    let mut claimed = 0u64;
    let prev_his: Vec<u8> = lanes.iter().map(|l| l.hi).collect();
    for (idx, lane) in lanes.iter_mut().enumerate() {
        let align = if lane.hi.is_multiple_of(8) {
            8u8
        } else if lane.hi.is_multiple_of(4) {
            4u8
        } else {
            0u8
        };
        if align != 0 {
            let target_lo = lane.lo & !(align - 1);
            let min_lo = if idx > 0 { prev_his[idx - 1] } else { 0 };
            if target_lo < lane.lo && target_lo >= min_lo {
                let span = ((1u128 << lane.lo) - (1u128 << target_lo)) as u64;
                if (pass_mask & span) == span {
                    pass_mask &= !span;
                    lane.lo = target_lo;
                    // Canonicalize carry-free expanded low bits to `pre0 = 0`, absorbing
                    // only the `cond`-delta into `pre1` and false-branch polarity into `flip_out`.
                    lane.pre0 &= !span;
                    lane.pre1 = (lane.pre1 & !span) | ((pass_f0 ^ pass_f1) & span);
                }
            }
        }
        let full_m = ((1u128 << lane.hi) - (1u128 << lane.lo)) as u64;
        let msb = 1u64 << (lane.hi - 1);
        let lo_m = full_m ^ msb;
        claimed |= full_m;
        mask_l |= lo_m;
        mask_h |= msb;
        konst_l |= lane.c & lo_m;
        pre0_all |= lane.pre0 & lo_m;
        pre1_all |= lane.pre1 & lo_m;
        // MSB `hi - 1` sits in `mask_h`; absorb its `cond`-diff into `pre1_all` (with `pre0=0`),
        // and put its false-branch parity into `flip_out`.
        if let Some(BitLane::AddBit { flip0, flip1, .. }) = anchor[usize::from(lane.hi - 1)] {
            if flip0 != flip1 {
                pre1_all |= msb;
            }
            if flip0 {
                flip_out |= msb;
            }
        }
        // Check interior bits `[lo .. hi - 1)` for `flip_out` and `cond`-compatibility.
        for bit_i in lane.lo..(lane.hi - 1) {
            let bit = 1u64 << bit_i;
            match anchor[usize::from(bit_i)] {
                Some(BitLane::AddBit { flip0, flip1, .. })
                | Some(BitLane::Pass { flip0, flip1, .. }) => {
                    let emit0 = (((lane.pre0 ^ lane.c) >> bit_i) & 1) != 0;
                    let emit1 = (((lane.pre1 ^ lane.c) >> bit_i) & 1) != 0;
                    if (flip0 ^ emit0) != (flip1 ^ emit1) {
                        return Ok(None);
                    }
                    if flip0 ^ emit0 {
                        flip_out |= bit;
                    }
                }
                None => {}
                _ => return Ok(None),
            }
        }
    }
    let rem_pass = pass_mask & !claimed;
    mask_h |= rem_pass;
    pre1_all |= (pass_f0 ^ pass_f1) & rem_pass;
    flip_out |= pass_f0 & rem_pass;

    // Check if an existing pure-passthrough node `u` in `existing` (e.g. a live
    // `select(cond, k1, k0) ^ base` or `base ^ k`) matches every lane up to per-lane
    // polarity inversion `(u ^ act) + (-c) == ~(u + c)` and carry-free low/MSB flips.
    let mut reused_u: Option<(u32, u64, u64)> = None;
    if let Some(memo) = existing {
        let mut best_key: Option<(u32, u32)> = None;
        for (&cand_id, cand_sig) in memo {
            if cx.wid(cand_id) != w || cand_sig.base != Some(base) {
                continue;
            }
            let swap = match (cond, cand_sig.cond) {
                (None, None) | (Some(_), None) => false,
                (Some(c1), Some(c2)) if c1 == c2 => false,
                (Some(c1), Some(c2)) if complementary_conds(cx, c1, c2) => true,
                _ => continue,
            };
            let mut u_pre0 = 0u64;
            let mut u_pre1 = 0u64;
            let mut all_pass = true;
            for (i, &bi) in cand_sig.bits.iter().enumerate().take(usize::from(w)) {
                let b_use = if swap { bi.swap_cond() } else { bi };
                match b_use {
                    BitLane::Pass {
                        src_bit,
                        flip0,
                        flip1,
                    } if usize::from(src_bit) == i => {
                        if flip0 {
                            u_pre0 |= 1u64 << i;
                        }
                        if flip1 {
                            u_pre1 |= 1u64 << i;
                        }
                    }
                    _ => {
                        all_pass = false;
                        break;
                    }
                }
            }
            if !all_pass {
                continue;
            }
            if ((u_pre0 ^ u_pre1) & rem_pass) != ((pass_f0 ^ pass_f1) & rem_pass) {
                continue;
            }
            let mut cand_konst = 0u64;
            let mut cand_flip = flip_out ^ (u_pre0 & rem_pass);
            let mut ok = true;
            for lane in &lanes {
                let act = ((1u128 << (lane.hi - 1)) - (1u128 << lane.orig_lo)) as u64;
                let pol0 =
                    (u_pre0 & act) == (lane.pre0 & act) && (u_pre1 & act) == (lane.pre1 & act);
                let pol1 = (u_pre0 & act) == ((lane.pre0 ^ act) & act)
                    && (u_pre1 & act) == ((lane.pre1 ^ act) & act);
                if !pol0 && !pol1 {
                    ok = false;
                    break;
                }
                let exp_span = ((1u128 << lane.orig_lo) - (1u128 << lane.lo)) as u64;
                if ((u_pre0 ^ u_pre1) & exp_span) != ((pass_f0 ^ pass_f1) & exp_span) {
                    ok = false;
                    break;
                }
                let msb = 1u64 << (lane.hi - 1);
                let msb_diff = match anchor[usize::from(lane.hi - 1)] {
                    Some(BitLane::AddBit { flip0, flip1, .. }) => flip0 ^ flip1,
                    _ => false,
                };
                if ((((u_pre0 ^ u_pre1) >> (lane.hi - 1)) & 1) != 0) != msb_diff {
                    ok = false;
                    break;
                }
                if pol0 {
                    cand_konst |= lane.c & act;
                } else {
                    cand_konst |= lane.c.wrapping_neg() & act;
                    let lane_act_full = ((1u128 << lane.hi) - (1u128 << lane.orig_lo)) as u64;
                    cand_flip ^= lane_act_full;
                }
                cand_flip ^= u_pre0 & exp_span;
                cand_flip ^= u_pre0 & msb;
            }
            if !ok {
                continue;
            }
            let key = (cx.meta[cand_id as usize].tree, cand_id);
            if best_key.is_none_or(|bk| key < bk) {
                best_key = Some(key);
                reused_u = Some((cand_id, cand_konst, cand_flip));
            }
        }
    }

    let (emit_konst, emit_flip, reused_id) = match reused_u {
        Some((uid, ck, cf)) => (ck, cf, Some(uid)),
        None => (konst_l, flip_out, None),
    };

    let before = cx.len() as u32;
    let swar = r.build(cx, |cx| {
        let (u, uh_src) = if let Some(uid) = reused_id {
            (uid, uid)
        } else {
            let base_w = if cx.wid(base) > w {
                cx.c_extract(base, 0, w)?
            } else {
                base
            };
            let u = match cond {
                Some(c) if pre0_all != pre1_all => {
                    let k1 = cx.mk_const_u64(w, pre1_all)?;
                    let k0 = cx.mk_const_u64(w, pre0_all)?;
                    let s = cx.c_select(c, k1, k0)?;
                    cx.c_bin(BinOp::Xor, base_w, s)?
                }
                _ if pre0_all != 0 => {
                    let k0 = cx.mk_const_u64(w, pre0_all)?;
                    cx.c_bin(BinOp::Xor, base_w, k0)?
                }
                _ => base_w,
            };
            let uh_src = if (pre0_all & mask_h) == 0 && (cond.is_none() || (pre1_all & mask_h) == 0)
            {
                base_w
            } else {
                u
            };
            (u, uh_src)
        };
        let kl = cx.mk_const_u64(w, emit_konst)?;
        // A single lane spanning the whole word needs no carry barrier.
        // Restoring its high bit by XOR is addition modulo 2^w.
        if u == uh_src && mask_h == 1u64 << (w - 1) && mask_l == mask_h - 1 {
            return cx.c_bin(BinOp::Add, u, kl);
        }
        let ml = cx.mk_const_u64(w, mask_l)?;
        let mh = cx.mk_const_u64(w, mask_h)?;
        let ul = cx.c_bin(BinOp::And, u, ml)?;
        let sum_l = cx.c_bin(BinOp::Add, ul, kl)?;
        let uh = cx.c_bin(BinOp::And, uh_src, mh)?;
        cx.c_bin(BinOp::Xor, sum_l, uh)
    })?;
    // Verify emitted SWAR matches every `Some` bit of `anchor` via `lane_sig_of`.
    let mut check_memo = crate::hash::IdMap::default();
    let mut check_budget = 64usize;
    let Some(mut emitted_sig) = lane_sig_of(cx, swar, &mut check_memo, &mut check_budget) else {
        super::discard(r, cx, before);
        return Ok(None);
    };
    if let (Some(c_want), Some(c_got)) = (cond, emitted_sig.cond)
        && c_want != c_got
    {
        if complementary_conds(cx, c_want, c_got) {
            emitted_sig.swap_cond(c_want);
        } else {
            super::discard(r, cx, before);
            return Ok(None);
        }
    }
    for (i, slot) in anchor.iter().enumerate().take(usize::from(w)) {
        let Some(want) = *slot else { continue };
        let got = if ((emit_flip >> i) & 1) != 0 {
            emitted_sig.bits[i].invert()
        } else {
            emitted_sig.bits[i]
        };
        if got != want {
            super::discard(r, cx, before);
            return Ok(None);
        }
    }
    Ok(Some((swar, emit_flip, reused_id)))
}

/// Bit-level fallback for [`packed_lane_add`]: analyzes `n` (`w <= 64`) via [`lane_sig_of`]
/// and, when every bit is a constant or aligned passthrough/modular-lane addition over a single
/// `(base, cond)`, synthesizes one canonical SWAR adder via [`emit_swar_from_anchor`].
pub(super) fn pack_via_lane_sig(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
) -> Result<Option<Step>, Stop> {
    use crate::engine::dispatch::bit;
    let w = cx.wid(n);
    if !(8..=64).contains(&w) {
        return Ok(None);
    }
    let ops = cx.meta[n as usize].ops;
    if ops & (bit(OpCode::Add) | bit(OpCode::Sub)) == 0 {
        return Ok(None);
    }
    if cx.meta[n as usize].tree <= 12 {
        return Ok(None);
    }
    let mut memo = crate::hash::IdMap::default();
    let mut budget = 128usize;
    let Some(sig) = lane_sig_of(cx, n, &mut memo, &mut budget) else {
        return Ok(None);
    };
    r.meter
        .charge(Counter::PassWork, (128 - budget) as u64 + 1)?;
    if sig.has_opaque() || !sig.has_add() {
        return Ok(None);
    }
    let Some(base) = sig.base else {
        return Ok(None);
    };
    let wmask = u64::MAX >> (64 - w);
    let mut anchor: [Option<BitLane>; 64] = [None; 64];
    let mut live_mask = 0u64;
    let mut const_ones = 0u64;
    for i in 0..usize::from(w) {
        match sig.bits[i] {
            BitLane::Const(false) => {}
            BitLane::Const(true) => const_ones |= 1u64 << i,
            b @ (BitLane::Pass { .. } | BitLane::AddBit { has_top: true, .. }) => {
                anchor[i] = Some(b);
                live_mask |= 1u64 << i;
            }
            _ => return Ok(None),
        }
    }
    if live_mask == 0 {
        return Ok(None);
    }
    let before = cx.len() as u32;
    let Some((swar_id, flip_out, reused_u)) =
        emit_swar_from_anchor(r, cx, w, base, sig.cond, &anchor, Some(&memo))?
    else {
        super::discard(r, cx, before);
        return Ok(None);
    };
    let flip = flip_out & live_mask;
    let e = r.build(cx, |cx| {
        let mut cur = if live_mask == wmask {
            swar_id
        } else {
            let mk = cx.mk_const_u64(w, live_mask)?;
            cx.c_bin(BinOp::And, swar_id, mk)?
        };
        if flip == wmask && live_mask == wmask {
            cur = cx.c_un(UnOp::Not, cur)?;
        } else if flip != 0 {
            let fk = cx.mk_const_u64(w, flip)?;
            cur = cx.c_bin(BinOp::Xor, cur, fk)?;
        }
        if const_ones != 0 {
            let ck = cx.mk_const_u64(w, const_ones)?;
            cur = cx.c_bin(BinOp::Or, cur, ck)?;
        }
        Ok(cur)
    })?;
    let stops = collect_swar_stops(cx, before, base, sig.cond, reused_u);
    finish(r, cx, PassKind::Bitwise, n, e, before, &stops, Fin::FINAL).map(Some)
}

/// Returns `true` when `n` is a bare canonical SWAR carry-barrier adder
/// `((u & L) + K) ^ (u & H)` (optionally wrapped in constant `Xor` and/or constant `Add`/`Sub`)
/// with `L & H == 0`, `K & !L == 0`, and `u` a base/select-XOR expression.
/// Such expressions are irreducible lane-wise modular byte/word adds, not linear/poly MBAs.
#[cfg(feature = "mba")]
pub(super) fn is_bare_swar_add(cx: &Context, n: u32) -> bool {
    let w = cx.wid(n);
    if !(16..=64).contains(&w) {
        return false;
    }
    let simple_base = |id: u32| -> Option<u32> {
        let un = cx.node(id);
        let is_const_sel = |sid: u32| -> bool {
            let sn = cx.node(sid);
            sn.op == OpCode::Select && cx.is_const(sn.b) && cx.is_const(sn.c)
        };
        match un.op {
            OpCode::Sym => Some(id),
            OpCode::Xor => {
                if cx.node(un.a).op == OpCode::Sym && (cx.is_const(un.b) || is_const_sel(un.b)) {
                    Some(un.a)
                } else if cx.node(un.b).op == OpCode::Sym
                    && (cx.is_const(un.a) || is_const_sel(un.a))
                {
                    Some(un.b)
                } else {
                    None
                }
            }
            _ => None,
        }
    };
    let is_multi_lane_mask = |m: u64| -> bool {
        if m == 0 {
            return false;
        }
        let shifted = m >> m.trailing_zeros();
        // Multi-lane carry-barrier mask: not a single contiguous bitfield `(1 << k) - 1`.
        shifted != u64::MAX && !shifted.wrapping_add(1).is_power_of_two()
    };
    // Inner half of a bare multi-lane SWAR adder: `(u & L) + K` where `L` has internal
    // carry-barrier 0-bits, `K & !L == 0`, `K & L != 0`, and `u` is a simple base/select-XOR.
    {
        let nn = cx.node(n);
        if nn.op == OpCode::Add
            && let Some((lo_and, k)) = match (
                cx.const_val(nn.a).and_then(|v| v.to_u64()),
                cx.const_val(nn.b).and_then(|v| v.to_u64()),
            ) {
                (None, Some(k)) => Some((nn.a, k)),
                (Some(k), None) => Some((nn.b, k)),
                _ => None,
            }
        {
            let ln = cx.node(lo_and);
            if ln.op == OpCode::And
                && let Some((u_lo, ml)) = match (
                    cx.const_val(ln.a).and_then(|v| v.to_u64()),
                    cx.const_val(ln.b).and_then(|v| v.to_u64()),
                ) {
                    (None, Some(m)) => Some((ln.a, m)),
                    (Some(m), None) => Some((ln.b, m)),
                    _ => None,
                }
                && is_multi_lane_mask(ml)
                && (k & !ml) == 0
                && (k & ml) != 0
                && simple_base(u_lo).is_some()
            {
                return true;
            }
        }
    }
    let mut cur = n;
    for _ in 0..4 {
        let nd = cx.node(cur);
        match nd.op {
            OpCode::Add | OpCode::Sub | OpCode::Xor | OpCode::And | OpCode::Or => {
                match (cx.is_const(nd.a), cx.is_const(nd.b)) {
                    (false, true) => cur = nd.a,
                    (true, false) => cur = nd.b,
                    _ => break,
                }
            }
            OpCode::Not | OpCode::Neg => cur = nd.a,
            _ => break,
        }
    }
    let cn = cx.node(cur);
    if cn.op != OpCode::Xor {
        return false;
    }
    let check_pair = |add_side: u32, hi_side: u32| -> bool {
        let an = cx.node(add_side);
        if an.op != OpCode::Add {
            return false;
        }
        let Some((lo_and, k)) = (match (
            cx.const_val(an.a).and_then(|v| v.to_u64()),
            cx.const_val(an.b).and_then(|v| v.to_u64()),
        ) {
            (None, Some(k)) => Some((an.a, k)),
            (Some(k), None) => Some((an.b, k)),
            _ => None,
        }) else {
            return false;
        };
        let ln = cx.node(lo_and);
        let hn = cx.node(hi_side);
        if ln.op != OpCode::And || hn.op != OpCode::And {
            return false;
        }
        let Some((u_lo, ml)) = (match (
            cx.const_val(ln.a).and_then(|v| v.to_u64()),
            cx.const_val(ln.b).and_then(|v| v.to_u64()),
        ) {
            (None, Some(m)) => Some((ln.a, m)),
            (Some(m), None) => Some((ln.b, m)),
            _ => None,
        }) else {
            return false;
        };
        let Some((u_hi, mh)) = (match (
            cx.const_val(hn.a).and_then(|v| v.to_u64()),
            cx.const_val(hn.b).and_then(|v| v.to_u64()),
        ) {
            (None, Some(m)) => Some((hn.a, m)),
            (Some(m), None) => Some((hn.b, m)),
            _ => None,
        }) else {
            return false;
        };
        if ml == 0 || mh == 0 || (ml & mh) != 0 || (k & !ml) != 0 {
            return false;
        }
        simple_base(u_lo).is_some() && simple_base(u_lo) == simple_base(u_hi)
    };
    check_pair(cn.a, cn.b) || check_pair(cn.b, cn.a)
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
    /// Words already read for byte lanes in this root (see `pass::lanes`).
    pub(crate) lanes_tried: crate::hash::IdMap<u32, ()>,
    /// The fewest nodes below a lane adder the prover left undecided in this root.
    pub(crate) lanes_floor: Option<usize>,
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

    #[test]
    fn canonical_swar_byte_add_has_no_equal_size_churn() {
        use crate::engine::{Engine, Sharing, Strategy};
        use crate::{Bounded, Context, Expr, ParseOptions, Width};

        let size_of = |cx: &mut Context, e: Expr| match cx.dag_size(&[e], 1024).unwrap() {
            Bounded::Exact(n) | Bounded::AtLeast(n) => n,
        };

        for sharing in [Sharing::Roots, Sharing::Ignored] {
            let engine = Engine::builder()
                .builtin()
                .strategy(Strategy::deobfuscate().with_sharing(sharing))
                .build()
                .unwrap();

            // Canonical bare SWAR adders (both K1 & mask_h == 0 and K1 & mask_h != 0) must be
            // fixed points with zero equal-size churn.
            for src in [
                "(((v36:64 ^ 0x732c2c3a1024205c) & 0x7f7f7f7f7f7f7f7f) + 0x31271a0f7837164a ^ v36 & 0x8080808080808080 ^ 0x4b7dfd75acad938d) + 12",
                "extract<58, 1>((((v405:64 ^ 0x73c1d33a14258123) & 0x7f7f7f7f7f7f7f) + 0x4b660f5a37160e ^ v405 & 0xff80808080808080 ^ 0x7380808000000000) + 0x44e45c61c6a9083)",
            ] {
                let mut cx = Context::new();
                let e = cx.parse(src, &ParseOptions::width(Width::W64)).unwrap();
                let out = engine.simplify(&mut cx, e).unwrap();
                assert_eq!(
                    out.expr,
                    e,
                    "equal-size SWAR churn under {sharing:?}: {}",
                    cx.display(out.expr)
                );
            }

            // Non-canonical SWAR where the outer XOR matches `K1 & mask_h` still shrinks by
            // eliminating the outer XOR.
            let mut cx = Context::new();
            let shrink_src = "((v:64 ^ 0x8182838485868788) & 0x7f7f7f7f7f7f7f7f) + 0x1112131415161718 ^ v & 0x8080808080808080 ^ 0x8080808080808080";
            let e = cx
                .parse(shrink_src, &ParseOptions::width(Width::W64))
                .unwrap();
            let before_nodes = size_of(&mut cx, e);
            let out = engine.simplify(&mut cx, e).unwrap();
            assert!(
                size_of(&mut cx, out.expr) < before_nodes,
                "expected shrink under {sharing:?}, got {}",
                cx.display(out.expr)
            );

            // Multi-lane split byte-add still collapses cleanly into a single SWAR adder.
            let mut cx = Context::new();
            let split_src = "concat(extract<24, 8>(x:32) + 0x11, concat(extract<16, 8>(x) + 0x22, concat(extract<8, 8>(x) + 0x33, trunc<8>(x) + 0x44)))";
            let e = cx
                .parse(split_src, &ParseOptions::width(Width::W32))
                .unwrap();
            let before_nodes = size_of(&mut cx, e);
            let out = engine.simplify(&mut cx, e).unwrap();
            assert!(
                size_of(&mut cx, out.expr) < before_nodes,
                "expected SWAR collapse under {sharing:?}, got {}",
                cx.display(out.expr)
            );
            // Second pass must be idempotent.
            let out2 = engine.simplify(&mut cx, out.expr).unwrap();
            assert_eq!(out2.expr, out.expr);
        }
    }

    #[test]
    fn nested_select_or_and_reassociates_without_churn() {
        use crate::engine::{Engine, Strategy};
        use crate::{Context, ParseOptions, Width};

        let engine = Engine::builder()
            .builtin()
            .strategy(Strategy::deobfuscate())
            .build()
            .unwrap();
        let opt = ParseOptions::width(Width::W64);

        for (src, expected) in [
            (
                "select(a:1 | b:1, select(b, x, y), z)",
                "select(b, x, select(a, y, z))",
            ),
            (
                "select(a:1 | b:1, select(a, x, y), z)",
                "select(a, x, select(b, y, z))",
            ),
            (
                "select(a:1 & b:1, x, select(b, y, z))",
                "select(b, select(a, x, y), z)",
            ),
            (
                "select(a:1 & b:1, x, select(a, y, z))",
                "select(a, select(b, x, y), z)",
            ),
            (
                "select(a:1 & (1 <=s v), x, select(v <s 1, y, z))",
                "select(1 <=s v, select(a, x, z), y)",
            ),
            (
                "select(a:1 | b:1, select(~b, x, y), z)",
                "select(b, y, select(a, x, z))",
            ),
        ] {
            let mut cx = Context::new();
            let e = cx.parse(src, &opt).unwrap();
            let out = engine.simplify(&mut cx, e).unwrap();
            let got = cx.display(out.expr).to_string();
            assert_eq!(got, expected, "input: {src}");
            let out2 = engine.simplify(&mut cx, out.expr).unwrap();
            assert_eq!(out2.expr, out.expr, "not idempotent on {src}");
        }
    }
}
