//! Refute comparisons after following mandatory floating-point assignments.
//! A floating-point equality may identify different NaN encodings. Substitute
//! only within operations on values of the matching floating-point sort.
//! Unknown bit-level subterms become independent symbols, so every original
//! model still gives a model of the projected numerical comparisons.

use super::{
    Context, Counter, Deadline, Expr, FpFormat, FpOp, IdMap, IdSet, Key, Meter, OpCode, Trial,
    prove,
};
use crate::BitVec;

mod cast;

#[derive(Default)]
struct Links {
    fixed: IdMap<u32, u32>,
    parent: IdMap<Key, Key>,
    rhs: IdMap<Key, u32>,
}

// Recognize exactly +inf <u (x & signless_mask). The number of
// trailing zeros of +inf determines the significand width minus one.
fn nan(cx: &Context, i: u32) -> Option<Key> {
    let n = cx.node(i);
    if n.op != OpCode::Ult {
        return None;
    }
    magnitude(cx, n.a, n.b)
}

fn magnitude(cx: &Context, inf: u32, mag: u32) -> Option<Key> {
    let c = cx.const_val(inf)?;
    let sb = c.to_u64()?.trailing_zeros() + 1;
    let eb = u32::from(c.width().bits()).checked_sub(sb)?;
    let f = FpFormat::new(eb, sb).ok()?;
    let m = cx.node(mag);
    if !super::small(f) || c != f.inf(false) || m.op != OpCode::And {
        return None;
    }
    let mask = BitVec::smax(f.width());
    [(m.a, m.b), (m.b, m.a)]
        .into_iter()
        .find(|&(a, _)| cx.const_val(a) == Some(mask))
        .map(|(_, x)| (x, f))
}

// Bit equality or two NaNs, with the *same* two arguments and format.
fn equality(cx: &Context, eq: u32, guard: u32) -> Option<(Key, Key)> {
    let (a, b) = (cx.node(eq), cx.node(guard));
    if a.op != OpCode::Eq || b.op != OpCode::And {
        return None;
    }
    let (x, y) = (nan(cx, b.a)?, nan(cx, b.b)?);
    (x.1 == y.1 && ((x.0, y.0) == (a.a, a.b) || (x.0, y.0) == (a.b, a.a))).then_some((x, y))
}

impl Links {
    fn root(&self, mut x: Key) -> Key {
        while let Some(&next) = self.parent.get(&x) {
            x = next;
        }
        x
    }

    fn collect(&mut self, cx: &Context, atoms: &[(u32, bool)]) {
        let mut assignments = Vec::new();
        let mut copies = Vec::new();
        for &(id, pos) in atoms {
            let n = cx.node(id);
            if n.op == if pos { OpCode::Eq } else { OpCode::Ne } {
                for (x, y) in [(n.a, n.b), (n.b, n.a)] {
                    if cx.node(x).op == OpCode::Sym {
                        if cx.is_const(y) {
                            self.fixed.insert(x, y);
                        } else if cx.node(y).op == OpCode::Sym {
                            copies.push((x, y));
                        }
                    }
                }
            } else if pos
                && n.op == OpCode::Or
                && let Some((x, y)) = equality(cx, n.a, n.b).or_else(|| equality(cx, n.b, n.a))
            {
                match (cx.node(x.0).op, cx.node(y.0).op) {
                    (OpCode::Sym, OpCode::Sym) => {
                        let (a, b) = (self.root(x), self.root(y));
                        if a != b {
                            self.parent.insert(a.max(b), a.min(b));
                        }
                    }
                    (OpCode::Sym, _) => assignments.push((x, y.0)),
                    (_, OpCode::Sym) => assignments.push((y, x.0)),
                    _ => {}
                }
            }
        }
        // A short chain of raw word equalities can carry a fixed mode
        // or an asserted flag. No floating-point links enter this map.
        for _ in 0..4 {
            let n = self.fixed.len();
            for &(x, y) in &copies {
                if let Some(&v) = self.fixed.get(&x) {
                    self.fixed.entry(y).or_insert(v);
                }
            }
            if self.fixed.len() == n {
                break;
            }
        }
        for (x, y) in assignments {
            let r = self.root(x);
            self.rhs.insert(r, y);
        }
    }

    fn truth(&self, cx: &Context, id: u32) -> Option<bool> {
        let fixed = |i| cx.const_val(*self.fixed.get(&i).unwrap_or(&i));
        if let Some(v) = fixed(id) {
            return Some(!v.is_zero());
        }
        let n = cx.node(id);
        if !matches!(n.op, OpCode::Eq | OpCode::Ne) {
            return None;
        }
        Some((fixed(n.a)? == fixed(n.b)?) == (n.op == OpCode::Eq))
    }
}

struct Projection<'a, 'b, 'c> {
    cx: &'a Context,
    links: Links,
    out: Context,
    memo: IdMap<Key, Expr>,
    meter: &'b mut Meter<'c>,
}

impl Projection<'_, '_, '_> {
    fn term(&mut self, key: Key, depth: usize) -> Option<Expr> {
        self.meter.charge(Counter::PassWork, 16).ok()?;
        if depth >= 64 || self.memo.len() >= 512 || !super::small(key.1) {
            return None;
        }
        let key = self.links.root(key);
        if let Some(&value) = self.memo.get(&key) {
            return Some(value);
        }
        let (id, f) = key;
        let n = self.cx.node(id);
        let value = if let Some(&rhs) = self.links.rhs.get(&key) {
            self.term((rhs, f), depth + 1)?
        } else if let Some(c) = self.cx.const_val(*self.links.fixed.get(&id).unwrap_or(&id)) {
            self.out.constant(&c).ok()?
        } else if n.op == OpCode::Select
            && let Some(p) = self.links.truth(self.cx, n.a)
        {
            self.term((if p { n.b } else { n.c }, f), depth + 1)?
        } else if let Some(x) = super::opposite(self.cx, id, f) {
            let v = self.term((x, f), depth + 1)?;
            self.out.fp_neg(f, v).ok()?
        } else if let Some(d) = self.cx.fp_desc(id)
            && match d.op {
                FpOp::Convert { to, .. } => to == f,
                FpOp::Add(_) | FpOp::Div(_) | FpOp::Mul(_) | FpOp::Sqrt(_) | FpOp::Fma(_) => {
                    d.format == f
                }
                _ => false,
            }
        {
            let xs: Option<Vec<_>> = n
                .children()
                .map(|k| self.term((k, d.format), depth + 1))
                .collect();
            self.out.fp(d.op, d.format, &xs?).ok()?
        } else {
            // The input is opaque under this exact interpretation.
            // Use a different symbol per (node, format) pair.
            let symbol = (u64::from(id) << 16) | (u64::from(f.eb()) << 9) | u64::from(f.sb());
            self.out.symbol(symbol, f.width()).ok()?
        };
        self.memo.insert(key, value);
        Some(value)
    }

    fn test(&mut self, mut id: u32, mut positive: bool) -> Option<Expr> {
        let mut n = self.cx.node(id);
        if n.op == OpCode::Not {
            positive = !positive;
            id = n.a;
            n = self.cx.node(id);
        }
        let d = self.cx.fp_desc(id)?;
        if !matches!(d.op, FpOp::Eq | FpOp::Lt | FpOp::Le) {
            return None;
        }
        let a = self.term((n.a, d.format), 0)?;
        let b = self.term((n.b, d.format), 0)?;
        let cmp = self.out.fp(d.op, d.format, &[a, b]).ok()?;
        if positive {
            Some(cmp)
        } else {
            self.out.not(cmp).ok()
        }
    }

    fn refutes(&mut self, atoms: &[(u32, bool)]) -> bool {
        let mut roots = Vec::new();
        let mut split = None;
        for &(id, pos) in atoms {
            let n = self.cx.node(id);
            if n.op == if pos { OpCode::Or } else { OpCode::And } && split.is_none() {
                if let (Some(a), Some(b)) = (self.test(n.a, pos), self.test(n.b, pos)) {
                    split = Some([a, b]);
                }
            } else if let Some(t) = self.test(id, pos) {
                roots.push(t);
            }
        }
        let mut check = |xs: &[Expr]| {
            matches!(
                super::check(&self.out, xs, self.meter, None),
                Some(Trial::Conflict)
            )
        };
        if let Some(branches) = split {
            for t in branches {
                roots.push(t);
                if !check(&roots) {
                    return false;
                }
                roots.pop();
            }
            true
        } else {
            check(&roots)
        }
    }
}

// Decode an asserted equality against a choice of two constants. If
// exactly one choice satisfies it, the selector has the indicated sign.
fn selector(cx: &Context, a: u32, b: u32, equal: bool) -> Option<(u32, bool)> {
    let n = cx.node(a);
    if n.op != OpCode::Select {
        return None;
    }
    let k = cx.const_val(b)?;
    let yes = (cx.const_val(n.b)? == k) == equal;
    let no = (cx.const_val(n.c)? == k) == equal;
    (yes != no).then_some((n.a, yes))
}

fn project(cx: &Context, es: &[Expr], meter: &mut Meter<'_>) -> Option<bool> {
    let mut stack: Vec<_> = es.iter().map(|x| (x.index(), true)).collect();
    let mut seen = IdSet::default();
    let mut atoms = Vec::new();
    while let Some((i, pos)) = stack.pop() {
        meter.visit().ok()?;
        if !seen.insert((i, pos)) {
            continue;
        }
        if seen.len() > 128 {
            return None;
        }
        let n = cx.node(i);
        let equal = (n.op == OpCode::Eq) == pos;
        if n.op == OpCode::Not {
            stack.push((n.a, !pos));
        } else if n.op == if pos { OpCode::And } else { OpCode::Or } {
            stack.extend([(n.a, pos), (n.b, pos)]);
        } else if matches!(n.op, OpCode::Eq | OpCode::Ne)
            && let Some(v) = selector(cx, n.a, n.b, equal).or_else(|| selector(cx, n.b, n.a, equal))
        {
            stack.push(v);
        } else {
            atoms.push((i, pos));
        }
    }
    let mut links = Links::default();
    meter
        .charge(Counter::PassWork, 16 * atoms.len() as u64)
        .ok()?;
    links.collect(cx, &atoms);
    if links.rhs.is_empty()
        && !atoms.iter().any(|&(i, pos)| {
            let n = cx.node(i);
            n.op == (if pos { OpCode::Or } else { OpCode::And })
                && cx.fp_desc(n.a).is_some()
                && cx.fp_desc(n.b).is_some()
        })
    {
        return None;
    }
    for (id, pos) in &mut atoms {
        let n = cx.node(*id);
        if matches!(n.op, OpCode::Eq | OpCode::Ne) {
            let equal = (n.op == OpCode::Eq) == *pos;
            let fixed = |i| *links.fixed.get(&i).unwrap_or(&i);
            if let Some((x, p)) = selector(cx, n.a, fixed(n.b), equal)
                .or_else(|| selector(cx, n.b, fixed(n.a), equal))
            {
                *id = x;
                *pos = p;
            }
        }
    }
    if cast::conflict(cx, &links, &atoms, meter) {
        return Some(true);
    }
    let mut proof = Projection {
        cx,
        links,
        out: Context::new(),
        memo: IdMap::default(),
        meter,
    };
    Some(proof.refutes(&atoms))
}

pub(super) fn conflict(
    cx: &Context,
    es: &[Expr],
    cfg: &mut prove::Config,
    deadline: Option<Deadline<'_>>,
) -> bool {
    if !cfg.simplify
        || cfg.certificate
        || cfg.strict
        || cfg.proved_words
        || !(1..=64).contains(&es.len())
    {
        return false;
    }
    const FLOAT: u128 = (1 << OpCode::FDiv as u8)
        | (1 << OpCode::FAdd as u8)
        | (1 << OpCode::FMul as u8)
        | (1 << OpCode::FRound as u8);
    if !es
        .iter()
        .any(|e| cx.meta[e.index() as usize].ops & FLOAT != 0)
    {
        return false;
    }
    let mut meter = Meter::new(cfg.simplify_budget, deadline);
    let r = project(cx, es, &mut meter);
    cfg.simplify_budget = cfg.simplify_budget.saturating_sub(&meter.spent);
    r == Some(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        CmpOpExt, Error, RoundingMode, Width,
        fp::{FpCmpOp, FpTest},
    };

    fn link(cx: &mut Context, f: FpFormat, x: Expr, y: Expr, z: Expr) -> Result<Expr, Error> {
        let bits = cx.cmp(CmpOpExt::Eq, x, y)?;
        let a = cx.fp_test(f, FpTest::Nan, x)?;
        let b = cx.fp_test(f, FpTest::Nan, z)?;
        let exceptional = cx.and(a, b)?;
        cx.or(bits, exceptional)
    }

    #[test]
    fn projections_require_true_mode_facts_and_both_alternatives() -> Result<(), Error> {
        let mut cx = Context::new();
        let f = FpFormat::F32;
        let x = cx.symbol("x", f.width())?;
        let y = cx.symbol("y", f.width())?;
        let z = cx.symbol("z", f.width())?;
        let bits = cx.symbol("mode", Width::W8)?;
        let c = cx.constant(&BitVec::one(Width::W8))?;
        let mode = cx.cmp(CmpOpExt::Eq, bits, c)?;
        let lo = cx.constant(&BitVec::from_f32(-1.0))?;
        let hi = cx.constant(&BitVec::from_f32(1.0))?;
        let lim = cx.constant(&BitVec::from_f32(3.0))?;
        let large = cx.constant(&BitVec::from_f32(4.0))?;
        let a = cx.fp_cmp(f, FpCmpOp::Le, lo, x)?;
        let b = cx.fp_cmp(f, FpCmpOp::Le, x, hi)?;
        let inside = cx.and(a, b)?;
        let zero = cx.constant(&BitVec::zero(Width::W8))?;
        let flag = cx.select(inside, c, zero)?;
        let bound = cx.cmp(CmpOpExt::Ne, flag, zero)?;
        let square = cx.fp(FpOp::Mul(RoundingMode::Rne), f, &[x, x])?;
        let choice = cx.select(mode, square, large)?;
        let saved = link(&mut cx, f, y, choice, choice)?;
        let alias = link(&mut cx, f, z, y, y)?;
        let above = cx.fp_cmp(f, FpCmpOp::Gt, z, lim)?;
        let below = cx.fp_cmp(f, FpCmpOp::Lt, z, lo)?;
        let small = cx.fp_cmp(f, FpCmpOp::Lt, z, hi)?;
        let either = cx.or(above, below)?;
        let possible = cx.or(above, small)?;
        let wrong = link(&mut cx, f, y, choice, z)?;
        let other = link(&mut cx, FpFormat::new(9, 23)?, y, choice, choice)?;
        let not_above = cx.not(above)?;
        let not_below = cx.not(below)?;
        let safe = cx.and(not_above, not_below)?;
        let value = cx.select(safe, c, zero)?;
        let first = cx.symbol("first", Width::W8)?;
        let last = cx.symbol("last", Width::W8)?;
        let store = cx.cmp(CmpOpExt::Eq, first, value)?;
        let copy = cx.cmp(CmpOpExt::Eq, last, first)?;
        let bad = cx.cmp(CmpOpExt::Eq, last, zero)?;
        let ok = cx.cmp(CmpOpExt::Eq, last, c)?;
        let roots = [mode, bound, saved, alias, either];
        let conflict = |es: &[Expr]| super::conflict(&cx, es, &mut prove::Config::default(), None);
        assert!(conflict(&roots));
        assert!(conflict(&[mode, bound, saved, alias, store, copy, bad]));
        assert!(!conflict(&[mode, bound, saved, alias, store, copy, ok]));
        assert!(!conflict(&[mode, bound, saved, alias, store, bad]));
        assert!(!conflict(&roots[1..]));
        assert!(!conflict(&[mode, bound, saved, alias, possible]));
        assert!(!conflict(&[mode, bound, wrong, alias, either]));
        assert!(!conflict(&[mode, bound, other, alias, either]));
        for mut cfg in [
            prove::Config {
                strict: true,
                ..Default::default()
            },
            prove::Config {
                proved_words: true,
                ..Default::default()
            },
            prove::Config {
                certificate: true,
                ..Default::default()
            },
        ] {
            assert!(!super::conflict(&cx, &roots, &mut cfg, None));
        }
        Ok(())
    }

    #[test]
    fn integer_cast_aliases_require_the_same_mode_and_a_proved_select_branch() -> Result<(), Error>
    {
        use RoundingMode::{Rne, Rtz};
        let f = FpFormat::new(4, 4)?;
        let w = Width::new(3)?;
        let mut cx = Context::new();
        let x = cx.symbol("x", f.width())?;
        let y = cx.symbol("y", f.width())?;
        let alt = cx.symbol("alt", w)?;
        let k = f.from_uint(Rne, &BitVec::wrapping_from_u64(Width::W8, 4));
        let lo = cx.constant(&f.neg(&k)?)?;
        let hi = cx.constant(&k)?;
        let lower = cx.fp_cmp(f, FpCmpOp::Le, lo, x)?;
        let upper = cx.fp_cmp(f, FpCmpOp::Lt, x, hi)?;
        let closed = cx.fp_cmp(f, FpCmpOp::Le, x, hi)?;
        let outside = cx.fp_test(f, FpTest::Nan, x)?;
        let inf = cx.fp_test(f, FpTest::Infinite, x)?;
        let special = cx.or(outside, inf)?;
        let finite = cx.not(special)?;
        let range = cx.and(lower, upper)?;
        let ok = cx.and(finite, range)?;
        let q = cx.fp(FpOp::RoundToIntegral(Rtz), f, &[x])?;
        let equal = cx.fp_cmp(f, FpCmpOp::Eq, q, y)?;
        let bad = cx.not(equal)?;
        let three = cx.constant(&f.from_uint(Rne, &BitVec::wrapping_from_u64(Width::W8, 3)))?;
        let narrow = cx.fp_cmp(f, FpCmpOp::Lt, x, three)?;
        for (gate, rm, expected) in [(ok, Rtz, true), (ok, Rne, false), (narrow, Rtz, false)] {
            let raw = cx.fp(FpOp::ToSInt(rm, w), f, &[x])?;
            let bits = cx.select(gate, raw, alt)?;
            let result = cx.fp(FpOp::FromSInt(Rne), f, &[bits])?;
            let named = link(&mut cx, f, y, result, result)?;
            let check =
                |bounds: &[Expr]| super::conflict(&cx, bounds, &mut prove::Config::default(), None);
            assert_eq!(check(&[lower, upper, named, bad]), expected);
            assert!(!check(&[lower, closed, named, bad]));
            assert!(!check(&[upper, named, bad]));
            assert!(!check(&[lower, upper, named, equal]));
        }
        Ok(())
    }
}
