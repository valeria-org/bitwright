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
mod congruence;
mod counters;
mod differences;
mod midpoint;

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

// x < k or isNaN(x) is !(k <= x) for a finite constant k,
// including at NaN. Also recognize the De Morgan spelling. Require
// the same operand and floating-point format in the comparison and guard.
fn unordered(cx: &Context, id: u32, positive: bool) -> Option<(FpOp, Key, Key)> {
    let n = cx.node(id);
    if n.op != if positive { OpCode::Or } else { OpCode::And } {
        return None;
    }
    for (test, guard) in [(n.a, n.b), (n.b, n.a)] {
        let g = cx.node(guard);
        let t = cx.node(test);
        let (cmp, (x, f)) = match (positive, t.op, g.op) {
            (true, _, OpCode::Ult) => (test, nan(cx, guard)?),
            (false, OpCode::Not, OpCode::Ule) => (t.a, magnitude(cx, g.b, g.a)?),
            _ => continue,
        };
        let d = cx.fp_desc(cmp)?;
        let p = cx.node(cmp);
        let k = if p.a == x {
            p.b
        } else if p.b == x {
            p.a
        } else {
            return None;
        };
        if d.format != f || super::literal(cx, k, f).is_none() {
            return None;
        }
        let op = match d.op {
            FpOp::Lt => FpOp::Le,
            FpOp::Le => FpOp::Lt,
            _ => return None,
        };
        return Some((op, (p.b, f), (p.a, f)));
    }
    None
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
    selector: Option<u32>,
    case: Option<u64>,
    meter: &'b mut Meter<'c>,
}

impl Projection<'_, '_, '_> {
    // A compact selector (for example a rounding mode) often guards an
    // entire expression. Choose one such word only. All other unknown
    // selectors remain opaque, even when their widths happen to agree.
    fn guard(&mut self, id: u32) -> Option<bool> {
        if let Some(value) = self.links.truth(self.cx, id) {
            return Some(value);
        }
        let n = self.cx.node(id);
        if !matches!(n.op, OpCode::Eq | OpCode::Ne) {
            return None;
        }
        for (x, k) in [(n.a, n.b), (n.b, n.a)] {
            if self.cx.node(x).op == OpCode::Sym
                && self.cx.wid(x) <= 3
                && let Some(literal) = self.cx.const_val(k)
                && *self.selector.get_or_insert(x) == x
            {
                return Some((self.case? == literal.to_u64()?) == (n.op == OpCode::Eq));
            }
        }
        None
    }

    // Every bit pattern is covered, including out-of-range codes. Rebuild
    // the term map under each hypothesis. The meter and deadline are
    // shared by all cases, so abandoning any branch is inconclusive.
    fn covers(&mut self, atoms: &[(u32, bool)]) -> bool {
        if self.refutes(atoms) {
            return true;
        }
        let Some(x) = self.selector else { return false };
        for pattern in 0..(1 << self.cx.wid(x)) {
            if self
                .meter
                .charge(Counter::PassWork, 16 * atoms.len() as u64)
                .is_err()
            {
                return false;
            }
            self.memo.clear();
            self.case = Some(pattern);
            if !self.refutes(atoms) {
                return false;
            }
        }
        true
    }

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
            && let Some(p) = self.guard(n.a)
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
            if let Some((op, x, y)) = unordered(self.cx, id, pos) {
                if let (Some(a), Some(b)) = (self.term(x, 0), self.term(y, 0))
                    && let Ok(cmp) = self.out.fp(op, x.1, &[a, b])
                    && let Ok(violation) = self.out.not(cmp)
                {
                    roots.push(violation);
                }
                continue;
            }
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
    if counters::conflict(cx, &atoms, meter) == Some(true) {
        return Some(true);
    }
    if differences::conflict(cx, &atoms, meter)? {
        return Some(true);
    }
    links.collect(cx, &atoms);
    if congruence::conflict(cx, &atoms, &links, meter) == Some(true) {
        return Some(true);
    }
    if midpoint::conflict(cx, &atoms, &links, meter) == Some(true) {
        return Some(true);
    }
    if links.rhs.is_empty()
        && !es.iter().any(|e| {
            cx.has_arrays(e.index())
                || cx.meta[e.index() as usize].ops & (1 << OpCode::Select as u8) != 0
        })
        && !atoms.iter().any(|&(i, pos)| {
            let n = cx.node(i);
            unordered(cx, i, pos).is_some()
                || n.op == (if pos { OpCode::Or } else { OpCode::And })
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
        selector: None,
        case: None,
        meter,
    };
    Some(proof.covers(&atoms))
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
    fn rounded_updates_need_the_same_base_and_a_matching_nan_guard() -> Result<(), Error> {
        let f = FpFormat::F32;
        let mut cx = Context::new();
        let x = cx.symbol("x", f.width())?;
        let y = cx.symbol("y", f.width())?;
        let z = cx.symbol("z", f.width())?;
        let zero = cx.constant(&f.zero(false))?;
        let half = cx.constant(&BitVec::from_f32(0.5))?;
        let one = cx.constant(&BitVec::from_f32(1.0))?;
        let two = cx.constant(&BitVec::from_f32(2.0))?;
        let mut es = Vec::new();
        for v in [x, y] {
            es.push(cx.fp(FpOp::Le, f, &[one, v])?);
            es.push(cx.fp(FpOp::Le, f, &[v, two])?);
        }
        let check = |cx: &Context, es: &[Expr]| {
            super::conflict(cx, es, &mut prove::Config::default(), None)
        };
        for rm in RoundingMode::ALL {
            for (base, divisor, guard, expected) in [
                (x, two, false, true),
                (x, half, false, false),
                (z, two, false, false),
                (x, two, true, false),
            ] {
                let diff = cx.fp_sub(f, rm, y, base)?;
                let delta = cx.fp(FpOp::Div(rm), f, &[diff, divisor])?;
                let sum = cx.fp(FpOp::Add(rm), f, &[x, delta])?;
                let small = cx.fp(FpOp::Lt, f, &[sum, one])?;
                let not_small = cx.not(small)?;
                let nan = cx.fp_test(f, FpTest::Nan, if guard { z } else { sum })?;
                let ordered = cx.not(nan)?;
                let normal = cx.and(not_small, ordered)?;
                es.push(cx.not(normal)?);
                assert_eq!(check(&cx, &es), expected);
                es.pop();
                es.push(cx.or(small, nan)?);
                assert_eq!(check(&cx, &es), expected);
                es.pop();
            }
            // A difference of bounded variables can span zero. Its
            // squared image cannot be negative.
            let diff = cx.fp_sub(f, rm, x, y)?;
            let square = cx.fp(FpOp::Mul(rm), f, &[diff, diff])?;
            let negative = cx.fp(FpOp::Lt, f, &[square, zero])?;
            let is_nan = cx.fp_test(f, FpTest::Nan, square)?;
            let valid = cx.not(is_nan)?;
            let nonnegative = cx.not(negative)?;
            let normal = cx.and(valid, nonnegative)?;
            es.push(cx.not(normal)?);
            assert!(check(&cx, &es));
            es.pop();
        }
        Ok(())
    }

    #[test]
    fn selector_partitions_cover_the_last_code_and_keep_independent_words() -> Result<(), Error> {
        let mut cx = Context::new();
        let f = FpFormat::F32;
        let x = cx.symbol("x", f.width())?;
        let i = cx.symbol("i", Width::new(3)?)?;
        let j = cx.symbol("j", Width::new(3)?)?;
        let seven = cx.constant_u64(Width::new(3)?, 7)?;
        let last = cx.cmp(CmpOpExt::Eq, i, seven)?;
        let other = cx.cmp(CmpOpExt::Ne, j, seven)?;
        let zero = cx.constant(&f.zero(false))?;
        let one = cx.constant(&BitVec::from_f32(1.0))?;
        let two = cx.constant(&BitVec::from_f32(2.0))?;
        let lo = cx.fp(FpOp::Le, f, &[zero, x])?;
        let hi = cx.fp(FpOp::Le, f, &[x, one])?;
        let square = cx.fp(FpOp::Mul(RoundingMode::Rne), f, &[x, x])?;
        let safe = cx.select(last, x, square)?;
        let bad = cx.select(last, two, square)?;
        let different = cx.select(other, two, square)?;
        let nested = cx.select(last, different, square)?;
        for (term, expected) in [(safe, true), (bad, false), (nested, false)] {
            let large = cx.fp(FpOp::Lt, f, &[one, term])?;
            let roots = [lo, hi, large];
            let mut cfg = prove::Config::default();
            assert_eq!(super::conflict(&cx, &roots, &mut cfg, None), expected);
            cfg.simplify_budget = crate::engine::Budget::default().with_pass_work(256);
            assert!(!super::conflict(&cx, &roots, &mut cfg, None));
        }
        Ok(())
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
