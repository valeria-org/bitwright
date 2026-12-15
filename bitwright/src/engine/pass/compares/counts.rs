//! Exact count comparisons, parity, and rank in the subset order.
use super::super::{bitwise, order};
use super::{BinOp, BitVec, CmpOp, Context, Counter, Fin, OpCode, Runner, Step, Stop, finish_word};

/// Recover a complete count through lossless extensions.
#[inline]
pub(super) fn arg(cx: &Context, id: u32) -> Option<u32> {
    let mut cur = id;
    for _ in 0..3 {
        let pn = cx.node(cur);
        if pn.op == OpCode::Popcnt {
            return Some(pn.a);
        }
        // At widths 1 and 2, the maximum count sets the sign bit.
        if pn.op == OpCode::Zext || (pn.op == OpCode::Sext && cx.wid(pn.a) > 2) {
            cur = pn.a;
        } else {
            break;
        }
    }
    None
}

/// A placement is the transpose of an extract. The enclosing intersections
/// already establish the wide and narrow widths of the two operands.
fn placement(cx: &Context, id: u32, y: u32, lo: u32) -> bool {
    let n = cx.node(id);
    match n.op {
        OpCode::Zext => lo == 0 && n.a == y,
        OpCode::Shl => {
            let z = cx.node(n.a);
            z.op == OpCode::Zext
                && z.a == y
                && cx.const_val(n.b).and_then(|v| v.to_u64()) == Some(u64::from(lo))
        }
        OpCode::Concat => {
            n.a == y
                && u32::from(cx.wid(n.b)) == lo
                && cx.const_val(n.b).is_some_and(|v| v.is_zero())
        }
        _ => false,
    }
}

/// Check T(x) & y against x & transpose(T)(y). At any assignment each
/// surviving pair of positions (i,j) contributes x[i] & y[j] once to both
/// counts. Controls can depend on either payload, but must be shared.
fn transpose(cx: &Context, tx: u32, y: u32, x: u32, ty: u32) -> bool {
    use OpCode::{BitRev, Bswap, Extract, LShr, Pdep, Pext, RotL, RotR, Shl};
    let (a, b) = (cx.node(tx), cx.node(ty));
    if a.op == Extract {
        return a.a == x && placement(cx, ty, y, a.b);
    }
    if b.op == Extract {
        return b.a == y && placement(cx, tx, x, b.b);
    }
    if a.a != x || b.a != y {
        return false;
    }
    match (a.op, b.op) {
        (BitRev, BitRev) | (Bswap, Bswap) => true,
        (RotL, RotR) | (RotR, RotL) | (Shl, LShr) | (LShr, Shl) | (Pext, Pdep) | (Pdep, Pext) => {
            a.b == b.b
        }
        // Constructors store nonzero constant rotations as left rotations.
        (RotL, RotL) => {
            let count = |k| cx.const_val(k)?.to_u64();
            matches!((count(a.b), count(b.b)), (Some(i), Some(j))
                if i.checked_add(j) == Some(u64::from(a.width)))
        }
        _ => false,
    }
}

/// Only a whole-word permutation or a zero extension can be erased here.
/// A partial move needs the second intersection in the transpose test.
fn unpermute(cx: &Context, id: u32) -> u32 {
    let n = cx.node(id);
    match n.op {
        OpCode::RotL | OpCode::RotR | OpCode::BitRev | OpCode::Bswap | OpCode::Zext => n.a,
        _ => id,
    }
}

fn same_weight(cx: &Context, x: u32, y: u32) -> bool {
    let (u, v) = (unpermute(cx, x), unpermute(cx, y));
    if u == v || u == y || v == x {
        return true;
    }
    let (a, b) = (cx.node(u), cx.node(v));
    if a.op != OpCode::And || b.op != OpCode::And {
        return false;
    }
    for (tx, y) in [(a.a, a.b), (a.b, a.a)] {
        for (x, ty) in [(b.a, b.b), (b.b, b.a)] {
            if transpose(cx, tx, y, x, ty) {
                return true;
            }
        }
    }
    false
}

/// h(a ^ b) = h(a) + h(b) - 2*h(a & b). Equal counts determine the
/// low bit only. Complementing a word flips parity exactly at odd widths.
#[inline]
pub(super) fn parity(cx: &Context, id: u32) -> Option<u64> {
    let n = cx.node(id);
    let raw = match n.op {
        OpCode::And
            if cx.node(n.a).op == OpCode::Popcnt && cx.const_val(n.b)?.to_u64() == Some(1) =>
        {
            cx.node(n.a).a
        }
        OpCode::Extract if n.width == 1 && n.b == 0 && cx.node(n.a).op == OpCode::Popcnt => {
            cx.node(n.a).a
        }
        // At width one the constructor folds both the count and its mask.
        OpCode::Xor if n.width == 1 => id,
        _ => return None,
    };
    let peel = |v| {
        let t = cx.node(v);
        if t.op == OpCode::Not {
            (t.a, true)
        } else {
            (v, false)
        }
    };
    let (word, flip) = peel(raw);
    let xor = cx.node(word);
    if xor.op != OpCode::Xor {
        return None;
    }
    let odd = if same_weight(cx, xor.a, xor.b) {
        flip
    } else {
        let (a, left) = peel(xor.a);
        let (b, right) = peel(xor.b);
        if (!left && !right) || !same_weight(cx, a, b) {
            return None;
        }
        flip ^ left ^ right
    };
    Some(u64::from(odd && xor.width & 1 != 0))
}

const COLUMN_VISITS: u32 = 24;

// The submask and bitwise tests below treat non-Boolean leaves as independent
// inputs unless they can see through a word view. For small view-free regions
// one 64-row table covers every assignment of up to six such inputs.
#[derive(Default)]
struct Column {
    ids: [u32; super::ARM_ATOMS.len()],
    len: usize,
    masks: bool,
    visits: u32,
}

impl Column {
    fn read(&mut self, cx: &Context, i: u32) -> Option<u64> {
        if self.visits == COLUMN_VISITS {
            return None;
        }
        self.visits += 1;
        let n = cx.node(i);
        Some(match n.op {
            OpCode::Not => !self.read(cx, n.a)?,
            OpCode::And => self.read(cx, n.a)? & self.read(cx, n.b)?,
            OpCode::Or => self.read(cx, n.a)? | self.read(cx, n.b)?,
            OpCode::Xor => self.read(cx, n.a)? ^ self.read(cx, n.b)?,
            OpCode::Const => {
                let v = cx.const_val(i)?;
                self.masks |= !v.is_zero() && !v.is_ones();
                0u64.wrapping_sub(v.limbs()[0] & 1)
            }
            // The windowed submask check can see correlations across views.
            OpCode::Extract | OpCode::Zext | OpCode::Sext | OpCode::Concat => return None,
            _ => {
                let index = if let Some(k) = self.ids[..self.len].iter().position(|&a| a == i) {
                    k
                } else {
                    let k = self.len;
                    *self.ids.get_mut(k)? = i;
                    self.len += 1;
                    k
                };
                super::ARM_ATOMS[index]
            }
        })
    }

    fn inclusion(&mut self, cx: &Context, x: u32, y: u32) -> Option<(bool, bool)> {
        let boolean = |i| {
            matches!(
                cx.node(i).op,
                OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Not
            )
        };
        // Bypass declared contexts in O(1), including declarations hidden
        // inside opaque leaves. One-bit selects have their own wide reader.
        if cx.declaration_revision != 0 || cx.wid(x) == 1 || !(boolean(x) || boolean(y)) {
            return None;
        }
        let a = self.read(cx, x)?;
        let b = self.read(cx, y)?;
        let pair = (a & !b == 0, b & !a == 0);
        // Uniform literals give the same table in every column. For other
        // masks, column zero can only rule out both structural proofs.
        (!self.masks || pair == (false, false)).then_some(pair)
    }
}

fn subset(r: &mut Runner<'_, '_>, cx: &Context, x: u32, y: u32) -> Result<bool, Stop> {
    let mut left = order::SUBMASK_STEPS;
    let yes = order::submask(cx, x, 0, y, 0, cx.wid(x), &mut left);
    r.meter
        .charge(Counter::PassWork, u64::from(order::SUBMASK_STEPS - left))?;
    Ok(yes)
}

pub(super) fn reduce(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    id: u32,
    op: CmpOp,
    x: u32,
    y: u32,
) -> Result<Option<Step>, Stop> {
    // Equal weights suffice even across source widths and for signed
    // comparison of narrow counts. They do not imply bitwise inclusion.
    if same_weight(cx, x, y) {
        if r.hooks.is_some_and(|h| !h.fold_known(cx, cx.handle(id))) {
            return Ok(None);
        }
        let before = cx.len() as u32;
        let yes = matches!(op, CmpOp::Eq | CmpOp::Ule | CmpOp::Sle);
        let e = super::bool_const(r, cx, yes)?;
        return finish_word(r, cx, id, e, before, &[], Fin::FINAL, false).map(Some);
    }
    if cx.wid(x) != cx.wid(y) {
        return Ok(None);
    }
    // Popcnt and the lossless extensions accepted by the caller never exceed
    // the operand width. For widths one and two the sign bit can be set.
    let op = match op {
        CmpOp::Slt | CmpOp::Sle if cx.wid(cx.node(id).a) < 3 => return Ok(None),
        CmpOp::Slt => CmpOp::Ult,
        CmpOp::Sle => CmpOp::Ule,
        op => op,
    };
    let mut column = Column::default();
    let direct = if r.assumptions.is_none() {
        column.inclusion(cx, x, y)
    } else {
        None
    };
    if column.visits != 0 {
        r.meter
            .charge(Counter::PassWork, u64::from(column.visits))?;
    }
    let (xy, yx) = if let Some(pair) = direct {
        pair
    } else if subset(r, cx, x, y)? {
        (true, false)
    } else if subset(r, cx, y, x)? {
        (false, true)
    } else {
        bitwise::inclusion(r, cx, x, y)?
    };
    if !xy && !yx {
        return Ok(None);
    }
    let before = cx.len() as u32;
    let cmp = match op {
        CmpOp::Ule if xy => None,
        CmpOp::Ult if yx => None,
        CmpOp::Ule | CmpOp::Eq => Some(CmpOp::Eq),
        CmpOp::Ult | CmpOp::Ne => Some(CmpOp::Ne),
        _ => return Ok(None),
    };
    let Some(cmp) = cmp else {
        if r.hooks.is_some_and(|h| !h.fold_known(cx, cx.handle(id))) {
            return Ok(None);
        }
        let e = super::bool_const(r, cx, op == CmpOp::Ule)?;
        return finish_word(r, cx, id, e, before, &[], Fin::FINAL, false).map(Some);
    };
    // Test equality of the sets, eliminating common operations when their
    // symmetric difference is just a XOR b (meet vs join) or a AND b (XOR vs join).
    let (a, b) = (cx.node(x), cx.node(y));
    let (a, b) = if a.op == OpCode::Or { (b, a) } else { (a, b) };
    let (e, atoms) = if b.op == OpCode::Or
        && matches!(a.op, OpCode::And | OpCode::Xor)
        && ((a.a == b.a && a.b == b.b) || (a.a == b.b && a.b == b.a))
    {
        let e = r.build(cx, |cx| {
            if a.op == OpCode::And {
                return cx.c_cmp(cmp, a.a, a.b);
            }
            let common = cx.c_bin(BinOp::And, a.a, a.b)?;
            let zero = cx.mk_const(&BitVec::zero(cx.width_of(common)))?;
            cx.c_cmp(cmp, common, zero)
        })?;
        (e, [a.a, a.b])
    } else {
        (r.build(cx, |cx| cx.c_cmp(cmp, x, y))?, [x, y])
    };
    finish_word(r, cx, id, e, before, &atoms, Fin::FINAL, false).map(Some)
}

/// A count balance is exact iff no column generates a carry or borrow.
/// Summing the column equations gives gap = popcnt(outgoing) + final_out.
/// This nonnegative gap is at most W + 1 and fits the count carrier at
/// widths >= 2, even when a count addition or subtraction itself wraps.
pub(super) fn balance(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    id: u32,
    op: CmpOp,
    pop_a: Option<u32>,
    pop_b: Option<u32>,
) -> Result<Option<Step>, Stop> {
    let n = cx.node(id);
    let (single, pair) = match (pop_a, pop_b) {
        (Some(a), None) => (a, cx.node(n.b)),
        (None, Some(b)) => (b, cx.node(n.a)),
        _ => return Ok(None),
    };
    if pair.width == 1 || !matches!(pair.op, OpCode::Add | OpCode::Sub) {
        return Ok(None);
    }
    let (Some(x), Some(y)) = (arg(cx, pair.a), arg(cx, pair.b)) else {
        return Ok(None);
    };
    // A - B == C  iff  A == B + C, including for modular observations.
    let (sum, a, b) = if pair.op == OpCode::Sub {
        (x, y, single)
    } else {
        (single, x, y)
    };
    let s = cx.node(sum);
    let (x, y, borrow) =
        if s.op == OpCode::Add && ((s.a == a && s.b == b) || (s.a == b && s.b == a)) {
            (a, b, false)
        } else if let Some((_, subtrahend)) = [(a, b), (b, a)].into_iter().find(|&(d, z)| {
            let v = cx.node(d);
            v.op == OpCode::Sub && v.a == sum && v.b == z
        }) {
            (sum, subtrahend, true)
        } else {
            return Ok(None);
        };
    let before = cx.len() as u32;
    let e = r.build(cx, |cx| {
        let common = cx.c_bin(BinOp::And, x, y)?;
        let rhs = if borrow {
            y
        } else {
            cx.mk_const(&BitVec::zero(cx.width_of(x)))?
        };
        cx.c_cmp(op, common, rhs)
    })?;
    finish_word(r, cx, id, e, before, &[x, y], Fin::FINAL, false).map(Some)
}

#[cfg(test)]
mod column_tests {
    use super::*;
    use crate::{KnownBits, ParseOptions, Width};

    fn relation(cx: &mut Context, a: &str, b: &str, w: Width) -> Option<(bool, bool)> {
        let opts = ParseOptions::width(w);
        let x = cx.parse(a, &opts).unwrap();
        let y = cx.parse(b, &opts).unwrap();
        Column::default().inclusion(cx, cx.id(x).unwrap(), cx.id(y).unwrap())
    }

    #[test]
    fn columns_share_atoms_and_never_prove_from_a_partial_mask() {
        let mut cx = Context::new();
        let w = Width::W8;
        assert_eq!(relation(&mut cx, "x^y", "x&y", w), Some((false, false)));
        assert_eq!(relation(&mut cx, "x^y", "x|y", w), Some((true, false)));
        assert_eq!(relation(&mut cx, "x|y", "x&y", w), Some((false, true)));
        assert_eq!(relation(&mut cx, "x&3", "y&5", w), Some((false, false)));
        // At bit 0 the right side is always zero. At bit 7 it need not be.
        assert_eq!(relation(&mut cx, "x&1", "y&128", w), None);
        assert_eq!(relation(&mut cx, "x&1", "x&3", w), None);
        assert_eq!(relation(&mut cx, "x|y|a|b", "c|d|e", w), None);
    }

    #[test]
    fn columns_leave_views_declarations_and_large_regions_to_the_full_reader() {
        let mut cx = Context::new();
        let w = Width::W8;
        let wide = cx.symbol("wide", Width::W16).unwrap();
        let x = cx.symbol("x", w).unwrap();
        let low = cx.trunc(wide, w).unwrap();
        let region = cx.bin(BinOp::And, x, low).unwrap();
        let (a, b) = (cx.id(region).unwrap(), cx.id(x).unwrap());
        assert_eq!(Column::default().inclusion(&cx, a, b), None);
        let mut table = Column {
            visits: COLUMN_VISITS - 1,
            ..Column::default()
        };
        assert_eq!(table.inclusion(&cx, a, b), None);
        assert_eq!(table.visits, COLUMN_VISITS);
        cx.declare_known(x, KnownBits::constant(&BitVec::one(w)))
            .unwrap();
        assert_eq!(relation(&mut cx, "(x+1)&y", "y", w), None);
        assert_eq!(relation(&mut Context::new(), "x^y", "x&y", Width::W1), None);
    }

    #[test]
    fn small_popcounts_keep_masks_and_signed_order() {
        use crate::engine::tests::equivalent;
        use crate::engine::{Engine, Phase, Strategy};
        use crate::testutil::Rng;

        let mut rng = Rng(11);
        let engine = Engine::builder()
            .builtin()
            .strategy(Strategy::new("columns", vec![Phase::Compares]))
            .build()
            .unwrap();
        for bits in [2, 4] {
            let w = Width::new(bits).unwrap();
            let opts = ParseOptions::width(w);
            let mut cx = Context::new();
            for text in [
                "popcnt(x^y) == popcnt(x&y)",
                "popcnt(x&1) <=u popcnt(y&2)",
                "popcnt(x&y) <=s popcnt(x|y)",
                "popcnt(x^y) <u popcnt(x|y)",
            ] {
                let input = cx.parse(text, &opts).unwrap();
                let out = engine.simplify(&mut cx, input).unwrap().expr;
                assert!(equivalent(&mut cx, input, out, &mut rng), "{bits}: {text}");
            }
        }
    }
}
