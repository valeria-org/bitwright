//! Recover a leading or trailing zero count from a priority tree. The test
//! at each branch must ask whether any bit of a contiguous interval is set.
//! Interpret the entire comparison before building new nodes. Never change
//! an assertion on a miss, or assume a value for an out-of-range count.
use crate::engine::budget::{Counter, Meter};
use crate::engine::{Allowance, Budget, Deadline};
use crate::expr::{Context, Node, OpCode};
use crate::{BinOp, BitVec, CmpOp, Error, UnOp, Width};

pub(super) const MAX_TREE: u32 = 32_768;
const MAX_PEEL: usize = 6;
const MIN_BITS: u16 = 3;

fn scan_head(cx: &Context, s: Node) -> bool {
    use OpCode::*;
    s.op == Select
        && matches!(
            (cx.node(s.b).op, cx.node(s.c).op),
            (Select, Const | Select) | (Const, Select)
        )
}

/// Constant-time gate only. No descent into a native count's payload.
pub(super) fn trailing_sum(cx: &Context, sum: u32) -> bool {
    let n = cx.node(sum);
    let possible = |id| {
        let term = cx.node(id);
        term.op == OpCode::Ctz || scan_head(cx, term)
    };
    n.op == OpCode::Add && n.width >= 3 && possible(n.a) && possible(n.b)
}

/// Recover both words only for full-width trailing-zero counts. Their sum
/// cannot wrap because at W >= 3 even two zero sentinels fit in W bits.
/// The caller charges the candidate and visit for the entire identity.
pub(super) fn trailing_pair(cx: &Context, sum: u32, meter: &mut Meter<'_>) -> Option<(u32, u32)> {
    let mut scan = Scan { cx, meter };
    let n = scan.read(sum)?;
    if n.op != OpCode::Add || n.width < 3 {
        return None;
    }
    // Screen both immediate tests before traversing either tree. A complete
    // low-first scan begins at bit 0 and ends at the original word width.
    let mut start = |id| {
        let term = scan.read(id)?;
        let first = match term.op {
            OpCode::Ctz => None,
            OpCode::Select => Some(scan.first(term)?),
            _ => return None,
        };
        let word = first.map_or(term.a, |f| f.word);
        (first.is_none_or(|f| f.lo == 0) && scan.read(word)?.width == n.width)
            .then_some((word, first))
    };
    let (a, left) = start(n.a)?;
    let (b, right) = start(n.b)?;
    for (id, test) in [(n.a, left), (n.b, right)] {
        if let Some(first) = test
            && scan.scan(id, first, false)?.len != n.width
        {
            return None;
        }
    }
    Some((a, b))
}

/// O(1) admission only. A plain sum on both sides or an isolated selector
/// is too common to justify scanning it.
pub(super) fn candidate(cx: &Context, n: Node, tree: u32) -> bool {
    use OpCode::*;
    if !(8..=MAX_TREE).contains(&tree) || !matches!(n.op, Eq | Ne) || cx.wid(n.a) == 1 {
        return false;
    }
    // A scan of at least three bits must branch again. A clipped sum
    // may instead have a lowered addend. Do not look through native
    // counts: their payloads may contain arbitrary unrelated selectors.
    let lowered_sum = |arm: Node| {
        arm.op == Add && (scan_head(cx, cx.node(arm.a)) || scan_head(cx, cx.node(arm.b)))
    };
    let possible = |s: Node, peer: Node| {
        s.op == Select
            && matches!(peer.op, Select | Add | Ctz | Clz)
            && (scan_head(cx, s)
                || cx.is_const(s.b) && lowered_sum(cx.node(s.c))
                || cx.is_const(s.c) && lowered_sum(cx.node(s.b)))
    };
    let (a, b) = (cx.node(n.a), cx.node(n.b));
    possible(a, b) || possible(b, a)
}

/// The trial gets one slice of the caller's allowance, including failed
/// recognitions and any new nodes interned while constructing the predicate.
pub(super) fn recover(
    cx: &mut Context,
    cmp: Node,
    inverted: bool,
    budget: &mut Budget,
    allowance: &mut Allowance,
    deadline: Option<Deadline<'_>>,
) -> Result<Option<u32>, Error> {
    let mut meter = Meter::new(*budget, deadline);
    let result = prepare(cx, cmp, inverted, &mut meter);
    allowance.spend(&meter.spent);
    *budget = budget.saturating_sub(&meter.spent);
    result
}

fn prepare(
    cx: &mut Context,
    cmp: Node,
    inverted: bool,
    meter: &mut Meter<'_>,
) -> Result<Option<u32>, Error> {
    let mut scan = Scan { cx, meter };
    let Some(pair) = scan.pair(cmp) else {
        return Ok(None);
    };
    // Per count, one extraction, one count and one resize. At most four
    // more constructors for the sum, clipping comparison, select and root.
    if meter.charge(Counter::PassWork, 13).is_err()
        || meter.charge(Counter::Rewrites, 1).is_err()
        || meter.deadline_now().is_err()
    {
        return Ok(None);
    }
    let left = meter.left_in(|b| b.new_nodes);
    let before = cx.counters().engine_nodes;
    let (result, refused) = cx.as_engine_limited(left, |cx| {
        let op = if (cmp.op == OpCode::Eq) != inverted {
            CmpOp::Eq
        } else {
            CmpOp::Ne
        };
        pair.emit(cx, op, cx.wid(cmp.a))
    });
    meter.spent.new_nodes += cx.counters().engine_nodes - before;
    if refused || matches!(result, Err(Error::ArenaFull { .. })) {
        return Ok(None);
    }
    result.map(Some)
}

struct Pair {
    one: Count,
    other: Count,
    sum: Option<(Count, Option<u32>)>,
}

impl Pair {
    fn emit(&self, cx: &mut Context, op: CmpOp, width: u16) -> Result<u32, Error> {
        let a = self.one.emit(cx, width)?;
        let mut b = self.other.emit(cx, width)?;
        if let Some((extra, bound)) = self.sum {
            let c = extra.emit(cx, width)?;
            b = cx.c_bin(BinOp::Add, b, c)?;
            if let Some(limit) = bound {
                let below = cx.c_cmp(CmpOp::Ult, b, limit)?;
                b = cx.c_select(below, b, limit)?;
            }
        }
        cx.c_cmp(op, a, b)
    }
}

#[derive(Clone, Copy, Debug)]
struct Count {
    op: UnOp,
    word: u32,
    lo: u16,
    len: u16,
}

impl Count {
    fn emit(self, cx: &mut Context, width: u16) -> Result<u32, Error> {
        let field = cx.c_extract(self.word, self.lo, self.len)?;
        let count = cx.c_un(self.op, field)?;
        if self.len > width {
            cx.c_extract(count, 0, width)
        } else {
            cx.c_zext(count, width)
        }
    }
}

/// A branch condition is true iff word[lo..hi] is nonzero (positive)
/// or zero (negative). All bit and rank intervals are half-open.
#[derive(Clone, Copy)]
struct Test {
    word: u32,
    lo: u16,
    hi: u16,
    positive: bool,
}

struct Scan<'a, 'd> {
    cx: &'a Context,
    meter: &'a mut Meter<'d>,
}

impl Scan<'_, '_> {
    fn read(&mut self, id: u32) -> Option<Node> {
        self.meter.charge(Counter::PassWork, 1).ok()?;
        Some(self.cx.node(id))
    }

    fn literal(&mut self, id: u32) -> Option<BitVec> {
        let n = self.read(id)?;
        if n.op != OpCode::Const {
            return None;
        }
        self.meter
            .charge(Counter::PassWork, u64::from(n.width.div_ceil(64)))
            .ok()?;
        self.cx.const_val(id)
    }

    fn with_constant(&mut self, n: Node) -> Option<(u32, BitVec)> {
        if self.read(n.b)?.op == OpCode::Const {
            Some((n.a, self.literal(n.b)?))
        } else {
            Some((n.b, self.literal(n.a)?))
        }
    }

    fn pair(&mut self, cmp: Node) -> Option<Pair> {
        self.meter.visit().ok()?;
        self.meter.charge(Counter::Candidates, 1).ok()?;
        let (a, b, sum) = if let Some((x, y, limit)) = self.sum(cmp.b) {
            (cmp.a, x, Some((y, limit)))
        } else if let Some((x, y, limit)) = self.sum(cmp.a) {
            (cmp.b, x, Some((y, limit)))
        } else {
            (cmp.a, cmp.b, None)
        };
        // At least one operand must actually be a scan. A Select used to
        // clip a sum of native counts is already handled by the word pass.
        if self.read(a)?.op != OpCode::Select && self.read(b)?.op != OpCode::Select {
            let (c, _) = sum?;
            if self.read(c)?.op != OpCode::Select {
                return None;
            }
        }
        Some(Pair {
            one: self.count(a)?,
            other: self.count(b)?,
            sum: match sum {
                Some((c, bound)) => Some((self.count(c)?, bound)),
                None => None,
            },
        })
    }

    /// Recognize x+y or min_u(x+y,k). The selected arms must be the
    /// compared values in order. Either arm may contain the sum.
    fn sum(&mut self, id: u32) -> Option<(u32, u32, Option<u32>)> {
        let n = self.read(id)?;
        if n.op == OpCode::Add {
            return Some((n.a, n.b, None));
        }
        if n.op != OpCode::Select {
            return None;
        }
        let cmp = self.read(n.a)?;
        if !matches!(cmp.op, OpCode::Ult | OpCode::Ule) || (n.b, n.c) != (cmp.a, cmp.b) {
            return None;
        }
        let (expr, bound) = if self.read(cmp.b)?.op == OpCode::Const {
            (cmp.a, cmp.b)
        } else if self.read(cmp.a)?.op == OpCode::Const {
            (cmp.b, cmp.a)
        } else {
            return None;
        };
        let add = self.read(expr)?;
        (add.op == OpCode::Add).then_some((add.a, add.b, Some(bound)))
    }

    fn first(&mut self, n: Node) -> Option<Test> {
        let first = self.test(n.a)?;
        let yes = if first.positive { n.b } else { n.c };
        if first.hi - first.lo == 1 && !self.literal(yes)?.is_zero() {
            return None;
        }
        Some(first)
    }

    fn count(&mut self, id: u32) -> Option<Count> {
        let n = self.read(id)?;
        let op = match n.op {
            OpCode::Ctz => UnOp::Ctz,
            OpCode::Clz => UnOp::Clz,
            OpCode::Select => {
                let first = self.first(n)?;
                let reverse = first.hi == self.read(first.word)?.width && first.lo != 0;
                return self
                    .scan(id, first, reverse)
                    .or_else(|| self.scan(id, first, !reverse));
            }
            _ => return None,
        };
        Some(Count {
            op,
            word: n.a,
            lo: 0,
            len: n.width,
        })
    }

    /// On entry to a branch the first set bit has rank in [a,b), so
    /// ranks below a are zero. A test of [start,cut) with start <= a is
    /// therefore equivalent to asking if the rank is below cut. Every
    /// closed leaf must be a singleton with that exact rank. The zero
    /// path determines the scanned length, so clipped scans keep their
    /// true window, even if it is narrower than the source.
    fn scan(&mut self, root: u32, first: Test, high_first: bool) -> Option<Count> {
        let anchor = if high_first { first.hi } else { first.lo };
        let capacity = if high_first {
            anchor
        } else {
            self.read(first.word)?.width - anchor
        };
        if capacity < MIN_BITS {
            return None;
        }
        let open = capacity + 1;
        let mut current = (root, 0, open);
        // Descend into the shorter side first. Each pending sibling
        // halves the remaining interval, initially at most MAX_BITS+1.
        let mut pending = [current; (Width::MAX_BITS + 1).ilog2() as usize + 1];
        let (mut depth, mut len) = (0, None);
        loop {
            let (id, a, b) = current;
            let n = self.read(id)?;
            match n.op {
                OpCode::Const => {
                    if self.literal(id)?.to_u64()? != u64::from(a) {
                        return None;
                    }
                    if b == open {
                        len = Some(a);
                    } else if b != a + 1 {
                        return None;
                    }
                    if depth == 0 {
                        break;
                    }
                    depth -= 1;
                    current = pending[depth];
                }
                OpCode::Select => {
                    let test = if id == root { first } else { self.test(n.a)? };
                    if test.word != first.word {
                        return None;
                    }
                    let (start, cut) = if high_first {
                        (anchor.checked_sub(test.hi)?, anchor.checked_sub(test.lo)?)
                    } else {
                        (test.lo.checked_sub(anchor)?, test.hi.checked_sub(anchor)?)
                    };
                    if start > a || cut <= a || cut >= b {
                        return None;
                    }
                    let (yes, no) = if test.positive {
                        (n.b, n.c)
                    } else {
                        (n.c, n.b)
                    };
                    let l = (yes, a, cut);
                    let r = (no, cut, b);
                    let (next, later) = if cut - a <= b - cut { (l, r) } else { (r, l) };
                    *pending.get_mut(depth)? = later;
                    depth += 1;
                    current = next;
                }
                _ => return None,
            }
        }
        // Every leaf, including the zero sentinel, was compared without
        // truncation. Thus the original result width can represent len.
        let len = len?;
        (len >= MIN_BITS).then_some(Count {
            op: if high_first { UnOp::Clz } else { UnOp::Ctz },
            word: first.word,
            lo: if high_first { anchor - len } else { anchor },
            len,
        })
    }
}

impl Scan<'_, '_> {
    /// Recover the polarity of a Boolean condition, including conditions
    /// that a producer has encoded through one-bit equality.
    fn test(&mut self, mut id: u32) -> Option<Test> {
        use OpCode::*;
        let mut positive = true;
        for _ in 0..MAX_PEEL {
            let n = self.read(id)?;
            match n.op {
                Not => {
                    id = n.a;
                    positive = !positive;
                }
                Eq | Ne => {
                    let (term, k) = self.with_constant(n)?;
                    if k.width().bits() == 1 {
                        id = term;
                        positive ^= (n.op == Eq) == k.is_zero();
                    } else if k.is_zero() {
                        return self.nonzero(term, positive ^ (n.op == Eq));
                    } else {
                        // Equality to the mask is an all-bits test. It
                        // means nonzero only for a single-bit mask.
                        let and = self.read(term)?;
                        if and.op != And {
                            return None;
                        }
                        let (word, mask) = self.with_constant(and)?;
                        let (lo, hi) = interval(&mask)?;
                        if mask != k || hi != lo + 1 {
                            return None;
                        }
                        return self.project(word, lo, hi, positive ^ (n.op == Ne));
                    }
                }
                Ult | Ule => {
                    let (term, k) = self.with_constant(n)?;
                    let nonzero = match (n.op, term == n.a, k.to_u64()?) {
                        (Ult, false, 0) | (Ule, false, 1) => true,
                        (Ult, true, 1) | (Ule, true, 0) => false,
                        _ => return None,
                    };
                    return self.nonzero(term, positive == nonzero);
                }
                Slt | Sle => {
                    // Signed comparisons can test a sign bit. They do
                    // not in general test nonzero (0 <s x misses x<0).
                    let (term, k) = self.with_constant(n)?;
                    let set = match (n.op, term == n.a) {
                        (Slt, true) if k.is_zero() => true,
                        (Sle, true) if k.is_ones() => true,
                        (Sle, false) if k.is_zero() => false,
                        (Slt, false) if k.is_ones() => false,
                        _ => return None,
                    };
                    let end = k.width().bits();
                    return self.project(term, end - 1, end, positive == set);
                }
                Extract => return self.project(id, 0, 1, positive),
                _ => return None,
            }
        }
        None
    }

    fn nonzero(&mut self, id: u32, positive: bool) -> Option<Test> {
        let n = self.read(id)?;
        if n.op == OpCode::And
            && let Some((word, mask)) = self.with_constant(n)
        {
            let (lo, hi) = interval(&mask)?;
            self.project(word, lo, hi, positive)
        } else {
            self.project(id, 0, n.width, positive)
        }
    }

    /// Map a nonzero test back to its source. Crossing sign fill is safe
    /// because the contiguous range also includes the genuine sign bit.
    /// Decline a range consisting only of fill.
    fn project(&mut self, mut word: u32, mut lo: u16, mut hi: u16, positive: bool) -> Option<Test> {
        use OpCode::*;
        for _ in 0..MAX_PEEL {
            let n = self.read(word)?;
            match n.op {
                Extract => {
                    lo += n.b as u16;
                    hi += n.b as u16;
                }
                Zext | Sext => {
                    hi = hi.min(self.read(n.a)?.width);
                    if lo >= hi {
                        return None;
                    }
                }
                Shl | LShr | AShr => {
                    if self.read(n.b)?.op != Const {
                        break;
                    }
                    let k = self.literal(n.b)?.to_u64()?;
                    if k >= u64::from(n.width) {
                        return None;
                    }
                    let k = k as u16;
                    if n.op == Shl {
                        hi = hi.checked_sub(k)?;
                        if hi == 0 {
                            return None;
                        }
                        lo = lo.saturating_sub(k);
                    } else {
                        lo += k;
                        hi = (hi + k).min(n.width);
                        if lo >= hi {
                            return None;
                        }
                    }
                }
                _ => break,
            }
            word = n.a;
        }
        (lo < hi && hi <= self.read(word)?.width).then_some(Test {
            word,
            lo,
            hi,
            positive,
        })
    }
}

/// A nonempty mask must contain one contiguous run, even across limbs.
fn interval(mask: &BitVec) -> Option<(u16, u16)> {
    let (mut lo, mut hi, mut ones) = (u16::MAX, 0, 0);
    for (i, &v) in mask.limbs().iter().enumerate() {
        if v != 0 {
            let start = 64 * i as u16;
            lo = lo.min(start + v.trailing_zeros() as u16);
            hi = start + 64 - v.leading_zeros() as u16;
            ones += v.count_ones() as u16;
        }
    }
    (ones != 0 && hi - lo == ones).then_some((lo, hi))
}

#[cfg(test)]
mod tests;
