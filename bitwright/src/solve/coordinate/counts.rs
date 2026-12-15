//! Try to disagree with a comparison of two lowered trailing counts.
//! The selector heads suggest coordinates, even if a rank, sentinel or
//! sum is wrong. They are never used as a proof of count semantics.

use super::{
    BinOp, BitVec, Context, Deadline, Error, Expr, OpCode, Repair, RepairResult, WordQuadratic,
    bv_shl, odd_inverse,
};

struct Cut {
    words: [u32; 2],
    bound: u32,
    narrow: bool,
    gap: bool,
}

/// Inspect just the first two conditions. Keep the three samples cheap.
fn head(cx: &Context, id: u32, width: u16) -> Option<(u32, bool)> {
    let n = cx.node(id);
    if n.op != OpCode::Select || !cx.const_val(n.b)?.is_zero() {
        return None;
    }
    let bit = cx.node(n.a);
    let tail = cx.node(n.c);
    if bit.op != OpCode::Extract
        || bit.b != 0
        || cx.wid(bit.a) != width
        || cx.meta[bit.a as usize].tree > 32
        || tail.op != OpCode::Select
    {
        return None;
    }
    let next = cx.node(tail.a);
    Some((bit.a, next.op == OpCode::Extract && next.b != 1))
}

fn cut(cx: &Context, p: u32, t: u32) -> Option<Cut> {
    use OpCode::*;
    let (a, b) = (cx.node(p), cx.node(t));
    if !matches!(a.op, Eq | Ne)
        || !matches!(b.op, Eq | Ne | Ule | Ult)
        || cx.meta[p as usize].ops & (1u128 << Mul as u8) == 0
        || !cx.is_const(a.b)
    {
        return None;
    }
    let (sum, k) = if cx.is_const(b.a) {
        (b.b, b.a)
    } else {
        (b.a, b.b)
    };
    let sum = cx.node(sum);
    let w = cx.wid(a.a);
    if sum.op != Add
        || sum.width < 3
        || w < 3
        || !cx.is_const(k)
        || !WordQuadratic::standalone(cx, a.a)
    {
        return None;
    }
    let bound = u32::try_from(cx.const_val(k)?.to_u64()?).ok()?;
    if bound > u32::from(w) {
        return None;
    }
    let (l, gap_l) = head(cx, sum.a, w)?;
    let (r, gap_r) = head(cx, sum.b, w)?;
    Some(Cut {
        words: [l, r],
        bound,
        narrow: sum.width <= (2 * w).ilog2() as u16,
        gap: gap_l || gap_r,
    })
}

impl Cut {
    fn points(
        &self,
        [(f, g), (a, d), (b, e)]: [(BitVec, BitVec); 3],
    ) -> Option<[(BitVec, BitVec); 2]> {
        let zero = BitVec::zero(f.width());
        let one = BitVec::one(f.width());
        let sub = |x, y| BitVec::bin_unchecked(BinOp::Sub, &x, &y);
        let mul = |x, y| BitVec::bin_unchecked(BinOp::Mul, &x, &y);
        let (a, b, d, e) = (sub(a, f), sub(b, f), sub(d, g), sub(e, g));
        // Sampled affine rows a*x+b*y+f and d*x+e*y+g. When the
        // determinant is odd we can set their values independently.
        Some(if let Some(inv) = odd_inverse(&sub(mul(a, e), mul(b, d))) {
            let solve = |l, r| {
                let (l, r) = (sub(l, f), sub(r, g));
                (
                    mul(inv, sub(mul(e, l), mul(b, r))),
                    mul(inv, sub(mul(a, r), mul(d, l))),
                )
            };
            // Two zero sentinels can wrap. Otherwise put one word at
            // the cut, or test a skipped low bit. A shift by W gives zero.
            let (lo, hi) = if self.narrow {
                (zero, zero)
            } else {
                (bv_shl(&one, if self.gap { 1 } else { self.bound }), one)
            };
            [solve(lo, hi), solve(hi, lo)]
        } else {
            // Dependent parities. Set one factor to zero with the
            // other variable fixed to a representative of each parity.
            let (u, v, t) = [(a, b, f), (d, e, g)]
                .into_iter()
                .find(|(u, v, _)| u.bit(0) == Some(true) || v.bit(0) == Some(true))?;
            let swap = u.bit(0) != Some(true);
            let (u, v) = if swap { (v, u) } else { (u, v) };
            let inv = odd_inverse(&u)?;
            let solve = |free| {
                let x = mul(inv, sub(sub(zero, t), mul(v, free)));
                if swap { (free, x) } else { (x, free) }
            };
            [solve(zero), solve(one)]
        })
    }
}

impl Repair {
    pub(super) fn by_count_words(
        &mut self,
        cx: &mut Context,
        es: &[Expr],
        failed: Expr,
        deadline: Option<Deadline<'_>>,
    ) -> Result<RepairResult, Error> {
        // Three samples, one inversion and at most two complete replays.
        // Keep enough steps for the two-coordinate trial on a miss.
        const STEPS: u32 = 6;
        let n = cx.node(failed.index());
        let Some(cut) = cut(cx, n.a, n.b).or_else(|| cut(cx, n.b, n.a)) else {
            return Ok(RepairResult::Miss);
        };
        let w = cx.width_of(cut.words[0]);
        if self.steps < STEPS + self.coordinate_steps() || !self.small_slice(cx, es, w) {
            return Ok(RepairResult::Miss);
        }
        self.steps -= STEPS;
        let expired = || deadline.is_some_and(|d| d.clock.now_ticks() >= d.at);
        if expired() {
            return Ok(RepairResult::Deadline);
        }
        let zero = BitVec::zero(w);
        let one = BitVec::one(w);
        let mut sample = |x, y| -> Result<_, Error> {
            self.model[0].1 = x;
            self.model[1].1 = y;
            let v = cx.eval_ids(&cut.words, self.model.as_slice())?;
            Ok((v[0], v[1]))
        };
        let samples = [sample(zero, zero)?, sample(one, zero)?, sample(zero, one)?];
        if expired() {
            return Ok(RepairResult::Deadline);
        }
        let points = cut.points(samples);
        // Even a singular system with no odd row must poll before
        // the repair can fall through to ordinary probes.
        if expired() {
            return Ok(RepairResult::Deadline);
        }
        let Some(points) = points else {
            return Ok(RepairResult::Miss);
        };
        for (i, (x, y)) in points.into_iter().enumerate() {
            if i == 1 && points[0] == points[1] {
                break;
            }
            self.model[0].1 = x;
            self.model[1].1 = y;
            let solved = self.fit_and_replay(cx, es)?;
            if expired() {
                return Ok(RepairResult::Deadline);
            }
            if solved {
                return Ok(RepairResult::Solved(std::mem::take(&mut self.model)));
            }
        }
        Ok(RepairResult::Miss)
    }
}
