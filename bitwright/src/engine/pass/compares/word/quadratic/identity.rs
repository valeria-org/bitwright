//! Validate a proposed description of a quadratic zero set. Read the
//! original operands before unrelated simplifications obscure the factors.
//! Neither success nor failure requires interning any expressions.

use super::{
    BitVec, Context, Counter, Form, OpCode, Width, add, bv_shl, evaluate, expand, low_word, mul,
    mul_inverse, normalize, odd, product, residue, sub, trailing_zeros,
};
use crate::engine::budget::Meter;

pub(crate) struct WordQuadratic {
    form: Form,
    leaves: Vec<u32>,
}

type Point = Vec<(u32, BitVec)>;

impl WordQuadratic {
    const READ: u64 = residue::MAX_NODES as u64 + 1;
    const PER_OP: u64 = 8;
    const NORMALIZE: u64 = 16;
    const FACTOR: u64 = 48;
    /// Even the smallest standalone comparison needs a leaf, a product,
    /// the literal peer and the virtual comparison at the end of the walk.
    pub(crate) const MIN_EMPTY_WORK: u64 =
        Self::READ + 4 * Self::PER_OP + Self::NORMALIZE + Self::FACTOR;
    pub(crate) const MAX_AXIS_WORK: u64 =
        Self::READ + residue::MAX_NODES as u64 * Self::PER_OP + Self::NORMALIZE + Self::FACTOR;

    /// Limit speculative factoring to small arithmetic expressions
    /// opposite a literal. The reader still checks the degree and widths.
    pub(crate) fn standalone(cx: &Context, word: u32) -> bool {
        use super::super::bit;
        use OpCode::*;
        let word = low_word(cx, word);
        let meta = cx.meta[word as usize];
        let arithmetic =
            bit(Sym) | bit(Const) | bit(Add) | bit(Sub) | bit(Neg) | bit(Not) | bit(Mul) | bit(Shl);
        if meta.ops & !arithmetic != 0 || meta.height >= residue::MAX_NODES as u32 {
            return false;
        }
        let n = cx.node(word);
        meta.ops & (bit(Add) | bit(Sub)) != 0
            || n.op == Mul && !cx.is_const(n.a) && !cx.is_const(n.b)
    }

    /// Share the comparison pass's empty-set proof. A declined
    /// factorization or a root description says nothing about feasibility
    /// when the two atoms are correlated.
    pub(crate) fn empty(mut self, meter: &mut Meter<'_>) -> Option<()> {
        meter.charge(Counter::PassWork, Self::FACTOR).ok()?;
        if super::always_odd(&self.form) {
            return Some(());
        }
        matches!(
            super::factor(self.form, &mut self.leaves)?,
            super::Factor::Empty
        )
        .then_some(())
    }

    /// Try the translated origin, or a single power-of-two step from it.
    /// Only actual symbols can be assigned. The caller must validate the
    /// entire model against the original assertions and declared bits.
    pub(crate) fn axis_models(
        cx: &Context,
        word: u32,
        literal: u32,
        scope: &[crate::Expr],
        meter: &mut Meter<'_>,
    ) -> Option<[Option<Point>; 2]> {
        let width = cx.width_of(word);
        let q = Self::read(cx, word, literal, meter)?;
        if q.leaves
            .iter()
            .any(|&id| cx.node(id).op != OpCode::Sym || cx.width_of(id) != width)
        {
            return None;
        }
        meter.charge(Counter::PassWork, Self::FACTOR).ok()?;
        // A linked root can pick the wrong lift for a declaration or a
        // third assertion. Preserve the ordinary point and its replay.
        // A second point pays for the scan, substitution, normalization
        // and pivot, all within the original model construction cap.
        let extra = scope.len() as u64 + 16 + Self::NORMALIZE + Self::FACTOR;
        let linked =
            if scope.len() > 1 && q.leaves.len() == 2 && meter.left_in(|b| b.pass_work) >= extra {
                meter.charge(Counter::PassWork, extra).ok()?;
                q.linked(cx, scope)
            } else {
                None
            };
        Some([q.axis_point(width), linked])
    }

    fn axis_point(mut self, width: Width) -> Option<Point> {
        let [a, b, c, d, e, f] = self.form;
        let (x, y) = if odd(b) {
            // The translated homogeneous form has no linear terms.
            let (u, v, delta) = super::translate(&mut self.form, &mut self.leaves)?;
            let target = sub(BitVec::zero(a.width()), delta);
            let (dx, dy) = Self::step(target, a, |k| Some((bv_shl(&c, k), bv_shl(&b, k))))?;
            (sub(dx, u), sub(dy, v))
        } else {
            let pair = self.leaves.len() == 2;
            // Preserve the first successful pivot. The other translation
            // can expose a root even when the first one cannot.
            Self::pivot(self.form, pair)
                .or_else(|| {
                    if !pair || (odd(a) && d.is_zero() && e.is_zero()) {
                        return None;
                    }
                    Self::pivot([c, b, a, e, d, f], pair).map(|(y, x)| (x, y))
                })
                .or_else(|| Self::centered(self.form))?
        };
        self.leaves
            .into_iter()
            .zip([x, y])
            .map(|(id, value)| Some((id, value.zext(width).ok()?)))
            .collect()
    }

    /// At x = -v, 2*a*v = d. Write r = d/2. Then a*v = r
    /// modulo 2^(W-1), so (a*v)² = r² and b*a*v = b*r in full.
    /// Test the equation scaled by a. Only a hit needs the inverse.
    fn pivot([a, b, c, d, e, f]: Form, pair: bool) -> Option<(BitVec, BitVec)> {
        if !odd(a) || odd(d) {
            return None;
        }
        let r = super::bv_lshr(&d, 1);
        let target = sub(mul(r, r), mul(a, f));
        let (dx, dy) = Self::step(target, mul(a, a), |k| {
            if !pair {
                return None;
            }
            let linear = sub(mul(a, e), mul(b, r));
            let y = add(bv_shl(&mul(a, c), k), bv_shl(&linear, k / 2));
            Some((y, bv_shl(&mul(a, b), k)))
        })?;
        let (_, v) = super::square_shift(a, d)?;
        Some((sub(dx, v), dy))
    }

    /// The caller still has the original assertions before equation
    /// elimination. Use one direct link y = ±x + t on these two symbols.
    fn linked(&self, cx: &Context, scope: &[crate::Expr]) -> Option<Point> {
        use OpCode::{Add, Eq, Neg, Sub};
        let &[first, second] = self.leaves.as_slice() else {
            return None;
        };
        let width = cx.width_of(first);
        let zero = BitVec::zero(width);
        let (x, y, negative, offset) = scope.iter().find_map(|root| {
            let n = cx.node(root.index());
            if n.op != Eq {
                return None;
            }
            let (y, rhs) = if n.a == first || n.a == second {
                (n.a, n.b)
            } else {
                (n.b, n.a)
            };
            let x = if y == first {
                second
            } else if y == second {
                first
            } else {
                return None;
            };
            let r = cx.node(rhs);
            let (negative, offset) = match r.op {
                _ if rhs == x => (false, zero),
                Neg if r.a == x => (true, zero),
                Add if r.a == x => (false, cx.const_val(r.b)?),
                Add if r.b == x => (false, cx.const_val(r.a)?),
                Sub if r.a == x => (false, sub(zero, cx.const_val(r.b)?)),
                Sub if r.b == x => (true, cx.const_val(r.a)?),
                _ => return None,
            };
            Some((x, y, negative, offset))
        })?;

        let [mut a, b, mut c, mut d, mut e, f] = self.form;
        if x != first {
            std::mem::swap(&mut a, &mut c);
            std::mem::swap(&mut d, &mut e);
        }
        let t = offset.trunc(a.width()).ok()?;
        let z = BitVec::zero(a.width());
        let signed = |v| if negative { sub(z, v) } else { v };
        let ct = mul(c, t);
        let square = add(add(a, c), signed(b));
        let linear = add(add(d, mul(b, t)), signed(add(e, add(ct, ct))));
        let constant = add(f, mul(t, add(e, ct)));
        // Substitution can introduce a further common power of two.
        let one = normalize([square, z, z, linear, z, constant])?;
        let (v, _) = Self::pivot(one, false)?;
        // The pivot requires an even linear coefficient. At precision
        // m >= 2, toggling bit m-1 changes neither v² nor linear*v.
        // Keep the low representative before lifting to the original
        // width. The partner then uses the full offset and fixed bits.
        let low = Width::new(v.width().bits() - 1).ok()?;
        let v = v.trunc(low).ok()?.zext(width).ok()?;
        let v = cx.declared_at(x).map_or(v, |known| known.fit(&v));
        let partner = if negative {
            sub(offset, v)
        } else {
            add(offset, v)
        };
        Some(vec![(x, v), (y, partner)])
    }

    /// Try h on either axis before the diagonals (±h,h). For h² = 2^k,
    /// `other` supplies the y increment and the signed cross increment.
    fn step(
        target: BitVec,
        xx: BitVec,
        other: impl FnOnce(u32) -> Option<(BitVec, BitVec)>,
    ) -> Option<(BitVec, BitVec)> {
        let zero = BitVec::zero(target.width());
        if target.is_zero() {
            return Some((zero, zero));
        }
        let k = trailing_zeros(&target);
        if !k.is_multiple_of(2) {
            return None;
        }
        let h = bv_shl(&BitVec::one(target.width()), k / 2);
        let x = bv_shl(&xx, k);
        if x == target {
            return Some((h, zero));
        }
        let (y, cross) = other(k)?;
        if y == target {
            return Some((zero, h));
        }
        let sum = add(x, y);
        if add(sum, cross) == target {
            Some((h, h))
        } else {
            (sub(sum, cross) == target).then(|| (sub(zero, h), h))
        }
    }

    /// Last trial after both partial translations missed. For b = 2*s,
    /// d = 2*r and e = 2*t, the form has symmetric matrix (a,s; s,c).
    /// Its determinant chooses the construction. Invert only on a hit.
    fn centered([a, b, c, d, e, f]: Form) -> Option<(BitVec, BitVec)> {
        if !odd(a) || !odd(c) || odd(d) || odd(e) {
            return None;
        }
        let [r, s, t] = [d, b, e].map(|v| super::bv_lshr(&v, 1));
        let det = sub(mul(a, c), mul(s, s));
        let zero = BitVec::zero(a.width());
        if det.is_zero() {
            // a*F = (a*x + s*y + r)^2 + (a*e - b*r)*y + a*f - r².
            // Set the square to zero and solve the linear congruence.
            // The linear coefficient is even. If this target is odd,
            // only the other pivot can work.
            let swap = odd(r) != odd(f);
            let (a, r, e) = if swap { (c, t, d) } else { (a, r, e) };
            let linear = sub(mul(a, e), mul(b, r));
            let target = sub(mul(r, r), mul(a, f));
            let k = trailing_zeros(&linear);
            if linear.is_zero() || trailing_zeros(&target) < k {
                return None;
            }
            // One inversion supplies both odd reciprocals.
            let unit = super::bv_lshr(&linear, k);
            let inv = mul_inverse(&mul(a, unit))?;
            let y = mul(mul(a, inv), super::bv_lshr(&target, k));
            let x = mul(mul(unit, inv), sub(zero, add(r, mul(s, y))));
            return Some(if swap { (y, x) } else { (x, y) });
        }
        // Both diagonal coefficients are even, so an odd target misses.
        if !odd(det) || (odd(r) ^ odd(t) ^ odd(f)) {
            return None;
        }
        // (u,v)/det is the exact shift. Keep the target and the two
        // diagonal increments scaled by det until a step is selected.
        let u = sub(mul(c, r), mul(s, t));
        let v = sub(mul(a, t), mul(s, r));
        let target = sub(add(mul(r, u), mul(t, v)), mul(det, f));
        let diagonal = |coefficient| {
            let scaled = mul(det, coefficient);
            let k = trailing_zeros(&target).checked_sub(trailing_zeros(&scaled))?;
            (k.is_multiple_of(2) && bv_shl(&scaled, k) == target)
                .then(|| bv_shl(&BitVec::one(a.width()), k / 2))
        };
        let sum = add(a, c);
        let (dx, dy) = if target.is_zero() {
            (zero, zero)
        } else if let Some(h) = diagonal(add(sum, b)) {
            (h, h)
        } else {
            let h = diagonal(sub(sum, b))?;
            (sub(zero, h), h)
        };
        let inv = mul_inverse(&det)?;
        Some((sub(dx, mul(u, inv)), sub(dy, mul(v, inv))))
    }

    /// Return the source, mask and aligned literal of a single observed
    /// field [lo, hi). Use precision hi so only the low gap needs care.
    pub(crate) fn observation(
        cx: &Context,
        word: u32,
        literal: u32,
    ) -> Option<(u32, BitVec, BitVec)> {
        use crate::facts::known::{bv_and, leading_zeros};
        let n = cx.node(word);
        match n.op {
            OpCode::Extract if matches!(n.b, 1 | 2) => {
                let w = Width::new(n.width + n.b as u16).ok()?;
                let target = cx.const_val(literal)?.zext(w).ok()?;
                Some((n.a, bv_shl(&BitVec::ones(w), n.b), bv_shl(&target, n.b)))
            }
            OpCode::And => {
                let (src, m) = if cx.is_const(n.a) {
                    (n.b, n.a)
                } else {
                    (n.a, n.b)
                };
                let mask = cx.const_val(m)?;
                let lo = trailing_zeros(&mask);
                if !matches!(lo, 1 | 2) {
                    return None;
                }
                let hi = Width::new(n.width - leading_zeros(&mask) as u16).ok()?;
                let field = mask.trunc(hi).ok()?;
                let value = cx.const_val(literal)?;
                if field != bv_shl(&BitVec::ones(hi), lo) || bv_and(&value, &mask) != value {
                    return None;
                }
                Some((src, field, value.trunc(hi).ok()?))
            }
            _ => None,
        }
    }

    /// The observed field is a filter on the result, never an arithmetic
    /// operand. Evaluate the polynomial through the field's high endpoint.
    pub(crate) fn field_model(
        cx: &Context,
        word: u32,
        mask: BitVec,
        target: BitVec,
        meter: &mut Meter<'_>,
    ) -> Option<Vec<(u32, BitVec)>> {
        use crate::facts::known::bv_and;
        let w = mask.width();
        let width = cx.width_of(word);
        let mut q = Self::read_at(cx, word, None, w, meter)?;
        let [a, b, c, ..] = q.form;
        if a.width() != w
            || !odd(a)
            || !odd(b)
            || !odd(c)
            || q.leaves.len() != 2
            || q.leaves
                .iter()
                .any(|&id| cx.node(id).op != OpCode::Sym || cx.width_of(id) != width)
        {
            return None;
        }
        meter.charge(Counter::PassWork, Self::FACTOR).ok()?;
        let (u, v, delta) = super::translate(&mut q.form, &mut q.leaves)?;
        // Every power-of-two step larger than one changes the value by
        // a multiple of four. The hidden one or two low bits stay equal
        // to delta's, giving exactly one possible increment at width w.
        let aligned = sub(target, bv_and(&delta, &mask));
        let (dx, dy) =
            Self::step(aligned, a, |k| Some((bv_shl(&c, k), bv_shl(&b, k)))).or_else(|| {
                // A unit step can carry across the gap. Test it directly.
                let zero = BitVec::zero(w);
                let one = BitVec::one(w);
                let fits = |inc| bv_and(&add(delta, inc), &mask) == target;
                if fits(a) {
                    Some((one, zero))
                } else if fits(c) {
                    Some((zero, one))
                } else if fits(add(add(a, c), b)) {
                    Some((one, one))
                } else {
                    fits(sub(add(a, c), b)).then(|| (sub(zero, one), one))
                }
            })?;
        Some(vec![
            (q.leaves[0], sub(dx, u).zext(width).ok()?),
            (q.leaves[1], sub(dy, v).zext(width).ok()?),
        ])
    }

    /// Compile the two sides over at most two common atoms. The final
    /// virtual XOR is interpreted as subtraction by `expand`.
    pub(crate) fn read(cx: &Context, a: u32, b: u32, meter: &mut Meter<'_>) -> Option<Self> {
        Self::read_at(cx, a, Some(b), cx.width_of(a), meter)
    }

    fn read_at(
        cx: &Context,
        a: u32,
        b: Option<u32>,
        w: Width,
        meter: &mut Meter<'_>,
    ) -> Option<Self> {
        meter.charge(Counter::PassWork, Self::READ).ok()?;
        let (ops, leaves) = residue::compile(
            cx,
            low_word(cx, a),
            b.map(|id| low_word(cx, id)),
            &[],
            &mut 0,
        )?;
        if !(1..=2).contains(&leaves.len()) || leaves.iter().any(|&i| cx.wid(i) < w.bits()) {
            return None;
        }
        meter
            .charge(
                Counter::PassWork,
                Self::PER_OP * ops.len() as u64 + Self::NORMALIZE,
            )
            .ok()?;
        let form = normalize(expand(cx, &ops, w)?)?;
        form[..3]
            .iter()
            .any(|v| !v.is_zero())
            .then_some(Self { form, leaves })
    }

    pub(crate) fn precision(&self) -> u16 {
        self.form[0].width().bits()
    }

    /// Flatten a short affine expression in the *same* atoms. Repeat
    /// visits on shared paths count against the same traversal cap.
    fn linear(
        &self,
        cx: &Context,
        a: u32,
        b: Option<u32>,
        w: Width,
        meter: &mut Meter<'_>,
    ) -> Option<Form> {
        use OpCode::*;
        let zero = BitVec::zero(w);
        let mut out = [zero; 6];
        let mut stack = vec![(a, BitVec::one(w))];
        if let Some(b) = b {
            stack.push((b, sub(zero, BitVec::one(w))));
        }
        for _ in 0..residue::MAX_NODES {
            let Some((id, k)) = stack.pop() else { break };
            meter.charge(Counter::PassWork, 4).ok()?;
            let n = cx.node(id);
            if n.width < w.bits() {
                return None;
            }
            if let Some(i) = self.leaves.iter().position(|&x| x == id) {
                out[i + 3] = add(out[i + 3], k);
                continue;
            }
            match n.op {
                Const => out[5] = add(out[5], mul(k, cx.const_val(id)?.trunc(w).ok()?)),
                Extract if n.b == 0 => stack.push((n.a, k)),
                Add | Sub => {
                    stack.push((n.a, k));
                    stack.push((n.b, if n.op == Add { k } else { sub(zero, k) }));
                }
                Neg | Not => {
                    stack.push((n.a, sub(zero, k)));
                    if n.op == Not {
                        out[5] = sub(out[5], k);
                    }
                }
                Mul => {
                    let (x, c) = if cx.is_const(n.a) {
                        (n.b, n.a)
                    } else {
                        (n.a, n.b)
                    };
                    stack.push((x, mul(k, cx.const_val(c)?.trunc(w).ok()?)));
                }
                Shl => {
                    let s = cx.const_val(n.b)?.to_u64()?.min(u64::from(w.bits()));
                    stack.push((n.a, bv_shl(&k, s as u32)));
                }
                _ => return None,
            }
        }
        stack.is_empty().then_some(out)
    }

    /// For an unwrapped sum of full trailing-zero counts, sum >= k
    /// means A*B == 0 mod 2^k, and sum == k-1 means A*B == 2^(k-1).
    /// Both statements include the zero sentinels when k <= word width.
    pub(crate) fn counts(
        &self,
        cx: &Context,
        words: (u32, u32),
        k: Width,
        top: bool,
        meter: &mut Meter<'_>,
    ) -> Option<()> {
        let a = self.linear(cx, words.0, None, k, meter)?;
        let b = self.linear(cx, words.1, None, k, meter)?;
        meter.charge(Counter::PassWork, 48).ok()?;
        let mut q = product(a, b)?;
        if top {
            q[5] = sub(q[5], bv_shl(&BitVec::one(k), u32::from(k.bits() - 1)));
        }
        let q = normalize(q)?;
        let p = self.form;
        if p[0].width() != q[0].width() {
            return None;
        }
        // Check proportionality by an odd unit without computing its
        // inverse. An even pivot could silently discard the top bit.
        let i = q.iter().position(|v| odd(*v))?;
        if !odd(p[i]) {
            return None;
        }
        let mut exact = true;
        let mut changed = [0; 6];
        for j in 0..6 {
            let left = mul(p[j], q[i]);
            let right = mul(q[j], p[i]);
            if left == right {
                continue;
            }
            if exact {
                // At most six differences and two four-entry parity tables.
                meter.charge(Counter::PassWork, 24).ok()?;
                exact = false;
            }
            // Record the difference in units of 2^(m-2), rejecting
            // every lower bit before spending work on a residue table.
            let delta = sub(left, right);
            changed[j] = if delta == BitVec::smin(delta.width()) {
                2
            } else if trailing_zeros(&delta) + 2 == u32::from(self.precision()) {
                1 + 2 * u16::from(delta.msb())
            } else {
                return None;
            };
        }
        if exact {
            return Some(());
        }
        if changed.iter().any(|v| v & 1 != 0) {
            // At most sixteen residue pairs, with two gradients per pair.
            meter.charge(Counter::PassWork, 64).ok()?;
            let low = |v: &BitVec| (v.limbs()[0] & 15) as u16;
            return two_high_bits(
                p.each_ref().map(low),
                q.each_ref().map(low),
                changed,
                u32::from(self.precision()),
            )
            .then_some(());
        }
        // At the normalized precision m >= 2 the cross difference is
        // 2^(m-1)*D. Only the input parities affect D mod 2. Wherever
        // Q is even we require exact agreement. Else both forms are odd
        // because the pivot coefficients are odd and the top bit is even.
        parities(changed.map(|v| v != 0))
            .into_iter()
            .zip(parities(q.map(odd)))
            .all(|(flip, nonzero)| !flip || nonzero)
            .then_some(())
    }

    /// One low equality or the union of two of the same precision.
    pub(crate) fn roots(
        &self,
        cx: &Context,
        one: u32,
        other: Option<u32>,
        meter: &mut Meter<'_>,
    ) -> Option<()> {
        let n = cx.node(one);
        let w = cx.width_of(n.a);
        let p = w.bits();
        let m = self.precision();
        let admissible = match other {
            Some(_) => m / 2 < p && p <= m,
            None => p == m.div_ceil(2),
        };
        if !admissible {
            return None;
        }
        let l = self.linear(cx, n.a, Some(n.b), w, meter)?;
        let r = if let Some(id) = other {
            let n = cx.node(id);
            if cx.width_of(n.a) != w {
                return None;
            }
            Some(self.linear(cx, n.a, Some(n.b), w, meter)?)
        } else {
            None
        };
        meter
            .charge(Counter::PassWork, if r.is_some() { 160 } else { 80 })
            .ok()?;
        // Use the same axis for both roots.
        let mut f = self.form;
        let swap = !odd(f[0]) || !odd(l[3]) || r.is_some_and(|v| !odd(v[3]));
        if swap {
            f.swap(0, 2);
            f.swap(3, 4);
        }
        if !odd(f[0]) {
            return None;
        }
        let (s, t) = root(f, l, swap)?;
        if let Some(r) = r {
            let (u, v) = root(f, r, swap)?;
            let k = u32::from(m - p);
            // L-R has exact order k at every y. Subtract the root
            // equations and cancel L-R: D(L)=a*(L-R) mod 2^p, so
            // both derivatives have order k<p. In F(L+z)=z*(a*z+D)
            // order(z)<k cannot work, and order(z)>k works iff >=p.
            // At equality switch roots; the other distance has order >k.
            (trailing_zeros(&sub(t, v)) == k && trailing_zeros(&sub(s, u)) > k).then_some(())
        } else {
            // With a odd and D(L)=0 mod 2^p, order(z)<p gives
            // order(F)=2*order(z)<m. Order(z)>=p gives zero.
            let [a, b, _, d, _, _] = f;
            let aa = add(a, a);
            (trailing_zeros(&add(mul(aa, t), d)) >= u32::from(p)
                && trailing_zeros(&add(mul(aa, s), b)) >= u32::from(p))
            .then_some(())
        }
    }
}

/// Values modulo two at (0,0), (1,0), (0,1), (1,1). A bit is its own square.
fn parities([xx, xy, yy, x, y, c]: [bool; 6]) -> [bool; 4] {
    let a = xx ^ x;
    let b = yy ^ y;
    [c, a ^ c, b ^ c, a ^ b ^ xy ^ c]
}

/// The cross difference is 2^(m-2)*D. On each pair of residues mod 4,
/// D mod 4 is fixed. Either the difference vanishes on the whole class
/// or we must exclude zero for both forms. Only their low four bits are
/// needed. With coefficients <= 15 and inputs <= 3 the value fits in u16.
fn two_high_bits(p: [u16; 6], q: [u16; 6], delta: [u16; 6], bits: u32) -> bool {
    let value = |[a, b, c, d, e, f]: [u16; 6], x: u16, y: u16| {
        (a * x + b * y + d) * x + (c * y + e) * y + f
    };
    let nonzero = |form: [u16; 6], x, y| {
        let v = value(form, x, y);
        if v & 3 != 0 {
            return true;
        }
        // F(z+4h) = F(z) + 4*grad(F)(z)·h mod 16. Even partials
        // fix another bit or two, capped by the normalized precision.
        let [a, b, c, d, e, _] = form;
        let dx = 2 * a * x + b * y + d;
        let dy = b * x + 2 * c * y + e;
        let fixed = (2 + (dx | dy).trailing_zeros()).min(4).min(bits);
        v.trailing_zeros() < fixed
    };
    for x in 0..4 {
        for y in 0..4 {
            if value(delta, x, y) & 3 != 0 && !(nonzero(p, x, y) && nonzero(q, x, y)) {
                return false;
            }
        }
    }
    true
}

/// Solve the affine equality for x modulo 2^p, choose arbitrary lifts
/// of the slope and intercept, and verify F(s*y+t,y) identically zero
/// modulo 2^m. A*y^2+B*y vanishes iff 2*A=A+B=0 since y*(y-1) is even.
fn root(f: Form, mut line: Form, swap: bool) -> Option<(BitVec, BitVec)> {
    if swap {
        line.swap(3, 4);
    }
    let [a, b, c, d, e, h] = f;
    let inv = mul_inverse(&line[3])?;
    let scale = sub(BitVec::zero(inv.width()), inv);
    let s = mul(line[4], scale).zext(a.width()).ok()?;
    let t = mul(line[5], scale).zext(a.width()).ok()?;
    let quad = evaluate(a, b, c, s);
    let linear = add(mul(s, add(mul(add(a, a), t), d)), add(mul(b, t), e));
    (evaluate(a, d, h, t).is_zero() && add(quad, quad).is_zero() && add(quad, linear).is_zero())
        .then_some((s, t))
}
