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
        matches!(
            super::factor(self.form, &mut self.leaves)?,
            super::Factor::Empty
        )
        .then_some(())
    }

    /// Try the translated origin, or a single power-of-two step from it.
    /// Only actual symbols can be assigned. The caller must validate the
    /// entire model against the original assertions and declared bits.
    pub(crate) fn axis_model(
        cx: &Context,
        word: u32,
        literal: u32,
        meter: &mut Meter<'_>,
    ) -> Option<Vec<(u32, BitVec)>> {
        let width = cx.width_of(word);
        let mut q = Self::read(cx, word, literal, meter)?;
        if q.leaves
            .iter()
            .any(|&id| cx.node(id).op != OpCode::Sym || cx.width_of(id) != width)
        {
            return None;
        }
        meter.charge(Counter::PassWork, Self::FACTOR).ok()?;
        let (u, v, delta) = super::translate(&mut q.form, &mut q.leaves)?;
        let [a, b, c, _, e, _] = q.form;
        let zero = BitVec::zero(a.width());
        let (mut x, mut y, linear_y) = if odd(b) {
            (sub(zero, u), sub(zero, v), zero)
        } else {
            // At x = -v, moving y by h adds c*h² + (e-b*v)*h.
            (sub(zero, v), zero, sub(e, mul(b, v)))
        };
        if !delta.is_zero() {
            let k = trailing_zeros(&delta);
            if !k.is_multiple_of(2) {
                return None;
            }
            let target = sub(zero, delta);
            let h = bv_shl(&BitVec::one(a.width()), k / 2);
            if bv_shl(&a, k) == target {
                x = add(x, h);
            } else if q.leaves.len() == 2 && add(bv_shl(&c, k), mul(linear_y, h)) == target {
                y = add(y, h);
            } else {
                return None;
            }
        }
        q.leaves
            .into_iter()
            .zip([x, y])
            .map(|(id, value)| Some((id, value.zext(width).ok()?)))
            .collect()
    }

    /// Compile the two sides over at most two common atoms. The final
    /// virtual XOR is interpreted as subtraction by `expand`.
    pub(crate) fn read(cx: &Context, a: u32, b: u32, meter: &mut Meter<'_>) -> Option<Self> {
        let w = cx.width_of(a);
        meter.charge(Counter::PassWork, Self::READ).ok()?;
        let (ops, leaves) =
            residue::compile(cx, low_word(cx, a), Some(low_word(cx, b)), &[], &mut 0)?;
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
        let mut changed = [false; 6];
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
            if sub(left, right) != BitVec::smin(p[i].width()) {
                return None;
            }
            changed[j] = true;
        }
        if exact {
            return Some(());
        }
        // At the normalized precision m >= 2 the cross difference is
        // 2^(m-1)*D. Only the input parities affect D mod 2. Wherever
        // Q is even we require exact agreement. Else both forms are odd
        // because the pivot coefficients are odd and the top bit is even.
        parities(changed)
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
