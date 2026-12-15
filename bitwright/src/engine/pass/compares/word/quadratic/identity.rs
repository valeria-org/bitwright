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
    /// Compile the two sides over at most two common atoms. The final
    /// virtual XOR is interpreted as subtraction by `expand`.
    pub(crate) fn read(cx: &Context, a: u32, b: u32, meter: &mut Meter<'_>) -> Option<Self> {
        let w = cx.width_of(a);
        meter
            .charge(Counter::PassWork, residue::MAX_NODES as u64 + 1)
            .ok()?;
        let (ops, leaves) =
            residue::compile(cx, low_word(cx, a), Some(low_word(cx, b)), &[], &mut 0)?;
        if !(1..=2).contains(&leaves.len()) || leaves.iter().any(|&i| cx.wid(i) < w.bits()) {
            return None;
        }
        meter
            .charge(Counter::PassWork, (8 * ops.len() + 16) as u64)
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
        (odd(p[i]) && (0..6).all(|j| mul(p[j], q[i]) == mul(q[j], p[i]))).then_some(())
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
