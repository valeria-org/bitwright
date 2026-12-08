//! Quotient-by-constant recovery: `k + a * (x /u d) + b * x`, certified exact via
//! `prove::Config::divisions = true`.

use crate::BitVec;
use crate::error::Error;
use crate::expr::{Context, Expr};

use super::probe::{Probe, mask, mix, resize_expr};

const QUOTIENT_POINTS: u64 = 512;

/// Fitted unsigned quotient form `k + a * (x /u d) + b * x (mod 2^w)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Quotient {
    pub k: u64,
    pub a: u64,
    pub d: u64,
    pub b: u64,
}

impl Quotient {
    #[inline]
    pub fn at(self, x: u64, m: u64) -> u64 {
        self.k
            .wrapping_add(self.a.wrapping_mul(x / self.d))
            .wrapping_add(self.b.wrapping_mul(x))
            & m
    }
}

/// Sample-only fitting of `k + a * (x /u d) + b * x (mod 2^out_bits)` over `x ∈ [0, 2^in_bits)`.
pub(crate) fn fit_fn(
    in_bits: u32,
    out_bits: u32,
    check_points: usize,
    mut eval: impl FnMut(u64) -> Option<u64>,
) -> Option<(Quotient, usize)> {
    if !(2..=64).contains(&in_bits) || !(1..=64).contains(&out_bits) {
        return None;
    }
    let in_m = mask(in_bits);
    let m = mask(out_bits);
    let mut g = |x: u64| eval(x & in_m).map(|v| v & m);

    let k0 = g(0)?;
    let b = g(1)?.wrapping_sub(k0) & m;
    let is_off = |g: &mut dyn FnMut(u64) -> Option<u64>, x: u64| {
        g(x).map(|v| v != (k0.wrapping_add(b.wrapping_mul(x)) & m))
    };

    if !is_off(&mut g, in_m)? {
        return None;
    }

    let (mut lo, mut hi) = (1u64, in_m);
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if is_off(&mut g, mid)? {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    let d = hi;
    if d < 2 {
        return None;
    }
    let a = g(d)?.wrapping_sub(k0.wrapping_add(b.wrapping_mul(d))) & m;
    if a == 0 {
        return None;
    }
    let form = Quotient { k: k0, a, d, b };

    let total_rand = (check_points as u64).max(32) + QUOTIENT_POINTS;
    let mut points: Vec<u64> = (0..total_rand).map(|p| mix(p, 0x9d) & in_m).collect();
    for e in 1..in_bits {
        let edge = 1u64 << e;
        let q = (edge / d) * d;
        points.extend([
            edge.wrapping_sub(1),
            edge,
            q.wrapping_sub(1),
            q,
            q.wrapping_add(d).wrapping_sub(1),
            q.wrapping_add(d),
        ]);
    }
    let checked = points.len();
    for x in points {
        let xv = x & in_m;
        if g(xv)? != form.at(xv, m) {
            return None;
        }
    }
    Some((form, checked))
}

/// Attempt to fit `k + a * (x /u d) + b * x` on a 1-input `probe`.
pub(crate) fn fit_probe(
    cx: &mut Context,
    probe: &mut Probe,
    check_points: usize,
) -> Option<(Quotient, usize)> {
    if probe.n_inputs() != 1 || !probe.zero_is_legal() {
        return None;
    }
    let iv = &probe.inputs[0];
    if iv.width.bits() > 64 || iv.free_mask != mask(iv.in_bits) {
        return None;
    }
    let in_bits = iv.in_bits;
    let out_bits = probe.root_bits;
    fit_fn(in_bits, out_bits, check_points, |x| probe.eval(cx, &[x]))
}

/// Lower `k + a * (x /u d) + b * x` cleanly at `probe.root_width`.
pub(crate) fn lower(cx: &mut Context, probe: &Probe, q: Quotient) -> Result<Expr, Error> {
    let w = probe.root_width;
    let m = probe.root_mask;
    let iv = &probe.inputs[0];
    let iw = iv.width;

    // Perform division at `iw` so `(x:iw /u d)` matches `x / d` for `x < 2^iw` without losing high
    // bits when `w < iw` or mis-scaling when `w > iw`.
    let kd = cx.constant(&BitVec::wrapping_from_u64(iw, q.d))?;
    let div_raw = cx.udiv(iv.expr, kd)?;
    let mut acc = resize_expr(cx, div_raw, w)?;
    let x_out = resize_expr(cx, iv.expr, w)?;

    if (q.a & m) != 1 {
        let ka = cx.constant(&BitVec::wrapping_from_u64(w, q.a & m))?;
        acc = cx.mul(acc, ka)?;
    }
    if (q.b & m) != 0 {
        let scaled = if (q.b & m) == 1 {
            x_out
        } else {
            let kb = cx.constant(&BitVec::wrapping_from_u64(w, q.b & m))?;
            cx.mul(x_out, kb)?
        };
        acc = cx.add(acc, scaled)?;
    }
    if (q.k & m) != 0 {
        let neg = probe.root_bits > 1 && (q.k & m) > (m >> 1);
        if neg {
            let kk = cx.constant(&BitVec::wrapping_from_u64(w, q.k.wrapping_neg() & m))?;
            acc = cx.sub(acc, kk)?;
        } else {
            let kk = cx.constant(&BitVec::wrapping_from_u64(w, q.k & m))?;
            acc = cx.add(acc, kk)?;
        }
    }
    Ok(acc)
}
