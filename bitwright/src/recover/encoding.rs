//! Simultaneous 4-constant Hensel bit-lift for `((x ^ k1) * a + b) ^ k2` encodings.

use crate::BitVec;
use crate::error::Error;
use crate::expr::{Context, Expr};

use super::probe::{Probe, mask, mix, resize_expr};

/// Encoded word template: `((x ^ k1) * a + b) ^ k2 (mod 2^w)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Encoding {
    pub k1: u64,
    pub a: u64,
    pub b: u64,
    pub k2: u64,
}

impl Encoding {
    #[inline]
    pub fn at(self, x: u64) -> u64 {
        ((x ^ self.k1).wrapping_mul(self.a).wrapping_add(self.b)) ^ self.k2
    }

    fn ops(self) -> usize {
        usize::from(self.k1 != 0)
            + usize::from(self.a != 1)
            + usize::from(self.b != 0)
            + usize::from(self.k2 != 0)
    }
}

/// Bit-by-bit Hensel lift of `((x ^ k1) * a + b) ^ k2` agreeing with all `(x, y)` samples mod
/// `2^bits`, keeping at most `beam_width` partial solutions per bit position.
pub(crate) fn lift(samples: &[(u64, u64)], bits: u32, beam_width: usize) -> Option<Encoding> {
    if !(2..=64).contains(&bits) || samples.is_empty() || beam_width == 0 {
        return None;
    }
    let mut found = vec![Encoding {
        k1: 0,
        a: 0,
        b: 0,
        k2: 0,
    }];
    for j in 0..bits {
        let low = mask(j + 1);
        let mut next = Vec::new();
        for e in &found {
            for pick in 0..16u64 {
                let t = Encoding {
                    k1: e.k1 | ((pick & 1) << j),
                    a: e.a | (((pick >> 1) & 1) << j),
                    b: e.b | (((pick >> 2) & 1) << j),
                    k2: e.k2 | (((pick >> 3) & 1) << j),
                };
                if samples.iter().all(|&(x, y)| ((t.at(x) ^ y) & low) == 0) {
                    next.push(t);
                    if next.len() >= beam_width {
                        break;
                    }
                }
            }
            if next.len() >= beam_width {
                break;
            }
        }
        if next.is_empty() {
            return None;
        }
        found = next;
    }
    let m = mask(bits);
    let plain = |e: &Encoding| {
        (
            e.ops(),
            (e.a & m) > (m >> 1),
            (e.k1 | e.b | e.k2).count_ones(),
        )
    };
    found.into_iter().min_by_key(plain)
}

/// Attempt to recover `((x_i ^ k1) * a + b) ^ k2` over any single active input `i` of `probe`.
pub(crate) fn fit_probe(
    cx: &mut Context,
    probe: &mut Probe,
    beam_width: usize,
    check_points: usize,
) -> Option<(usize, Encoding, usize)> {
    let bits = probe.root_bits;
    if !(2..=64).contains(&bits) || probe.n_inputs() == 0 {
        return None;
    }
    let m = probe.root_mask;
    let n = probe.n_inputs();
    let base = probe.sample_point(0x5eed, 0);
    let xs: Vec<u64> = [0, 1, 2, 3, 5, 0x80, 0xff, 0x100, 0xffff, u64::MAX, 1 << 63]
        .into_iter()
        .chain((0..24).map(|p| mix(0xe7c, p)))
        .collect();

    for i in 0..n {
        let mut point = base.clone();
        let mut samples = Vec::with_capacity(xs.len());
        let mut ok = true;
        for &x in &xs {
            point[i] = probe.project(i, x);
            let Some(y) = probe.eval(cx, &point) else {
                ok = false;
                break;
            };
            samples.push((point[i] & m, y));
        }
        if !ok {
            continue;
        }
        let Some(enc) = lift(&samples, bits, beam_width) else {
            continue;
        };
        let mut agrees = true;
        for p in 0..check_points {
            let pt = probe.sample_point(p as u64, 0x1e7c);
            let Some(y) = probe.eval(cx, &pt) else {
                agrees = false;
                break;
            };
            if y != (enc.at(pt[i] & m) & m) {
                agrees = false;
                break;
            }
        }
        if agrees {
            return Some((i, enc, samples.len() + check_points));
        }
    }
    None
}

/// Lower `((x ^ k1) * a + b) ^ k2` into a clean bitwright `Expr`.
pub(crate) fn lower(
    cx: &mut Context,
    probe: &Probe,
    input_idx: usize,
    enc: Encoding,
) -> Result<Expr, Error> {
    let w = probe.root_width;
    let m = probe.root_mask;
    let bits = probe.root_bits;
    let mk_k = |cx: &mut Context, v: u64| cx.constant(&BitVec::wrapping_from_u64(w, v & m));

    let mut v = resize_expr(cx, probe.inputs[input_idx].expr, w)?;
    if (enc.k1 & m) != 0 {
        let k1 = mk_k(cx, enc.k1)?;
        v = cx.xor(v, k1)?;
    }
    if (enc.a & m) != 1 {
        let a = mk_k(cx, enc.a)?;
        v = cx.mul(v, a)?;
    }
    if (enc.b & m) != 0 {
        let neg = bits > 1 && (enc.b & m) > (m >> 1);
        if neg {
            let nb = mk_k(cx, enc.b.wrapping_neg())?;
            v = cx.sub(v, nb)?;
        } else {
            let b = mk_k(cx, enc.b)?;
            v = cx.add(v, b)?;
        }
    }
    if (enc.k2 & m) != 0 {
        let k2 = mk_k(cx, enc.k2)?;
        v = cx.xor(v, k2)?;
    }
    Ok(v)
}
