//! Comparison recovery over `1..=3` inputs: `a op b`, `x op C`, `(a - b) op C`, `(a - b) op c`,
//! and narrow `trunc<8|16|32>(x) op C` via structured probing and 64-step bisection.

use crate::error::Error;
use crate::expr::{Context, Expr};
use crate::{BitVec, CmpOp, Width};

use super::probe::{Probe, mask, mix, resize_expr};

const RANDOM: u64 = 24;
const LOW_BITS: [u32; 3] = [8, 16, 32];

const OPS: [CmpOp; 6] = [
    CmpOp::Ult,
    CmpOp::Ule,
    CmpOp::Slt,
    CmpOp::Sle,
    CmpOp::Eq,
    CmpOp::Ne,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Side {
    In(usize),
    Trunc(usize, u32),
    Diff(usize, usize),
    Const(u64),
}

impl Side {
    fn uses(self, i: usize) -> bool {
        match self {
            Side::In(a) | Side::Trunc(a, _) => a == i,
            Side::Diff(a, b) => a == i || b == i,
            Side::Const(_) => false,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CompareForm {
    op: CmpOp,
    lhs: Side,
    rhs: Side,
    width: u32,
}

fn eval_side(side: Side, point: &[u64], m: u64) -> u64 {
    match side {
        Side::In(i) => point[i] & m,
        Side::Trunc(i, bits) => point[i] & mask(bits),
        Side::Diff(i, j) => point[i].wrapping_sub(point[j]) & m,
        Side::Const(k) => k & m,
    }
}

fn holds(op: CmpOp, a: u64, b: u64, bits: u32) -> bool {
    let shift = 64 - bits;
    let sa = ((a << shift) as i64) >> shift;
    let sb = ((b << shift) as i64) >> shift;
    match op {
        CmpOp::Ult => a < b,
        CmpOp::Ule => a <= b,
        CmpOp::Slt => sa < sb,
        CmpOp::Sle => sa <= sb,
        CmpOp::Eq => a == b,
        CmpOp::Ne => a != b,
    }
}

impl CompareForm {
    fn at(self, point: &[u64]) -> bool {
        let m = mask(self.width);
        holds(
            self.op,
            eval_side(self.lhs, point, m),
            eval_side(self.rhs, point, m),
            self.width,
        )
    }
}

fn test_points(n: usize, bits: u32) -> Vec<Vec<u64>> {
    let m = mask(bits);
    let smin = 1u64 << (bits - 1);
    let mut out = Vec::new();
    for k in [0, 1, m, smin, smin.wrapping_sub(1) & m] {
        out.push(vec![k; n]);
    }
    for p in 0..RANDOM {
        let r: Vec<u64> = (0..n).map(|i| mix(p, 0x31 + i as u64) & m).collect();
        out.push(r.clone());
        for i in 0..n {
            for j in (0..n).filter(|&j| j != i) {
                for v in [r[i], r[i].wrapping_add(1) & m, r[i] ^ smin] {
                    let mut q = r.clone();
                    q[j] = v;
                    out.push(q);
                }
            }
            for k in [0, 1, m, smin, smin.wrapping_sub(1) & m] {
                let mut q = r.clone();
                q[i] = k;
                out.push(q);
            }
        }
    }
    out
}

fn threshold(g: &mut dyn FnMut(u64) -> Option<bool>, bits: u32, signed: bool) -> Option<u64> {
    let m = mask(bits);
    let flip = if signed { 1u64 << (bits - 1) } else { 0 };
    let (mut lo, mut hi) = (0u64, m);
    let start = g(lo ^ flip)?;
    if g(hi ^ flip)? == start {
        return None;
    }
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if g(mid ^ flip)? == start {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    Some(hi ^ flip)
}

fn generate_candidates(
    n: usize,
    bits: u32,
    eval: &mut dyn FnMut(&[u64]) -> Option<bool>,
) -> Vec<CompareForm> {
    let mut out = Vec::new();
    let mut operands: Vec<Side> = (0..n).map(Side::In).collect();
    for i in 0..n {
        operands.extend((0..n).filter(|&j| j != i).map(|j| Side::Diff(i, j)));
    }
    // Pairwise comparisons against another input.
    for &l in &operands {
        for k in (0..n).filter(|&k| !l.uses(k)) {
            let r = Side::In(k);
            for op in OPS {
                out.push(CompareForm {
                    op,
                    lhs: l,
                    rhs: r,
                    width: bits,
                });
                out.push(CompareForm {
                    op,
                    lhs: r,
                    rhs: l,
                    width: bits,
                });
            }
        }
    }
    // Threshold comparisons against constants (full width and narrow 8/16/32-bit slices).
    for i in 0..n {
        operands.extend(
            LOW_BITS
                .iter()
                .filter(|&&b| b < bits)
                .map(|&b| Side::Trunc(i, b)),
        );
    }
    for &l in &operands {
        let (i, j, width) = match l {
            Side::In(i) => (i, None, bits),
            Side::Trunc(i, b) => (i, None, b),
            Side::Diff(i, j) => (i, Some(j), bits),
            Side::Const(_) => continue,
        };
        let mut g = |v: u64| {
            let mut p = vec![0u64; n];
            p[i] = v;
            if let Some(j) = j {
                p[j] = 0;
            }
            eval(&p)
        };
        for signed in [false, true] {
            let Some(c) = threshold(&mut g, width, signed) else {
                continue;
            };
            let (lt, le) = if signed {
                (CmpOp::Slt, CmpOp::Sle)
            } else {
                (CmpOp::Ult, CmpOp::Ule)
            };
            let k = Side::Const(c);
            out.push(CompareForm {
                op: lt,
                lhs: l,
                rhs: k,
                width,
            });
            out.push(CompareForm {
                op: le,
                lhs: k,
                rhs: l,
                width,
            });
        }
        // Single-point equality / inequality around 0, 1, max, smin.
        let m = mask(width);
        let smin = 1u64 << (width - 1);
        for c in [0, 1, m, smin] {
            let k = Side::Const(c);
            out.push(CompareForm {
                op: CmpOp::Eq,
                lhs: l,
                rhs: k,
                width,
            });
            out.push(CompareForm {
                op: CmpOp::Ne,
                lhs: l,
                rhs: k,
                width,
            });
        }
    }
    out
}

/// Enumerate comparison candidates agreeing with all probe points on a `{0, 1}`-valued DAG whose
/// `1..=3` inputs share one width `2..=64`.
pub(crate) fn fit_candidates(cx: &mut Context, probe: &mut Probe) -> Vec<CompareForm> {
    let n = probe.n_inputs();
    if !(1..=3).contains(&n) || !probe.zero_is_legal() {
        return Vec::new();
    }
    let bits = probe.inputs[0].in_bits;
    if !(2..=64).contains(&bits)
        || probe
            .inputs
            .iter()
            .any(|iv| u32::from(iv.width.bits()) != bits || iv.free_mask != mask(bits))
    {
        return Vec::new();
    }

    let pts = test_points(n, bits);
    let mut values = Vec::with_capacity(pts.len());
    for p in &pts {
        let Some(v) = probe.eval(cx, p) else {
            return Vec::new();
        };
        if v > 1 {
            return Vec::new();
        }
        values.push(v == 1);
    }

    let mut eval_bool = |p: &[u64]| -> Option<bool> {
        let v = probe.eval(cx, p)?;
        (v <= 1).then_some(v == 1)
    };
    let forms = generate_candidates(n, bits, &mut eval_bool);
    forms
        .into_iter()
        .filter(|form| pts.iter().zip(&values).all(|(p, &v)| form.at(p) == v))
        .collect()
}

fn lower_side(cx: &mut Context, probe: &Probe, side: Side, width: Width) -> Result<Expr, Error> {
    match side {
        Side::In(i) => Ok(probe.inputs[i].expr),
        Side::Trunc(i, _) => cx.extract(probe.inputs[i].expr, 0, width),
        Side::Diff(i, j) => cx.sub(probe.inputs[i].expr, probe.inputs[j].expr),
        Side::Const(k) => cx.constant(&BitVec::wrapping_from_u64(width, k)),
    }
}

pub(crate) fn lower(cx: &mut Context, probe: &Probe, form: CompareForm) -> Result<Expr, Error> {
    let width = Width::new(form.width as u16)?;
    let l = lower_side(cx, probe, form.lhs, width)?;
    let r = lower_side(cx, probe, form.rhs, width)?;
    let cmp = cx.cmp(form.op, l, r)?;
    resize_expr(cx, cmp, probe.root_width)
}
