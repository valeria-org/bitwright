//! Keyed hash round recovery: `(((x * a) join (y & ym)) * b) ^ c (^ tail)`.

use crate::BitVec;
use crate::error::Error;
use crate::expr::{Context, Expr};

use super::probe::{Probe, inverse_odd, resize_expr};

const FRESH: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Join {
    Xor,
    Add,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Tail {
    None,
    X,
    Input(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Pair {
    pub x: (usize, Option<usize>),
    pub y: usize,
    pub a: u64,
    pub ym: u64,
    pub join: Join,
    pub b: u64,
    pub c: u64,
    pub tail: Tail,
}

impl Pair {
    fn at(self, point: &[u64], m: u64) -> u64 {
        let x = self
            .x
            .1
            .map_or(point[self.x.0], |j| point[self.x.0] ^ point[j]);
        let y = point[self.y];
        let xa = x.wrapping_mul(self.a);
        let joined = match self.join {
            Join::Xor => xa ^ (y & self.ym),
            Join::Add => xa.wrapping_add(y & self.ym),
        };
        let tail = match self.tail {
            Tail::None => 0,
            Tail::X => x,
            Tail::Input(i) => point[i],
        };
        (joined.wrapping_mul(self.b) ^ self.c ^ tail) & m
    }
}

fn layouts(n: usize) -> Vec<((usize, Option<usize>), usize)> {
    match n {
        2 => vec![((0, None), 1), ((1, None), 0)],
        3 => {
            let mut out = Vec::new();
            for y in 0..3 {
                let rest: Vec<usize> = (0..3).filter(|&i| i != y).collect();
                out.push(((rest[0], Some(rest[1])), y));
            }
            out
        }
        _ => Vec::new(),
    }
}

/// Fit a 2- or 3-input keyed hash round via 4-point modular inversion + 64 fresh checks.
pub(crate) fn fit_probe(cx: &mut Context, probe: &mut Probe) -> Option<(Pair, usize)> {
    let n = probe.n_inputs();
    if !(2..=3).contains(&n) || !probe.zero_is_legal() {
        return None;
    }
    let bits = probe.root_bits;
    if bits < 2 || probe.inputs.iter().any(|iv| iv.in_bits < bits) {
        return None;
    }
    let m = probe.root_mask;
    let dom: Vec<u64> = probe.inputs.iter().map(|iv| iv.domain_mask & m).collect();

    for (xs, yi) in layouts(n) {
        if (dom[xs.0] & 1) == 0 || (dom[yi] & 1) == 0 {
            continue;
        }
        let at = |cx: &mut Context, probe: &mut Probe, x: u64, y: u64| {
            let mut pt = vec![0u64; n];
            pt[xs.0] = x;
            pt[yi] = y;
            probe.eval(cx, &pt)
        };
        let Some(c) = at(cx, probe, 0, 0) else {
            continue;
        };
        let Some(b) = at(cx, probe, 0, 1).map(|v| (v ^ c) & m) else {
            continue;
        };
        if (b & 1) == 0 {
            continue;
        }
        let inv_b = inverse_odd(b);
        let Some(ym_raw) = at(cx, probe, 0, dom[yi]).map(|v| ((v ^ c).wrapping_mul(inv_b)) & m)
        else {
            continue;
        };
        let ym = if (ym_raw & dom[yi]) == dom[yi] {
            m
        } else {
            ym_raw
        };
        let Some(f10) = at(cx, probe, 1, 0).map(|v| (v ^ c) & m) else {
            continue;
        };

        let mut tails = vec![Tail::None, Tail::X];
        if let Some(j) = xs.1 {
            tails.extend([Tail::Input(xs.0), Tail::Input(j)]);
        }
        for &tail in &tails {
            for join in [Join::Xor, Join::Add] {
                let one = u64::from(matches!(tail, Tail::X) || tail == Tail::Input(xs.0));
                let a = ((f10 ^ one).wrapping_mul(inv_b)) & m;
                let pair = Pair {
                    x: xs,
                    y: yi,
                    a,
                    ym,
                    join,
                    b,
                    c,
                    tail,
                };
                let mut ok = true;
                for p in 0..FRESH {
                    let pt = probe.sample_point(p as u64, 0x5a);
                    if probe.eval(cx, &pt) != Some(pair.at(&pt, m)) {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    return Some((pair, 4 + FRESH));
                }
            }
        }
    }
    None
}

/// Lower `Pair` over `probe.inputs` into a bitwright `Expr`.
pub(crate) fn lower(cx: &mut Context, probe: &Probe, pair: Pair) -> Result<Expr, Error> {
    let w = probe.root_width;
    let m = probe.root_mask;
    let mk_k = |cx: &mut Context, v: u64| cx.constant(&BitVec::wrapping_from_u64(w, v & m));

    let mut x = resize_expr(cx, probe.inputs[pair.x.0].expr, w)?;
    if let Some(j) = pair.x.1 {
        let other = resize_expr(cx, probe.inputs[j].expr, w)?;
        x = cx.xor(x, other)?;
    }
    let mut y = resize_expr(cx, probe.inputs[pair.y].expr, w)?;
    if (pair.ym & m) != m {
        let ym = mk_k(cx, pair.ym)?;
        y = cx.and(y, ym)?;
    }
    let xa = if (pair.a & m) == 1 {
        x
    } else {
        let a = mk_k(cx, pair.a)?;
        cx.mul(x, a)?
    };
    let joined = match pair.join {
        Join::Xor => cx.xor(xa, y)?,
        Join::Add => cx.add(xa, y)?,
    };
    let times = if (pair.b & m) == 1 {
        joined
    } else {
        let b = mk_k(cx, pair.b)?;
        cx.mul(joined, b)?
    };
    let out = if (pair.c & m) == 0 {
        times
    } else {
        let c = mk_k(cx, pair.c)?;
        cx.xor(times, c)?
    };
    match pair.tail {
        Tail::None => Ok(out),
        Tail::X => cx.xor(out, x),
        Tail::Input(i) => {
            let v = resize_expr(cx, probe.inputs[i].expr, w)?;
            cx.xor(out, v)
        }
    }
}
