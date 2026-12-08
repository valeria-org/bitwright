//! Shifted bitwise function recovery with per-input OR/XOR folding and Shannon cofactor CSE.

use std::collections::BTreeMap;

use crate::error::Error;
use crate::expr::{Context, Expr};
use crate::hash::IdMap;
use crate::{BitVec, Width};

use super::affine::UnitSamples;
use super::probe::{Probe, mask, resize_expr};

/// Maximum inputs supported by truth-table bitwise recovery (`2^3 = 8` entries fit in `u8`).
pub(crate) const MAX_INPUTS: usize = 3;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum BinBitOp {
    And,
    Or,
    Xor,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum BitStep {
    Input(usize),
    Const(u64),
    Not(usize),
    Bin(BinBitOp, usize, usize),
}

/// A bitwise function of shifted inputs: every result bit computes a fixed truth table over one
/// bit from each input after shifting each input by a fixed signed shift.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Bits {
    pub shifts: Vec<i32>,
    pub groups: Vec<(u8, u64)>,
    pub reach: Vec<u64>,
}

fn full_tt(n: usize) -> u8 {
    if n >= MAX_INPUTS {
        u8::MAX
    } else {
        (1u8 << (1 << n)) - 1
    }
}

fn var_tt(n: usize, i: usize) -> u8 {
    (0..1usize << n)
        .filter(|c| (c >> i) & 1 == 1)
        .fold(0u8, |t, c| t | (1 << c))
}

fn cofactor(tt: u8, n: usize, i: usize, v: bool) -> u8 {
    let mut out = 0u8;
    for c in 0..(1usize << n) {
        let from = if v { c | (1 << i) } else { c & !(1 << i) };
        out |= ((tt >> from) & 1) << c;
    }
    out
}

struct Builder {
    steps: Vec<BitStep>,
    seen: IdMap<BitStep, usize>,
    m: u64,
}

impl Builder {
    fn push(&mut self, s: BitStep) -> usize {
        if let Some(&i) = self.seen.get(&s) {
            return i;
        }
        let idx = self.steps.len();
        self.steps.push(s);
        self.seen.insert(s, idx);
        idx
    }

    fn bin(&mut self, op: BinBitOp, a: usize, b: usize) -> usize {
        self.push(BitStep::Bin(op, a, b))
    }

    fn table(&mut self, tt: u8, n: usize) -> usize {
        let full = full_tt(n);
        let tt = tt & full;
        if tt == 0 {
            return self.push(BitStep::Const(0));
        }
        if tt == full {
            return self.push(BitStep::Const(self.m));
        }
        let Some(i) = (0..n)
            .rev()
            .find(|&i| cofactor(tt, n, i, false) != cofactor(tt, n, i, true))
        else {
            return self.push(BitStep::Const(0));
        };
        let (t0, t1) = (cofactor(tt, n, i, false), cofactor(tt, n, i, true));
        let x = self.push(BitStep::Input(i));
        if t0 == 0 {
            if t1 == full {
                return x;
            }
            let e = self.table(t1, n);
            return self.bin(BinBitOp::And, x, e);
        }
        if t1 == full {
            let e = self.table(t0, n);
            return self.bin(BinBitOp::Or, x, e);
        }
        if t1 == (!t0 & full) {
            let e = self.table(t0, n);
            return self.bin(BinBitOp::Xor, x, e);
        }
        let nx = self.push(BitStep::Not(x));
        if t1 == 0 {
            if t0 == full {
                return nx;
            }
            let e = self.table(t0, n);
            return self.bin(BinBitOp::And, nx, e);
        }
        if t0 == full {
            let e = self.table(t1, n);
            return self.bin(BinBitOp::Or, nx, e);
        }
        let e1 = self.table(t1, n);
        let e0 = self.table(t0, n);
        let a = self.bin(BinBitOp::And, x, e1);
        let b = self.bin(BinBitOp::And, nx, e0);
        self.bin(BinBitOp::Or, a, b)
    }
}

impl Bits {
    fn route(&self, i: usize, x: u64, in_bits: u32, m: u64) -> u64 {
        let x = x & mask(in_bits);
        let s = self.shifts[i];
        let moved = if s >= 0 {
            x.checked_shl(s.unsigned_abs()).unwrap_or(0)
        } else {
            x.checked_shr(s.unsigned_abs()).unwrap_or(0)
        };
        moved & m
    }

    fn per_input(&self, n: usize, m: u64, xor: bool) -> Option<(Vec<u64>, u64)> {
        let all = full_tt(n);
        let mut masks = vec![0u64; n];
        let mut k = 0u64;
        for &(tt, positions) in &self.groups {
            let tt = tt & all;
            let (subset, flipped) = (0..1usize << n).find_map(|s| {
                let t = (0..n).filter(|&i| (s >> i) & 1 == 1).fold(0u8, |t, i| {
                    if xor {
                        t ^ var_tt(n, i)
                    } else {
                        t | var_tt(n, i)
                    }
                });
                if t == tt {
                    Some((s, false))
                } else if (t ^ all) == tt {
                    Some((s, true))
                } else {
                    None
                }
            })?;
            for (i, mi) in masks.iter_mut().enumerate() {
                if (subset >> i) & 1 == 1 {
                    *mi |= positions;
                }
            }
            if flipped {
                k |= positions;
            }
        }
        Some((masks, k & m))
    }

    fn program(&self, m: u64) -> (Vec<BitStep>, usize) {
        let n = self.shifts.len();
        let mut b = Builder {
            steps: Vec::new(),
            seen: IdMap::default(),
            m,
        };
        for (xor, op) in [(false, BinBitOp::Or), (true, BinBitOp::Xor)] {
            let Some((masks, k)) = self.per_input(n, m, xor) else {
                continue;
            };
            let mut acc: Option<usize> = None;
            for (i, &mi) in masks.iter().enumerate() {
                let mi = mi & m;
                if mi == 0 {
                    continue;
                }
                let x = b.push(BitStep::Input(i));
                let part = if (mi & self.reach[i]) == self.reach[i] {
                    x
                } else {
                    let kc = b.push(BitStep::Const(mi));
                    b.bin(BinBitOp::And, x, kc)
                };
                acc = Some(match acc {
                    None => part,
                    Some(a) => b.bin(op, a, part),
                });
            }
            let reached = masks.iter().fold(0u64, |acc, &mi| acc | mi);
            let join = if (k & reached) == 0 {
                BinBitOp::Or
            } else {
                BinBitOp::Xor
            };
            let root = match (acc, k) {
                (Some(a), 0) => a,
                (Some(a), _) => {
                    let kc = b.push(BitStep::Const(k));
                    b.bin(join, a, kc)
                }
                (None, _) => b.push(BitStep::Const(k)),
            };
            return (b.steps, root);
        }

        let mut acc: Option<usize> = None;
        let mut ones = 0u64;
        for &(tt, positions) in &self.groups {
            let tt = tt & full_tt(n);
            if tt == 0 {
                continue;
            }
            if tt == full_tt(n) {
                ones |= positions;
                continue;
            }
            let e = b.table(tt, n);
            let part = if (positions & m) == m {
                e
            } else {
                let k = b.push(BitStep::Const(positions & m));
                b.bin(BinBitOp::And, e, k)
            };
            acc = Some(match acc {
                None => part,
                Some(a) => b.bin(BinBitOp::Or, a, part),
            });
        }
        let root = match (acc, ones) {
            (Some(a), 0) => a,
            (Some(a), _) => {
                let k = b.push(BitStep::Const(ones & m));
                b.bin(BinBitOp::Or, a, k)
            }
            (None, _) => b.push(BitStep::Const(ones & m)),
        };
        (b.steps, root)
    }

    pub(crate) fn at(&self, point: &[u64], in_bits: &[u32], m: u64) -> u64 {
        let (program, root) = self.program(m);
        let mut values: Vec<u64> = Vec::with_capacity(program.len());
        for step in &program {
            let v = match *step {
                BitStep::Input(i) => self.route(i, point[i], in_bits[i], m),
                BitStep::Const(k) => k,
                BitStep::Not(a) => !values[a] & m,
                BitStep::Bin(op, a, b) => match op {
                    BinBitOp::And => values[a] & values[b],
                    BinBitOp::Or => values[a] | values[b],
                    BinBitOp::Xor => values[a] ^ values[b],
                },
            };
            values.push(v);
        }
        values[root]
    }

    pub(crate) fn lower(&self, cx: &mut Context, probe: &Probe) -> Result<Expr, Error> {
        let w = probe.root_width;
        let m = probe.root_mask;
        let mk_k =
            |cx: &mut Context, w: Width, v: u64| cx.constant(&BitVec::wrapping_from_u64(w, v));
        let (program, root) = self.program(m);
        let mut values: Vec<Expr> = Vec::with_capacity(program.len());
        for step in program {
            let e = match step {
                BitStep::Input(i) => {
                    let iv = &probe.inputs[i];
                    let iw = iv.width;
                    let mut x = iv.expr;
                    let s = self.shifts[i];
                    if s < 0 {
                        let k = mk_k(cx, iw, u64::from(s.unsigned_abs()))?;
                        x = cx.lshr(x, k)?;
                    }
                    x = resize_expr(cx, x, w)?;
                    if s > 0 {
                        let k = mk_k(cx, w, u64::from(s.unsigned_abs()))?;
                        x = cx.shl(x, k)?;
                    }
                    x
                }
                BitStep::Const(k) => mk_k(cx, w, k)?,
                BitStep::Not(a) => cx.not(values[a])?,
                BitStep::Bin(op, a, b) => match op {
                    BinBitOp::And => cx.and(values[a], values[b])?,
                    BinBitOp::Or => cx.or(values[a], values[b])?,
                    BinBitOp::Xor => cx.xor(values[a], values[b])?,
                },
            };
            values.push(e);
        }
        Ok(values[root])
    }
}

fn shift_candidates(
    cx: &mut Context,
    probe: &mut Probe,
    units: Option<&UnitSamples>,
) -> Option<Vec<Vec<i32>>> {
    let n = probe.n_inputs();
    let in_bits: Vec<u32> = probe.inputs.iter().map(|v| v.in_bits).collect();
    let mut out = Vec::with_capacity(n);

    for i in 0..n {
        let mut counts = BTreeMap::<i32, u32>::new();
        let record = |counts: &mut BTreeMap<i32, u32>, b: u32, d: u64| {
            if d.is_power_of_two() {
                let to = d.trailing_zeros() as i32;
                *counts.entry(to - b as i32).or_default() += 1;
            }
        };

        if let Some(u) = units {
            for (b, &v) in (0..in_bits[i]).zip(&u.units[i]) {
                record(&mut counts, b, v ^ u.k0);
            }
        } else {
            let mut base = probe.base_zero_point();
            let fb = probe.eval(cx, &base)?;
            let free = probe.inputs[i].free_mask;
            let base_i = base[i];
            for b in 0..in_bits[i] {
                if (free >> b) & 1 == 0 {
                    continue;
                }
                base[i] = base_i ^ (1u64 << b);
                let v = probe.eval(cx, &base)?;
                record(&mut counts, b, v ^ fb);
            }
        }

        if counts.is_empty() {
            let mut base: Vec<u64> = (0..n)
                .map(|k| {
                    if k != i {
                        probe.inputs[k].domain_mask
                    } else {
                        probe.inputs[k].fixed_ones
                    }
                })
                .collect();
            let fb = probe.eval(cx, &base)?;
            let free = probe.inputs[i].free_mask;
            let base_i = base[i];
            for b in 0..in_bits[i] {
                if (free >> b) & 1 == 0 {
                    continue;
                }
                base[i] = base_i ^ (1u64 << b);
                let v = probe.eval(cx, &base)?;
                record(&mut counts, b, v ^ fb);
            }
        }

        let mut ranked: Vec<(i32, u32)> = counts.into_iter().collect();
        ranked.sort_by_key(|&(s, c)| (std::cmp::Reverse(c), s.unsigned_abs(), s));
        let mut shifts: Vec<i32> = ranked.into_iter().take(2).map(|(s, _)| s).collect();
        if shifts.is_empty() {
            shifts.push(0);
        }
        out.push(shifts);
    }
    Some(out)
}

/// Fit a shifted bitwise truth-table function over `1..=3` inputs.
pub(crate) fn fit(
    cx: &mut Context,
    probe: &mut Probe,
    units: Option<&UnitSamples>,
    check_points: usize,
) -> Option<Bits> {
    let n = probe.n_inputs();
    if n == 0 || n > MAX_INPUTS {
        return None;
    }
    let m = probe.root_mask;
    let bits = probe.root_bits;
    let in_bits: Vec<u32> = probe.inputs.iter().map(|v| v.in_bits).collect();

    // Evaluate all 2^n corners (each input at `fixed_ones` or `domain_mask`).
    let mut corners = Vec::with_capacity(1 << n);
    for c in 0..(1usize << n) {
        let point: Vec<u64> = (0..n)
            .map(|i| {
                if (c >> i) & 1 == 1 {
                    probe.inputs[i].domain_mask
                } else {
                    probe.inputs[i].fixed_ones
                }
            })
            .collect();
        corners.push(probe.eval(cx, &point)?);
    }

    let mut by_table: Vec<(u8, u64)> = Vec::new();
    for j in 0..bits {
        let tt =
            (0..corners.len()).fold(0u8, |acc, c| acc | ((((corners[c] >> j) & 1) as u8) << c));
        match by_table.iter_mut().find(|(t, _)| *t == tt) {
            Some((_, positions)) => *positions |= 1u64 << j,
            None => by_table.push((tt, 1u64 << j)),
        }
    }

    let points: Vec<Vec<u64>> = (0..check_points)
        .map(|p| probe.sample_point(p as u64, 0))
        .collect();
    let mut values = Vec::with_capacity(points.len());
    for p in &points {
        values.push(probe.eval(cx, p)?);
    }

    let candidates = shift_candidates(cx, probe, units)?;
    let mut choice = vec![0usize; n];
    loop {
        let mut bits_form = Bits {
            shifts: (0..n).map(|i| candidates[i][choice[i]]).collect(),
            groups: by_table.clone(),
            reach: Vec::new(),
        };
        bits_form.reach = (0..n)
            .map(|i| bits_form.route(i, u64::MAX, in_bits[i], m))
            .collect();
        if points
            .iter()
            .zip(&values)
            .all(|(p, &v)| bits_form.at(p, &in_bits, m) == v)
        {
            return Some(bits_form);
        }
        let mut i = 0;
        loop {
            if i == n {
                return None;
            }
            choice[i] += 1;
            if choice[i] < candidates[i].len() {
                break;
            }
            choice[i] = 0;
            i += 1;
        }
    }
}
