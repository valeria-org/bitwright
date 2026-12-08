//! Narrow two-input selector recovery: `A(key) & (B(key) | value)` in low `1..=5` bits.

use crate::error::Error;
use crate::expr::{Context, Expr};
use crate::{BitVec, Width};

use super::chain::{self, Step};
use super::probe::{Probe, mask, resize_expr};

#[derive(Clone, Debug)]
pub(crate) struct LowBitsPlan {
    pub key: usize,
    pub value: usize,
    pub width: u32,
    pub a: Vec<Step>,
    pub b: Vec<Step>,
}

impl LowBitsPlan {
    fn at(&self, point: &[u64]) -> u64 {
        let m = mask(self.width);
        let key = point[self.key] & m;
        let value = point[self.value] & m;
        chain::run(&self.a, key, m) & (chain::run(&self.b, key, m) | value) & m
    }
}

fn fit_for(
    cx: &mut Context,
    probe: &mut Probe,
    width: u32,
    key: usize,
    value: usize,
    max_steps: usize,
    beam_width: usize,
) -> Option<LowBitsPlan> {
    let m = mask(width);
    let mut a_samples = Vec::with_capacity((m + 1) as usize);
    let mut b_samples = Vec::with_capacity((m + 1) as usize);

    for k in 0..=m {
        let mut pt_hi = [0u64; 2];
        pt_hi[key] = k;
        pt_hi[value] = m;
        let a = probe.eval(cx, &pt_hi)?;

        let mut pt_lo = [0u64; 2];
        pt_lo[key] = k;
        pt_lo[value] = 0;
        let b = probe.eval(cx, &pt_lo)?;

        if (a & !m) != 0 || (b & !m) != 0 {
            return None;
        }
        a_samples.push((k, a));
        b_samples.push((k, b, a));
    }

    let a_steps = chain::fit_t_chain(&a_samples, width, max_steps, beam_width)?;
    let b_steps = chain::fit_t_chain_masked(&b_samples, width, max_steps, beam_width)?;
    let plan = LowBitsPlan {
        key,
        value,
        width,
        a: a_steps,
        b: b_steps,
    };

    for (&(k, a), &(_, b, _)) in a_samples.iter().zip(&b_samples) {
        for x in 0..=m {
            let mut pt = [0u64; 2];
            pt[key] = k;
            pt[value] = x;
            let got = probe.eval(cx, &pt)?;
            if got != (a & (b | x)) {
                return None;
            }
        }
    }

    for seed in 0..32u64 {
        let pt = probe.sample_point(seed, 0x6d);
        if probe.eval(cx, &pt) != Some(plan.at(&pt)) {
            return None;
        }
    }
    Some(plan)
}

fn lower_steps(cx: &mut Context, mut v: Expr, steps: &[Step], low: Width) -> Result<Expr, Error> {
    for &step in steps {
        let c = cx.constant(&BitVec::wrapping_from_u64(low, step.constant()))?;
        v = match step {
            Step::Mul(_) => cx.mul(v, c)?,
            Step::Xor(_) => cx.xor(v, c)?,
            Step::Add(_) => cx.add(v, c)?,
            _ => return Ok(v),
        };
    }
    Ok(v)
}

pub(crate) fn lower(cx: &mut Context, probe: &Probe, plan: &LowBitsPlan) -> Result<Expr, Error> {
    let low = Width::new(plan.width as u16)?;
    let key_low = resize_expr(cx, probe.inputs[plan.key].expr, low)?;
    let val_low = resize_expr(cx, probe.inputs[plan.value].expr, low)?;
    let a = lower_steps(cx, key_low, &plan.a, low)?;
    let b = lower_steps(cx, key_low, &plan.b, low)?;
    let joined = cx.or(b, val_low)?;
    let out = cx.and(a, joined)?;
    resize_expr(cx, out, probe.root_width)
}

/// Enumerate candidate narrow `A(key) & (B(key) | value)` plans for widths `1..=5`.
pub(crate) fn fit_candidates(
    cx: &mut Context,
    probe: &mut Probe,
    max_steps: usize,
    beam_width: usize,
) -> Vec<LowBitsPlan> {
    let mut out = Vec::new();
    if probe.n_inputs() != 2 || !probe.zero_is_legal() {
        return out;
    }
    for width in 1..=5u32 {
        let m = mask(width);
        if probe.root_bits < width
            || probe
                .inputs
                .iter()
                .any(|iv| iv.in_bits < width || (iv.free_mask & m) != m)
        {
            continue;
        }
        for (key, value) in [(0, 1), (1, 0)] {
            if let Some(plan) = fit_for(cx, probe, width, key, value, max_steps, beam_width) {
                out.push(plan);
            }
        }
    }
    out
}
