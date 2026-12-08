//! One-input T-function chains (`* k`, `^ c`, `+ d`), shifted chains, xorshift encodings,
//! and sentinel-preserving alignment recovery.

use crate::BitVec;
use crate::error::Error;
use crate::expr::{Context, Expr};

use super::probe::{Probe, mask, mix, resize_expr};

/// One step of a one-input chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Step {
    Mul(u64),
    Xor(u64),
    Add(u64),
    /// Logical right shift `x >> k`.
    Shr(u64),
    /// Right xorshift `x ^ (x >> k)`.
    XorShr(u32),
    /// Keep the low `k` bits (`x & ((1 << k) - 1)`).
    Narrow(u32),
    /// Align a narrow nonzero value up to a multiple of `2^shift`, reserving `0` as `sentinel`.
    Align {
        bits: u32,
        shift: u32,
        sentinel: u64,
    },
}

impl Step {
    /// Apply this step to `v` modulo `m`.
    #[inline]
    pub fn apply(self, v: u64, m: u64) -> u64 {
        match self {
            Step::Mul(k) => v.wrapping_mul(k) & m,
            Step::Xor(k) => (v ^ k) & m,
            Step::Add(k) => v.wrapping_add(k) & m,
            Step::Shr(k) => (v & m) >> k,
            Step::XorShr(k) => (v ^ ((v & m) >> k)) & m,
            Step::Narrow(bits) => v & mask(bits) & m,
            Step::Align {
                bits,
                shift,
                sentinel,
            } => {
                let value = v & mask(bits);
                if value == 0 {
                    sentinel & m
                } else {
                    let low = mask(shift);
                    value.wrapping_add(low) & !low & m
                }
            }
        }
    }

    fn with_const(self, k: u64) -> Step {
        match self {
            Step::Mul(_) => Step::Mul(k),
            Step::Xor(_) => Step::Xor(k),
            Step::Add(_) => Step::Add(k),
            other => other,
        }
    }

    fn fitted(self) -> bool {
        matches!(self, Step::Mul(_) | Step::Xor(_) | Step::Add(_))
    }

    pub(crate) fn constant(self) -> u64 {
        match self {
            Step::Mul(k) | Step::Xor(k) | Step::Add(k) | Step::Shr(k) => k,
            Step::XorShr(shift) => u64::from(shift),
            Step::Narrow(bits) => mask(bits),
            Step::Align { sentinel, .. } => sentinel,
        }
    }
}

/// Evaluate `chain` on `x` modulo `m`.
#[inline]
pub fn run(chain: &[Step], x: u64, m: u64) -> u64 {
    chain.iter().fold(x & m, |v, s| s.apply(v, m))
}

fn shapes(max_steps: usize) -> Vec<Vec<Step>> {
    let max_steps = max_steps.clamp(1, 4);
    let kinds = [Step::Mul(0), Step::Xor(0), Step::Add(0)];
    let mut out: Vec<Vec<Step>> = kinds.iter().map(|&k| vec![k]).collect();
    let mut last = out.clone();
    for _ in 1..max_steps {
        let mut next = Vec::new();
        for chain in &last {
            for &k in &kinds {
                if std::mem::discriminant(chain.last().unwrap_or(&k)) != std::mem::discriminant(&k)
                {
                    let mut c = chain.clone();
                    c.push(k);
                    next.push(c);
                }
            }
        }
        out.extend(next.iter().cloned());
        last = next;
    }
    out
}

fn instantiate(shape: &[Step], constants: &[u64]) -> Vec<Step> {
    let mut it = constants.iter();
    shape
        .iter()
        .map(|&s| {
            if s.fitted() {
                s.with_const(*it.next().unwrap_or(&0))
            } else {
                s
            }
        })
        .collect()
}

/// Hensel bit-by-bit beam search for a T-function chain of up to `max_steps` steps agreeing with
/// every `(input, output)` sample modulo `2^bits`.
pub(crate) fn fit_t_chain(
    samples: &[(u64, u64)],
    bits: u32,
    max_steps: usize,
    beam_width: usize,
) -> Option<Vec<Step>> {
    if bits == 0 || bits > 64 || samples.is_empty() || beam_width == 0 {
        return None;
    }
    let m = mask(bits);
    for shape in shapes(max_steps) {
        let n = shape.iter().filter(|s| s.fitted()).count();
        let mut beam: Vec<Vec<u64>> = vec![vec![0; n]];
        for i in 0..bits {
            let low = mask(i + 1);
            let mut next: Vec<Vec<u64>> = Vec::new();
            'beam: for ks in &beam {
                for choice in 0..(1u64 << n) {
                    let cand: Vec<u64> = ks
                        .iter()
                        .enumerate()
                        .map(|(j, &k)| k | (((choice >> j) & 1) << i))
                        .collect();
                    let chain = instantiate(&shape, &cand);
                    if samples
                        .iter()
                        .all(|&(x, y)| (run(&chain, x, m) ^ y) & low == 0)
                    {
                        next.push(cand);
                        if next.len() >= beam_width {
                            break 'beam;
                        }
                    }
                }
            }
            beam = next;
            if beam.is_empty() {
                break;
            }
        }
        if let Some(ks) = beam.first() {
            return Some(instantiate(&shape, ks));
        }
    }
    None
}

/// Care-masked Hensel bit-by-bit beam search: agrees with `(input, output, care)` modulo `2^bits`
/// on every bit where `care` is set.
pub(crate) fn fit_t_chain_masked(
    samples: &[(u64, u64, u64)],
    bits: u32,
    max_steps: usize,
    beam_width: usize,
) -> Option<Vec<Step>> {
    if bits == 0 || bits > 64 || samples.is_empty() || beam_width == 0 {
        return None;
    }
    let m = mask(bits);
    for shape in shapes(max_steps) {
        let n = shape.iter().filter(|s| s.fitted()).count();
        let mut beam: Vec<Vec<u64>> = vec![vec![0; n]];
        for i in 0..bits {
            let low = mask(i + 1);
            let mut next: Vec<Vec<u64>> = Vec::new();
            'beam: for ks in &beam {
                for choice in 0..(1u64 << n) {
                    let cand: Vec<u64> = ks
                        .iter()
                        .enumerate()
                        .map(|(j, &k)| k | (((choice >> j) & 1) << i))
                        .collect();
                    let chain = instantiate(&shape, &cand);
                    if samples
                        .iter()
                        .all(|&(x, y, care)| (run(&chain, x, m) ^ y) & care & low == 0)
                    {
                        next.push(cand);
                        if next.len() >= beam_width {
                            break 'beam;
                        }
                    }
                }
            }
            beam = next;
            if beam.is_empty() {
                break;
            }
        }
        if let Some(ks) = beam.first() {
            return Some(instantiate(&shape, ks));
        }
    }
    None
}

/// Fit `((x + a) >> shift) + b`, optionally narrowed in the result width.
fn fit_shifted(
    samples: &[(u64, u64)],
    bits: u32,
    input_bits: u32,
    mut at: impl FnMut(u64) -> Option<u64>,
) -> Option<Vec<Step>> {
    let m = mask(bits);
    let zero = at(0)? & m;
    for narrow in std::iter::once(bits).chain([8, 16, 32].into_iter().filter(|&w| w < bits)) {
        let nm = mask(narrow);
        if zero & !nm != 0 {
            continue;
        }
        for shift in 1..input_bits.min(64) {
            let top = mask(shift);
            let incremented = zero.wrapping_add(1) & nm;
            if at(top).map(|v| v & m) != Some(incremented) {
                continue;
            }
            let (mut low, mut high) = (0u64, top);
            let mut valid = true;
            while low + 1 < high {
                let mid = low + (high - low) / 2;
                match at(mid).map(|v| v & m) {
                    Some(v) if v == zero => low = mid,
                    Some(v) if v == incremented => high = mid,
                    _ => {
                        valid = false;
                        break;
                    }
                }
            }
            if !valid {
                continue;
            }
            let add = (1u64 << shift).wrapping_sub(high);
            let mut chain = vec![Step::Add(add), Step::Shr(u64::from(shift)), Step::Add(zero)];
            if narrow < bits {
                chain.push(Step::Narrow(narrow));
            }
            if samples.iter().all(|&(x, y)| run(&chain, x, m) == (y & m)) {
                return Some(chain);
            }
        }
    }
    None
}

/// Fit a right xorshift followed by a linear/XOR encoding, optionally narrowed.
fn fit_xorshift(samples: &[(u64, u64)], bits: u32, input_bits: u32) -> Option<Vec<Step>> {
    let result_mask = mask(bits);
    let zero = samples.iter().find_map(|&(x, y)| (x == 0).then_some(y))?;
    let one = samples.iter().find_map(|&(x, y)| (x == 1).then_some(y))?;
    for narrow in std::iter::once(bits).chain([8, 16, 32].into_iter().filter(|&w| w < bits)) {
        if narrow > input_bits || (zero | one) & !mask(narrow) != 0 {
            continue;
        }
        for shift in 1..narrow {
            for tail in [
                Step::Add(one.wrapping_sub(zero) & mask(narrow)),
                Step::Xor(one ^ zero),
            ] {
                let mut chain = Vec::new();
                if narrow < bits {
                    chain.push(Step::Narrow(narrow));
                }
                chain.extend([Step::XorShr(shift), Step::Mul(tail.constant())]);
                chain.push(match tail {
                    Step::Add(_) => Step::Add(zero),
                    Step::Xor(_) => Step::Xor(zero),
                    _ => unreachable!(),
                });
                if narrow < bits {
                    chain.push(Step::Narrow(narrow));
                }
                if samples
                    .iter()
                    .all(|&(x, y)| run(&chain, x, result_mask) == (y & result_mask))
                {
                    return Some(chain);
                }
            }
        }
    }
    None
}

/// Fit sentinel-preserving alignment `select(low == 0, sentinel, (low + mask) & !mask)`.
fn fit_sentinel_alignment(
    samples: &[(u64, u64)],
    result_bits: u32,
    input_bits: u32,
) -> Option<Vec<Step>> {
    let sentinel = samples.iter().find_map(|&(x, y)| (x == 0).then_some(y))?;
    let result_mask = mask(result_bits);
    for bits in [8, 16, 32].into_iter().filter(|&b| b <= input_bits) {
        for shift in 1..bits {
            let step = Step::Align {
                bits,
                shift,
                sentinel,
            };
            if samples
                .iter()
                .all(|&(x, y)| step.apply(x, result_mask) == (y & result_mask))
            {
                return Some(vec![step]);
            }
        }
    }
    None
}

/// Lower a chain over input `input_idx` of `probe` into a bitwright `Expr`.
pub(crate) fn lower(
    cx: &mut Context,
    probe: &Probe,
    input_idx: usize,
    chain: &[Step],
) -> Result<Expr, Error> {
    let w = probe.root_width;
    let m = probe.root_mask;
    let mut v = resize_expr(cx, probe.inputs[input_idx].expr, w)?;
    let mk_k = |cx: &mut Context, val: u64| cx.constant(&BitVec::wrapping_from_u64(w, val & m));

    for &step in chain {
        v = match step {
            Step::Mul(k) => {
                if (k & m) == 1 {
                    v
                } else {
                    let c = mk_k(cx, k)?;
                    cx.mul(v, c)?
                }
            }
            Step::Xor(k) => {
                if (k & m) == 0 {
                    v
                } else {
                    let c = mk_k(cx, k)?;
                    cx.xor(v, c)?
                }
            }
            Step::Add(k) => {
                if (k & m) == 0 {
                    v
                } else {
                    let c = mk_k(cx, k)?;
                    cx.add(v, c)?
                }
            }
            Step::Shr(k) => {
                if k == 0 {
                    v
                } else {
                    let c = mk_k(cx, k)?;
                    cx.lshr(v, c)?
                }
            }
            Step::XorShr(k) => {
                let c = mk_k(cx, u64::from(k))?;
                let s = cx.lshr(v, c)?;
                cx.xor(v, s)?
            }
            Step::Narrow(bits) => {
                let c = mk_k(cx, mask(bits))?;
                cx.and(v, c)?
            }
            Step::Align {
                bits,
                shift,
                sentinel,
            } => {
                let km = mk_k(cx, mask(bits))?;
                let narrow = cx.and(v, km)?;
                let zero = mk_k(cx, 0)?;
                let is_zero = cx.eq(narrow, zero)?;
                let low = mask(shift);
                let klow = mk_k(cx, low)?;
                let knot_low = mk_k(cx, !low & m)?;
                let added = cx.add(narrow, klow)?;
                let aligned = cx.and(added, knot_low)?;
                let ksent = mk_k(cx, sentinel)?;
                cx.select(is_zero, ksent, aligned)?
            }
        };
    }
    Ok(v)
}

/// Fitted chain candidate with metadata for certification.
pub(crate) struct ChainFit {
    pub input_idx: usize,
    pub steps: Vec<Step>,
    pub is_pure_t_fn: bool,
    pub samples_checked: usize,
}

/// Attempt to fit a one-input chain (pure T-function, shifted, xorshift, or sentinel alignment)
/// on `probe` when `probe.n_inputs() == 1`.
pub(crate) fn fit_probe(
    cx: &mut Context,
    probe: &mut Probe,
    max_steps: usize,
    beam_width: usize,
    check_points: usize,
) -> Option<ChainFit> {
    if probe.n_inputs() != 1 || !probe.zero_is_legal() {
        return None;
    }
    let iv = &probe.inputs[0];
    let in_bits = iv.in_bits;
    let in_mask = mask(in_bits);
    let bits = probe.root_bits;
    let m = probe.root_mask;
    if iv.free_mask != in_mask {
        return None;
    }

    let mut xs: Vec<u64> = vec![
        0,
        1,
        2,
        3,
        5,
        7,
        0x80,
        0xff,
        0x100,
        0xffff,
        u64::MAX,
        1 << 63,
    ];
    for p in 0..24u64 {
        xs.push(mix(0xc4a1, p));
    }
    let mut samples = Vec::with_capacity(xs.len());
    for x in xs {
        let xv = x & in_mask;
        let yv = probe.eval(cx, &[xv])?;
        samples.push((xv & m, yv));
    }

    let check_fresh = |cx: &mut Context, probe: &mut Probe, chain: &[Step]| -> Option<usize> {
        let fresh = check_points.max(32);
        for p in 0..fresh {
            let xv = mix(0x7e57, p as u64) & in_mask;
            let yv = probe.eval(cx, &[xv])?;
            if run(chain, xv, m) != yv {
                return None;
            }
        }
        Some(samples.len() + fresh)
    };

    // 1. Pure T-function chain (`*k`, `^c`, `+d`).
    if let Some(steps) = fit_t_chain(&samples, bits, max_steps, beam_width)
        && let Some(checked) = check_fresh(cx, probe, &steps)
    {
        return Some(ChainFit {
            input_idx: 0,
            steps,
            is_pure_t_fn: true,
            samples_checked: checked,
        });
    }

    // 2. Shifted chain `((x + a) >> s) + b`.
    if let Some(steps) = fit_shifted(&samples, bits, in_bits, |x| probe.eval(cx, &[x & in_mask]))
        && let Some(checked) = check_fresh(cx, probe, &steps)
    {
        return Some(ChainFit {
            input_idx: 0,
            steps,
            is_pure_t_fn: false,
            samples_checked: checked,
        });
    }

    // 3. Right xorshift + affine encoding.
    if let Some(steps) = fit_xorshift(&samples, bits, in_bits)
        && let Some(checked) = check_fresh(cx, probe, &steps)
    {
        return Some(ChainFit {
            input_idx: 0,
            steps,
            is_pure_t_fn: false,
            samples_checked: checked,
        });
    }

    // 4. Sentinel-preserving alignment.
    if let Some(steps) = fit_sentinel_alignment(&samples, bits, in_bits)
        && let Some(checked) = check_fresh(cx, probe, &steps)
    {
        return Some(ChainFit {
            input_idx: 0,
            steps,
            is_pure_t_fn: false,
            samples_checked: checked,
        });
    }

    None
}
