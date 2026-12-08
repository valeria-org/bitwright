//! Window-corrected affine sums: `L(x) + Σ [tests] * delta`, with CEGIS refinement on
//! prover counterexamples.

use crate::error::Error;
use crate::expr::{Context, Expr};
use crate::prove::Model;
use crate::{BitVec, CmpOp};

use super::affine::{Form, Term, pieces_of, term_of};
use super::probe::{Probe, mask};

const SPECIAL: [u64; 5] = [0, 1, 2, 3, 4];

/// `(x[input] & mask) == value`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct WindowTest {
    pub input: usize,
    pub mask: u64,
    pub value: u64,
}

impl WindowTest {
    fn holds(self, point: &[u64], in_bits: &[u32]) -> bool {
        (point[self.input] & mask(in_bits[self.input]) & self.mask) == self.value
    }
}

/// Base affine sum plus per-combination delta corrections.
#[derive(Clone, Debug)]
pub(crate) struct Corrected {
    pub base: Form,
    pub tests: Vec<WindowTest>,
    pub table: Vec<(u8, u64)>,
}

impl Corrected {
    fn truth(&self, point: &[u64], in_bits: &[u32]) -> u8 {
        self.tests.iter().enumerate().fold(0u8, |acc, (j, t)| {
            acc | (u8::from(t.holds(point, in_bits)) << j)
        })
    }

    pub(crate) fn at(&self, point: &[u64], in_bits: &[u32], m: u64) -> u64 {
        let truth = self.truth(point, in_bits);
        self.table
            .iter()
            .filter(|(c, _)| *c == truth)
            .fold(self.base.at(point, in_bits, m), |acc, (_, d)| {
                acc.wrapping_add(*d)
            })
            & m
    }

    pub(crate) fn lower(&self, cx: &mut Context, probe: &Probe) -> Result<Expr, Error> {
        let w = probe.root_width;
        let m = probe.root_mask;
        let mut acc = self.base.lower(cx, probe)?;
        let mut test_exprs = Vec::with_capacity(self.tests.len());
        for t in &self.tests {
            let iv = &probe.inputs[t.input];
            let iw = iv.width;
            let full = mask(iv.in_bits);
            let lhs = if (t.mask & full) == full && iw.bits() <= 64 {
                iv.expr
            } else {
                let km = cx.constant(&BitVec::wrapping_from_u64(iw, t.mask))?;
                cx.and(iv.expr, km)?
            };
            let kv = cx.constant(&BitVec::wrapping_from_u64(iw, t.value))?;
            test_exprs.push(cx.cmp(CmpOp::Eq, lhs, kv)?);
        }

        for &(c, d) in &self.table {
            let mut cond: Option<Expr> = None;
            for (j, &te) in test_exprs.iter().enumerate() {
                let lit = if ((c >> j) & 1) == 1 { te } else { cx.not(te)? };
                cond = Some(match cond {
                    None => lit,
                    Some(a) => cx.and(a, lit)?,
                });
            }
            let Some(cond) = cond else {
                continue;
            };
            let wide = if w.bits() == 1 {
                cond
            } else {
                cx.zext(cond, w)?
            };
            let dm = d & m;
            acc = if dm == 1 {
                cx.add(acc, wide)?
            } else if dm == m {
                cx.sub(acc, wide)?
            } else {
                let kd = cx.constant(&BitVec::wrapping_from_u64(w, dm))?;
                let scaled = cx.mul(wide, kd)?;
                cx.add(acc, scaled)?
            };
        }
        Ok(acc)
    }
}

fn specials(bits: u32) -> Vec<u64> {
    let m = mask(bits);
    let top = 1u64 << (bits - 1);
    let mut out = Vec::new();
    for s in SPECIAL {
        for v in [s & m, !s & m, (top ^ s) & m] {
            if !out.contains(&v) {
                out.push(v);
            }
        }
    }
    out
}

/// Fit an affine sum around a pseudo-random base point (avoiding special zero/boundary points).
fn fit_random_base_sum(cx: &mut Context, probe: &mut Probe, check_points: usize) -> Option<Form> {
    let n = probe.n_inputs();
    if n == 0 || !probe.zero_is_legal() {
        return None;
    }
    let m = probe.root_mask;
    let in_bits: Vec<u32> = probe.inputs.iter().map(|v| v.in_bits).collect();
    if in_bits.iter().any(|&b| b == 0 || b > 64) {
        return None;
    }
    let base = probe.sample_point(1, 0x51);
    let fb = probe.eval(cx, &base)?;
    let mut terms: Vec<(usize, Term)> = Vec::new();
    for i in 0..n {
        let free = probe.inputs[i].free_mask;
        let mut weights = Vec::with_capacity(in_bits[i] as usize);
        for b in 0..in_bits[i] {
            if (free >> b) & 1 == 0 {
                weights.push(0);
                continue;
            }
            let mut p = base.clone();
            p[i] ^= 1u64 << b;
            let d = probe.eval(cx, &p)?.wrapping_sub(fb) & m;
            weights.push(if ((base[i] >> b) & 1) == 1 {
                d.wrapping_neg() & m
            } else {
                d
            });
        }
        match term_of(&weights, m) {
            Some(t) => terms.extend(t.map(|t| (i, t))),
            None => terms.extend(pieces_of(&weights, m).into_iter().map(|t| (i, t))),
        }
    }
    let partial = Form::Pieces { k: 0, terms };
    let k = fb.wrapping_sub(partial.at(&base, &in_bits, m)) & m;
    let Form::Pieces { terms, .. } = partial else {
        return None;
    };
    let sum = Form::Pieces { k, terms };
    for p in 0..check_points {
        let at = probe.sample_point(p as u64 + 2, 0x51);
        if probe.eval(cx, &at)? != sum.at(&at, &in_bits, m) {
            return None;
        }
    }
    Some(sum)
}

fn test_at(
    cx: &mut Context,
    probe: &mut Probe,
    base: &Form,
    others: &[u64],
    in_bits: &[u32],
    i: usize,
    s: u64,
) -> Option<WindowTest> {
    let m = probe.root_mask;
    let full = mask(in_bits[i]);
    let top = 1u64 << (in_bits[i] - 1);
    let mut chosen = None;
    for spare in [0, 1, top, top | 1] {
        let tm = full & !spare;
        let value = s & tm;
        let mut all = true;
        for extra in [0, 1, top, top | 1] {
            let mut p = others.to_vec();
            p[i] = value | (extra & spare);
            let res = probe.eval(cx, &p)?.wrapping_sub(base.at(&p, in_bits, m)) & m;
            if res == 0 {
                all = false;
                break;
            }
        }
        if all {
            chosen = Some(WindowTest {
                input: i,
                mask: tm,
                value,
            });
        }
    }
    chosen
}

fn with_tests(
    cx: &mut Context,
    probe: &mut Probe,
    base: Form,
    tests: Vec<WindowTest>,
    check_points: usize,
) -> Option<Corrected> {
    let n = probe.n_inputs();
    let m = probe.root_mask;
    let in_bits: Vec<u32> = probe.inputs.iter().map(|v| v.in_bits).collect();
    let mut form = Corrected {
        base,
        tests,
        table: Vec::new(),
    };

    let meeting = |form: &Corrected, probe: &Probe, c: u8, seed: u64| -> Option<Vec<u64>> {
        let mut point = probe.sample_point(seed, 0x77);
        for (j, t) in form.tests.iter().enumerate() {
            if ((c >> j) & 1) == 1 {
                let spare = mask(in_bits[t.input]) & !t.mask;
                point[t.input] = t.value | (point[t.input] & spare);
            }
        }
        (form.truth(&point, &in_bits) == c).then_some(point)
    };

    for c in 0..(1u8 << form.tests.len()) {
        let mut seen: Option<u64> = None;
        for p in 0..4u64 {
            let Some(point) = meeting(&form, probe, c, 0x1000 + p * 16 + u64::from(c)) else {
                continue;
            };
            let r = probe
                .eval(cx, &point)?
                .wrapping_sub(form.base.at(&point, &in_bits, m))
                & m;
            if seen.is_some_and(|s| s != r) {
                return None;
            }
            seen = Some(r);
        }
        if let Some(d) = seen.filter(|&d| d != 0) {
            form.table.push((c, d));
        }
    }

    for p in 0..check_points {
        let point = probe.sample_point(0x2000 + p as u64, 0x77);
        if probe.eval(cx, &point)? != form.at(&point, &in_bits, m) {
            return None;
        }
        for i in 0..n {
            for s in specials(in_bits[i]) {
                let mut q = point.clone();
                q[i] = probe.project(i, s);
                if probe.eval(cx, &q)? != form.at(&q, &in_bits, m) {
                    return None;
                }
            }
        }
        for c in 1..(1u8 << form.tests.len()) {
            if let Some(q) = meeting(&form, probe, c, 0x3000 + (p as u64) * 16 + u64::from(c))
                && probe.eval(cx, &q)? != form.at(&q, &in_bits, m)
            {
                return None;
            }
        }
    }
    Some(form)
}

/// Fit an initial corrected sum from special boundary values (or the plain random-base sum
/// ready for CEGIS counterexample refinement).
pub(crate) fn fit_initial(
    cx: &mut Context,
    probe: &mut Probe,
    max_tests: usize,
    check_points: usize,
) -> Option<Corrected> {
    let n = probe.n_inputs();
    if n == 0
        || max_tests == 0
        || !probe.zero_is_legal()
        || probe
            .inputs
            .iter()
            .any(|iv| iv.in_bits == 0 || iv.in_bits > 64 || iv.free_mask != mask(iv.in_bits))
    {
        return None;
    }
    let m = probe.root_mask;
    let in_bits: Vec<u32> = probe.inputs.iter().map(|v| v.in_bits).collect();
    let base = fit_random_base_sum(cx, probe, check_points)?;

    let mut tests: Vec<WindowTest> = Vec::new();
    for i in 0..n {
        for s in specials(in_bits[i]) {
            let rest = probe.sample_point((s as u32 as u64) ^ ((i as u64) << 40), 0x77);
            let mut p = rest.clone();
            p[i] = s;
            let res = probe.eval(cx, &p)?.wrapping_sub(base.at(&p, &in_bits, m)) & m;
            if res == 0 {
                continue;
            }
            if let Some(t) = test_at(cx, probe, &base, &rest, &in_bits, i, s)
                && !tests.contains(&t)
            {
                if tests.len() >= max_tests {
                    return None;
                }
                tests.push(t);
            }
        }
    }

    if tests.is_empty() {
        return Some(Corrected {
            base,
            tests: Vec::new(),
            table: Vec::new(),
        });
    }
    with_tests(cx, probe, base, tests, check_points)
}

/// Extract a single-input counterexample point aligned with `probe.inputs` from a prover `Model`.
pub(crate) fn model_to_point(probe: &Probe, model: &Model) -> Option<Vec<u64>> {
    let mut pt = vec![0u64; probe.n_inputs()];
    for (i, iv) in probe.inputs.iter().enumerate() {
        let bv = model
            .iter()
            .find_map(|(k, v)| (k == &iv.key).then_some(v))?;
        pt[i] = bv.limbs()[0] & mask(iv.in_bits);
    }
    Some(pt)
}

/// CEGIS refinement: given a prover counterexample `cex` where `form` disagrees with `probe`,
/// identify the single input window `(x[i] & held) == (cex[i] & held)` where flipping any bit in
/// `held` changes the error, append it, and refit the correction table.
pub(crate) fn refine(
    cx: &mut Context,
    probe: &mut Probe,
    form: &Corrected,
    cex: &[u64],
    max_tests: usize,
    check_points: usize,
) -> Option<Corrected> {
    if form.tests.len() >= max_tests {
        return None;
    }
    let m = probe.root_mask;
    let in_bits: Vec<u32> = probe.inputs.iter().map(|v| v.in_bits).collect();
    let e0 = probe.eval(cx, cex)?.wrapping_sub(form.at(cex, &in_bits, m)) & m;
    if e0 == 0 {
        return None;
    }
    let mut tested: Option<WindowTest> = None;
    for (i, &bits) in in_bits.iter().enumerate() {
        let mut held = 0u64;
        for b in 0..bits {
            let mut p = cex.to_vec();
            p[i] ^= 1u64 << b;
            let err = probe.eval(cx, &p)?.wrapping_sub(form.at(&p, &in_bits, m)) & m;
            if err != e0 {
                held |= 1u64 << b;
            }
        }
        if held == 0 {
            continue;
        }
        if tested.is_some() {
            return None;
        }
        tested = Some(WindowTest {
            input: i,
            mask: held,
            value: cex[i] & held,
        });
    }
    let test = tested?;
    if form.tests.contains(&test) {
        return None;
    }
    let mut tests = form.tests.clone();
    tests.push(test);
    with_tests(cx, probe, form.base.clone(), tests, check_points)
}
