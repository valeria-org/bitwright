//! Grey-box `{0, 1}` range-conjunction recovery over `1..=3` inputs (`8..=64` bits),
//! bisecting flips of one tested input against sums of DAG subexpressions independent of it.

use std::collections::{BTreeMap, BTreeSet};

use crate::error::Error;
use crate::expr::{Context, Expr, OpCode};
use crate::hash::IdMap;
use crate::{BitVec, Width};

use super::probe::{Probe, mask, resize_expr};

const SAMPLES: u64 = 16;
const FIRST: usize = 8;
const MORE_SAMPLES: u64 = 64;
const FRESH: u64 = 64;
const MAX_CONSTS: usize = 48;
const STEPS: u32 = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Rel {
    Ge,
    Lt,
    Ne,
    Eq,
}

impl Rel {
    fn holds(self, x: u64, b: u64) -> bool {
        match self {
            Rel::Lt => x < b,
            Rel::Ge => x >= b,
            Rel::Eq => x == b,
            Rel::Ne => x != b,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Bound {
    parts: Vec<usize>,
    c: u64,
}

impl Bound {
    fn at(&self, pv: &[u64], m: u64) -> u64 {
        self.parts
            .iter()
            .fold(self.c, |acc, &p| acc.wrapping_add(pv[p]))
            & m
    }
}

/// A recovered conjunction of unsigned range/equality tests over one input `x` and
/// DAG `part_ids` independent of `x`.
#[derive(Clone, Debug)]
pub(crate) struct RangeForm {
    x: usize,
    m: u64,
    part_ids: Vec<u32>,
    lits: Vec<(Rel, Bound)>,
}

impl RangeForm {
    fn holds(&self, x: u64, pv: &[u64]) -> bool {
        self.lits
            .iter()
            .all(|(rel, b)| rel.holds(x, b.at(pv, self.m)))
    }
}

struct SliceProbe {
    point: Vec<u64>,
    x: usize,
    m: u64,
    seen: BTreeMap<u64, u64>,
}

impl SliceProbe {
    fn at(&mut self, cx: &mut Context, probe: &mut Probe, x: u64) -> Option<u64> {
        let x = x & self.m;
        if let Some(&v) = self.seen.get(&x) {
            return Some(v);
        }
        self.point[self.x] = x;
        let v = probe.eval(cx, &self.point)?;
        self.seen.insert(x, v);
        Some(v)
    }

    fn flips(
        &mut self,
        cx: &mut Context,
        probe: &mut Probe,
        a: u64,
        b: u64,
        out: &mut BTreeSet<u64>,
    ) -> Option<()> {
        let (mut lo, mut hi) = (a, b);
        let ga = self.at(cx, probe, a)?;
        for _ in 0..STEPS {
            if hi - lo <= 1 {
                break;
            }
            let mid = lo + (hi - lo) / 2;
            if self.at(cx, probe, mid)? == ga {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        out.insert(hi);
        if hi < b && self.at(cx, probe, hi + 1)? != self.at(cx, probe, hi)? {
            out.insert(hi + 1);
            if self.at(cx, probe, hi + 1)? != self.at(cx, probe, b)? {
                self.flips(cx, probe, hi + 1, b, out)?;
            }
        }
        Some(())
    }
}

fn seeds(pv: &[u64], consts: &[u64], offsets: &[u64], pairs: bool, m: u64) -> Vec<u64> {
    let top = m ^ (m >> 1);
    let mut out = vec![0, 1, m, top, top.wrapping_sub(1)];
    for &k in consts {
        out.extend([k, k.wrapping_neg()]);
    }
    for (i, &p) in pv.iter().enumerate() {
        out.push(p);
        out.extend(offsets.iter().map(|&k| p.wrapping_add(k)));
        if pairs {
            for &q in &pv[i + 1..] {
                let s = p.wrapping_add(q);
                out.push(s);
                out.extend(offsets.iter().map(|&k| s.wrapping_add(k)));
            }
        }
    }
    for v in &mut out {
        *v &= m;
    }
    out.sort_unstable();
    out.dedup();
    out
}

fn sample_flips(
    cx: &mut Context,
    probe: &mut Probe,
    sp: &mut SliceProbe,
    seeds: &[u64],
) -> Option<BTreeSet<u64>> {
    let mut out = BTreeSet::new();
    let mut prev: Option<(u64, u64)> = None;
    for &s in seeds {
        let g = sp.at(cx, probe, s)?;
        if g > 1 {
            return None;
        }
        let m = sp.m;
        let next = s.wrapping_add(1) & m;
        for n in [s.wrapping_sub(1) & m, next] {
            if sp.at(cx, probe, n)? != g {
                out.insert(if n == next { n } else { s });
            }
        }
        if let Some((p, gp)) = prev
            && gp != g
        {
            sp.flips(cx, probe, p, s, &mut out)?;
        }
        prev = Some((s, g));
    }
    Some(out)
}

fn fit_bounds(flips: &[(Vec<u64>, BTreeSet<u64>)], n_parts: usize, m: u64) -> Vec<Bound> {
    let mut combos: Vec<Vec<usize>> = vec![Vec::new()];
    for i in 0..n_parts {
        combos.push(vec![i]);
        for j in i + 1..n_parts {
            combos.push(vec![i, j]);
        }
    }
    let mut counts: BTreeMap<Bound, usize> = BTreeMap::new();
    for (pv, fl) in flips {
        let mut here: BTreeSet<Bound> = BTreeSet::new();
        for combo in &combos {
            let sum = combo.iter().fold(0u64, |a, &p| a.wrapping_add(pv[p]));
            for &b in fl {
                here.insert(Bound {
                    parts: combo.clone(),
                    c: b.wrapping_sub(sum) & m,
                });
            }
        }
        for b in here {
            *counts.entry(b).or_default() += 1;
        }
    }
    let mut out: Vec<(usize, Bound)> = counts
        .into_iter()
        .filter(|&(_, n)| n >= 2)
        .map(|(b, n)| (n, b))
        .collect();
    out.sort_by(|a, b| {
        b.0.cmp(&a.0)
            .then(a.1.parts.len().cmp(&b.1.parts.len()))
            .then(a.1.parts.cmp(&b.1.parts))
            .then(a.1.c.cmp(&b.1.c))
    });
    out.into_iter().map(|(_, b)| b).collect()
}

fn learn(points: &[(u64, Vec<u64>, bool)], bounds: &[Bound], m: u64) -> Option<Vec<(Rel, Bound)>> {
    let mut lits: Vec<(Rel, Bound)> = Vec::new();
    for b in bounds {
        for rel in [Rel::Ge, Rel::Lt, Rel::Ne, Rel::Eq] {
            if points
                .iter()
                .filter(|p| p.2)
                .all(|(x, pv, _)| rel.holds(*x, b.at(pv, m)))
            {
                lits.push((rel, b.clone()));
            }
        }
    }
    let rejects = |lits: &[(Rel, Bound)]| {
        points
            .iter()
            .filter(|p| !p.2)
            .all(|(x, pv, _)| lits.iter().any(|(rel, b)| !rel.holds(*x, b.at(pv, m))))
    };
    if !points.iter().any(|p| p.2) || !rejects(&lits) {
        return None;
    }
    let mut k = lits.len();
    while k > 0 {
        k -= 1;
        let mut fewer = lits.clone();
        fewer.remove(k);
        if rejects(&fewer) {
            lits = fewer;
        }
    }
    lits.sort_by_key(|(r, _)| *r);
    Some(lits)
}

fn fit_over(
    cx: &mut Context,
    probe: &mut Probe,
    x: usize,
    w: u32,
    max_parts: usize,
    max_bounds: usize,
) -> Option<(RangeForm, usize)> {
    let m = mask(w);
    let x_id = probe.inputs[x].id;

    // Identify nodes that read `x`, and width-`w` non-constant nodes independent of `x` that feed
    // a node reading `x` (`parts`), plus constants in the DAG (`consts`).
    let mut reads = IdMap::<u32, bool>::default();
    let mut part_ids: Vec<u32> = Vec::new();
    let mut consts: Vec<u64> = Vec::new();

    for &id in &probe.order {
        let n = cx.node(id);
        let r = match n.op {
            OpCode::Sym => id == x_id,
            OpCode::Const => {
                let cv = cx.const_val(id)?;
                if cv.width().bits() > 64 {
                    return None;
                }
                consts.push(cv.limbs()[0] & m);
                false
            }
            _ => {
                let r = n
                    .children()
                    .any(|c| reads.get(&c).copied().unwrap_or(false));
                if r {
                    for c in n.children() {
                        if !reads.get(&c).copied().unwrap_or(false)
                            && !cx.is_const(c)
                            && u32::from(cx.wid(c)) == w
                            && !part_ids.contains(&c)
                        {
                            part_ids.push(c);
                        }
                    }
                }
                r
            }
        };
        reads.insert(id, r);
    }

    consts.sort_unstable();
    consts.dedup();
    if part_ids.len() > max_parts || consts.len() > MAX_CONSTS {
        return None;
    }

    let make_slice =
        |cx: &mut Context, probe: &mut Probe, s: u64| -> Option<(SliceProbe, Vec<u64>)> {
            let point = probe.sample_point(s.wrapping_add(0x5a17), 0);
            let pv = if part_ids.is_empty() {
                Vec::new()
            } else {
                probe.eval_node_ids(cx, &part_ids, &point)?
            };
            Some((
                SliceProbe {
                    point,
                    x,
                    m,
                    seen: BTreeMap::new(),
                },
                pv,
            ))
        };

    let mut slices: Vec<(SliceProbe, Vec<u64>)> = Vec::new();
    for s in 0..SAMPLES {
        slices.push(make_slice(cx, probe, s)?);
    }

    let mut flips: Vec<(Vec<u64>, BTreeSet<u64>)> = Vec::new();
    for (k, (sp, pv)) in slices.iter_mut().enumerate() {
        if k == FIRST && flips.iter().all(|(_, fl)| fl.is_empty()) {
            return None;
        }
        let sd = seeds(pv, &consts, &consts, false, m);
        flips.push((pv.clone(), sample_flips(cx, probe, sp, &sd)?));
    }

    let first = fit_bounds(&flips, part_ids.len(), m);
    if first.is_empty() {
        return None;
    }

    for s in SAMPLES..MORE_SAMPLES {
        let (sp, pv) = make_slice(cx, probe, s)?;
        flips.push((pv.clone(), BTreeSet::new()));
        slices.push((sp, pv));
    }

    let mut offsets: Vec<u64> = first.iter().map(|b| b.c).collect();
    offsets.sort_unstable();
    offsets.dedup();
    offsets.truncate(MAX_CONSTS);

    for ((sp, pv), (_, fl)) in slices.iter_mut().zip(&mut flips) {
        let sd = seeds(pv, &[], &offsets, true, m);
        fl.extend(sample_flips(cx, probe, sp, &sd)?);
    }

    let mut bounds = fit_bounds(&flips, part_ids.len(), m);
    if bounds.is_empty() {
        return None;
    }
    bounds.truncate(4 * max_bounds.max(1));

    let mut points: Vec<(u64, Vec<u64>, bool)> = Vec::new();
    for (sp, pv) in &mut slices {
        let near: Vec<u64> = bounds
            .iter()
            .flat_map(|b| {
                let v = b.at(pv, m);
                [v.wrapping_sub(1) & m, v, v.wrapping_add(1) & m]
            })
            .collect();
        for xv in near {
            sp.at(cx, probe, xv)?;
        }
        for (&xv, &g) in &sp.seen {
            if g > 1 {
                return None;
            }
            points.push((xv, pv.clone(), g == 1));
        }
    }
    points.sort_unstable();
    let lits = learn(&points, &bounds, m)?;
    if lits.len() > max_bounds {
        return None;
    }

    let mut used: Vec<usize> = lits
        .iter()
        .flat_map(|(_, b)| b.parts.iter().copied())
        .collect();
    used.sort_unstable();
    used.dedup();
    let renumber = |p: usize| used.iter().position(|&u| u == p).unwrap_or(0);

    let used_part_ids: Vec<u32> = used.iter().map(|&p| part_ids[p]).collect();
    let form = RangeForm {
        x,
        m,
        part_ids: used_part_ids.clone(),
        lits: lits
            .into_iter()
            .map(|(r, b)| {
                (
                    r,
                    Bound {
                        parts: b.parts.iter().map(|&p| renumber(p)).collect(),
                        c: b.c,
                    },
                )
            })
            .collect(),
    };

    // Fresh point and bound-adjacent verification.
    let mut fresh_checked = 0usize;
    for s in 0..FRESH {
        let mut pt = probe.sample_point(s.wrapping_add(0x7e57), 0);
        let pv = if used_part_ids.is_empty() {
            Vec::new()
        } else {
            probe.eval_node_ids(cx, &used_part_ids, &pt)?
        };
        let mut xs = vec![pt[x] & m];
        for (_, b) in &form.lits {
            let v = b.at(&pv, m);
            xs.extend([v.wrapping_sub(1) & m, v, v.wrapping_add(1) & m]);
        }
        for xv in xs {
            pt[x] = xv;
            let g = probe.eval(cx, &pt)?;
            if g != u64::from(form.holds(xv, &pv)) {
                return None;
            }
            fresh_checked += 1;
        }
    }

    Some((form, fresh_checked))
}

/// Attempt to fit a range-conjunction test over one of `probe`'s `1..=3` inputs (`8..=64` bits).
pub(crate) fn fit_candidates(
    cx: &mut Context,
    probe: &mut Probe,
    max_parts: usize,
    max_bounds: usize,
) -> Vec<(RangeForm, usize)> {
    let mut out = Vec::new();
    let n = probe.n_inputs();
    if !(1..=3).contains(&n) || !probe.zero_is_legal() {
        return out;
    }
    // Quick `{0, 1}` output screen.
    for s in 0..8u64 {
        let pt = probe.sample_point(s, 0x9a49);
        match probe.eval(cx, &pt) {
            Some(v) if v <= 1 => {}
            _ => return out,
        }
    }
    for x in 0..n {
        let iv = &probe.inputs[x];
        let w = u32::from(iv.width.bits());
        if !(8..=64).contains(&w) || iv.free_mask != mask(w) {
            continue;
        }
        if let Some(found) = fit_over(cx, probe, x, w, max_parts, max_bounds) {
            out.push(found);
        }
    }
    out
}

pub(crate) fn lower(cx: &mut Context, probe: &Probe, form: &RangeForm) -> Result<Expr, Error> {
    let x_expr = probe.inputs[form.x].expr;
    let xw: Width = probe.inputs[form.x].width;
    let mut all: Option<Expr> = None;
    for (rel, b) in &form.lits {
        let mut bound = cx.constant(&BitVec::wrapping_from_u64(xw, b.c))?;
        for &p in &b.parts {
            let pe = cx.handle(form.part_ids[p]);
            bound = cx.add(bound, pe)?;
        }
        let test = match rel {
            Rel::Lt => cx.ult(x_expr, bound)?,
            Rel::Ge => cx.ule(bound, x_expr)?,
            Rel::Eq => cx.eq(x_expr, bound)?,
            Rel::Ne => cx.ne(x_expr, bound)?,
        };
        all = Some(match all {
            None => test,
            Some(a) => cx.and(a, test)?,
        });
    }
    let pred = all.expect("non-empty range literals");
    resize_expr(cx, pred, probe.root_width)
}
