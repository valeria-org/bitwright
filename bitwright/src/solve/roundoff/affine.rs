//! Necessary linear inequalities for bounded floating-point comparisons.
//!
//! Normalize each original variable to lie in [-1,1]. Retain a row only
//! if its exact polynomial is affine, with outward rounding for both the
//! floating operation errors and coefficient conversion. A floating-point
//! search can suggest a model or dual weights. The only refutation here
//! is an exact integer check of a nonnegative weighted sum of the rows.

use super::{Bound, Counter, Factor, FpFormat, FpOp, Key, Mag, Proof, RoundingMode, Test, Trial};
use crate::BitVec;
use crate::solve::slacks::{self, Guess};

const LIMIT: usize = 24;
const PRECISION: i32 = 34;

#[derive(Default)]
struct BoxRows {
    // The value of the word at a key, divided by 2^scale.
    columns: Vec<(Key, i32)>,
    // Column zero is the constant and each row must be nonnegative.
    rows: Vec<[i64; LIMIT + 1]>,
}

impl BoxRows {
    fn column(&mut self, proof: &Proof<'_, '_, '_>, key: Key) -> Option<(usize, i32)> {
        if let Some(i) = self.columns.iter().position(|&(k, _)| k == key) {
            return Some((i + 1, self.columns[i].1));
        }
        let [lo, hi] = *proof.limits.get(&key)?;
        let abs = lo?.max(hi?);
        if abs == Mag::ZERO || self.columns.len() == LIMIT {
            return None;
        }
        let scale = abs.top + 1;
        self.columns.push((key, scale));
        Some((self.columns.len(), scale))
    }

    fn push(
        &mut self,
        proof: &Proof<'_, '_, '_>,
        a: &Bound,
        (negative, limit): (bool, Mag),
        reverse: bool,
    ) -> Option<()> {
        // For P(x) + e <= k, k - P(x) + |e| must be nonnegative.
        // Reversing the comparison negates only k - P(x).
        let mut terms = vec![(0, negative ^ reverse, limit), (0, false, a.error)];
        for term in &a.terms {
            let mut variable = None;
            let mut scalar = None;
            for x in &term.factors {
                match *x {
                    Factor::Term(k) if variable.is_none() => variable = Some(k),
                    Factor::Literal(c) if scalar.is_none() => scalar = Some(c),
                    _ => return None,
                }
            }
            let (i, scale) = if let Some(key) = variable {
                self.column(proof, key)?
            } else {
                (0, 0)
            };
            let mut c = scalar.unwrap_or(Mag::power(0));
            if c == Mag::ZERO {
                continue;
            }
            c.top += scale;
            terms.push((i, term.neg == reverse, c));
        }
        let top = terms.iter().map(|t| t.2.top).max()?;
        let mut row = [0; LIMIT + 1];
        for (i, neg, c) in terms {
            if c == Mag::ZERO {
                continue;
            }
            // Since |x| <= 1, dropping the fractional part of a
            // coefficient costs at most one unit of slack in this row.
            let shift = (63 - PRECISION + top - c.top) as u32;
            let n = c.sig.checked_shr(shift).unwrap_or(0) as i64;
            row[i] += if neg { -n } else { n };
            row[0] += i64::from(c.sig.trailing_zeros() < shift);
        }
        self.rows.push(row);
        Some(())
    }

    fn refutes(&self, weights: &[(usize, f64)]) -> bool {
        // We check the resulting integer combination irrespective of
        // how accurate the heuristic was. Each coefficient uses at most
        // 41 bits (at most 34 summands, each below 2^35). We add at most
        // 25 rows with 41-bit nonnegative weights into i128.
        let max = weights.iter().map(|&(_, w)| w).fold(0., f64::max);
        if !max.is_finite() || max <= 0. || weights.len() > LIMIT + 1 {
            return false;
        }
        let mut sums = [0i128; LIMIT + 1];
        for &(i, w) in weights {
            if !(0.0..=max).contains(&w) {
                return false;
            }
            let multiplier = ((w / max) * ((1u64 << 40) as f64)).round() as i128;
            for (dst, &v) in sums.iter_mut().zip(&self.rows[i]) {
                *dst += multiplier * i128::from(v);
            }
        }
        // Even at its maximum on the entire box, the sum is negative.
        sums[0] + sums[1..].iter().map(|v| v.abs()).sum::<i128>() < 0
    }

    fn point(&self, proof: &Proof<'_, '_, '_>, p: &[f64]) -> Option<Trial> {
        let mut model = Vec::new();
        for (i, &((id, f), power)) in self.columns.iter().enumerate() {
            let sym = proof.cx.symbol_id(proof.cx.handle(id)).ok()??;
            let key = proof.cx.symbol_key(sym)?.clone();
            let x = p[i + 1] * 2f64.powi(power);
            if !x.is_finite() {
                return None;
            }
            let value = FpFormat::F64
                .convert(f, RoundingMode::Rne, &BitVec::from_f64(x))
                .ok()?;
            model.push((key, value))
        }
        Some(Trial::Candidate(model))
    }
}

pub(super) fn attempt(
    proof: &mut Proof<'_, '_, '_>,
    tests: &[Test],
    pairs: &[(Key, Key)],
) -> Option<Trial> {
    if tests.len() + pairs.len() < 3 || tests.len() > 128 {
        return None;
    }
    let mut system = BoxRows::default();
    for t in tests {
        let Some(a) = proof.value(t.key, 0) else {
            continue;
        };
        proof
            .meter
            .charge(Counter::PassWork, 1 + a.terms.len() as u64)
            .ok()?;
        let k = (t.negative ^ t.flip, t.limit);
        if t.op == FpOp::Eq {
            if t.asserted {
                system.push(proof, &a, k, false);
                system.push(proof, &a, k, true);
            }
        } else {
            system.push(proof, &a, k, t.flip == t.asserted);
        }
    }
    for &(lhs, rhs) in pairs {
        // Both bounds certify finiteness. Compare their real values
        // directly, without introducing a rounded floating subtraction.
        // Negating the polynomial preserves its absolute error. Summing
        // the two expressions adds both errors even after cancellation.
        let Some(a) = proof.value(lhs, 0) else {
            continue;
        };
        let Some(mut b) = proof.value(rhs, 0) else {
            continue;
        };
        proof
            .meter
            .charge(
                Counter::PassWork,
                (1 + a.terms.len() + b.terms.len() + a.terms.len() * b.terms.len()) as u64,
            )
            .ok()?;
        for term in &mut b.terms {
            term.neg = !term.neg;
        }
        if let Some(delta) = a.sum(b) {
            system.push(proof, &delta, (false, Mag::ZERO), false);
        }
    }
    let n = system.columns.len() + 1;
    if n <= 1 || system.rows.len() < n {
        return None;
    }
    // Aim inside each half-space when generating a model. Never include
    // this extra margin in the independent refutation check.
    let m = system
        .rows
        .iter()
        .map(|row| {
            let mut r = vec![0.0; n + 1];
            let unit = (1u64 << PRECISION) as f64;
            for i in 1..n {
                r[i] = row[i] as f64 / unit
            }
            r[n] = row[0] as f64 / unit - 1e-5;
            r
        })
        .collect();
    match slacks::guess(m, n, |cost| {
        proof
            .meter
            .charge(Counter::PassWork, cost as u64)
            .map(|_| true)
    })
    .ok()??
    {
        Guess::Point(point) => system.point(proof, &point),
        Guess::Weights(weights) => {
            proof.meter.deadline_now().ok()?;
            system.refutes(&weights).then_some(Trial::Conflict)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Context, Error, prove};

    #[test]
    fn comparing_two_terms_needs_finite_inputs_and_both_rounding_errors() -> Result<(), Error> {
        let f = FpFormat::F32;
        let mut cx = Context::new();
        let x = cx.symbol("x", f.width())?;
        let y = cx.symbol("y", f.width())?;
        let d = cx.symbol("d", f.width())?;
        let mut bounds = Vec::new();
        for (u, k) in [(x, 16.0), (y, 16.0), (d, 4.0)] {
            let lo = cx.constant(&BitVec::from_f32(-k))?;
            let hi = cx.constant(&BitVec::from_f32(k))?;
            bounds.push(cx.fp(FpOp::Le, f, &[lo, u])?);
            bounds.push(cx.fp(FpOp::Le, f, &[u, hi])?);
        }
        let lo = cx.constant(&BitVec::from_f32(-17.0))?;
        let hi = cx.constant(&BitVec::from_f32(17.0))?;
        let at = cx.constant(&BitVec::from_f32(16.0))?;
        for mode in RoundingMode::ALL {
            let diff = cx.fp_sub(f, mode, x, y)?;
            let sum = cx.fp(FpOp::Add(mode), f, &[y, d])?;
            let le = cx.fp(FpOp::Le, f, &[diff, d])?;
            let ge = cx.fp(FpOp::Le, f, &[d, diff])?;
            let eq = cx.fp(FpOp::Eq, f, &[diff, d])?;
            let lt = cx.fp(FpOp::Lt, f, &[diff, d])?;
            let gt = cx.fp(FpOp::Lt, f, &[d, diff])?;
            let not_lt = cx.not(lt)?;
            let not_gt = cx.not(gt)?;
            let low = cx.fp(FpOp::Lt, f, &[sum, lo])?;
            let high = cx.fp(FpOp::Lt, f, &[hi, sum])?;
            let boundary = cx.fp(FpOp::Le, f, &[at, sum])?;
            let check = |start, pair, goal| {
                let mut roots = bounds[start..].to_vec();
                roots.extend([pair, goal]);
                super::super::conflict(&cx, &roots, &mut prove::Config::default(), None)
            };
            for (p, g) in [
                (le, low),
                (not_gt, low),
                (ge, high),
                (not_lt, high),
                (eq, low),
                (eq, high),
            ] {
                assert!(check(0, p, g));
            }
            // Either infinity or a NaN may now satisfy a negated predicate.
            assert!(!check(2, not_lt, high));
            assert!(!check(2, not_gt, low));
            // x = y = 16 and d = 0 reaches the endpoint exactly.
            assert!(!check(0, eq, boundary));
            assert!(!check(0, ge, low));
            assert!(!check(0, le, high));
        }
        Ok(())
    }
}
