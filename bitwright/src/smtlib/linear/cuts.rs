//! Integer rounding cuts from a feasible tableau. Record the literals
//! whose bounds justify each cut. The implication is local to one
//! SAT instance and survives backtracking over its premises.

use super::super::super::number::gcd;
use super::{Bound, Number, Result, Row, Tableau, Value, Work};
use crate::prove::sat::Lit;

struct Cut {
    reasons: Vec<Lit>,
    terms: Vec<(u32, Number)>,
    rhs: i128,
    current: i128,
    depth: i128,
    weight: i128,
}

impl Tableau {
    /// Let y be an integer basic variable whose current value is
    /// fractional. D clears the denominators of its row. For each
    /// nonbasic variable with nonintegral coefficient, write
    /// x = b + sign * t at its active integral bound b, with t >= 0.
    /// Then sum(r_i * t_i) = k (mod D), where r_i is the residue of
    /// D * coefficient * sign and k is the residue of -D * y_current.
    ///
    /// Choose the cheaper of r_i and r_i-D as the representative for
    /// each coefficient. The resulting signed sum must be at least k
    /// or at most -(D-k). In either case
    ///   sum(min(r_i*(D-k), (D-r_i)*k) * t_i) >= k*(D-k).
    /// Round the last inequality inward by the gcd of its weights.
    fn cut(&self, row: &Row) -> Option<Cut> {
        let v = self.values[row.basic].a;
        if v.den == 1 {
            return None;
        }
        let mut d = v.den;
        for &(_, c) in &row.terms {
            d = d.checked_mul(c.den / gcd(c.den, d))?;
            if d > 1_000_000 {
                return None;
            }
        }
        let k = d - v.num.rem_euclid(v.den) * (d / v.den);
        let mut reasons = Vec::new();
        let mut weights = Vec::new();
        let mut g = 0;
        for &(x, c) in &row.terms {
            let value = self.values[x];
            if value.a.den != 1 || value.b != Number::ZERO {
                return None;
            }
            if c.den == 1 {
                continue;
            }
            // Dropping a fixed term from the sum uses BOTH bounds.
            // A one-sided term uses the sign supplied by its tight bound.
            let [upper, lower] = self.bounds[x].map(|b| {
                if let Some(l) = b
                    && l.value == value
                {
                    reasons.push(l.reason);
                    true
                } else {
                    false
                }
            });
            let sign = match (lower, upper) {
                (true, true) => continue,
                (true, false) => 1,
                (false, true) => -1,
                (false, false) => return None,
            };
            let r = (sign * c.num.rem_euclid(c.den)).rem_euclid(c.den) * (d / c.den);
            let weight = (r * (d - k)).min((d - r) * k);
            g = gcd(g, weight);
            weights.push((x, sign * weight));
        }
        // Every fractional term fixed is an immediate contradiction.
        let g = g.max(1);
        let depth = (k * (d - k) + g - 1) / g;
        let mut current = 0i128;
        let mut weight = 0;
        let mut terms = Vec::new();
        for (x, w) in weights {
            let w = w / g;
            weight += w.abs();
            current = current.checked_add(w.checked_mul(self.values[x].a.num)?)?;
            terms.push((u32::try_from(x).ok()?, Number::integer(w)));
        }
        Some(Cut {
            reasons,
            terms,
            current,
            rhs: current.checked_add(depth)?,
            depth,
            weight,
        })
    }

    pub(in super::super) fn strengthen(
        &mut self,
        work: &mut Work<'_>,
    ) -> Result<Option<(Bound, Vec<Lit>)>> {
        let mut best: Option<Cut> = None;
        for row in &self.rows {
            work.charge(row.terms.len())?;
            if let Some(cut) = self.cut(row)
                && best
                    .as_ref()
                    .is_none_or(|b| cut.depth * b.weight > b.depth * cut.weight)
            {
                best = Some(cut);
            }
        }
        let Some(cut) = best else {
            return Ok(None);
        };
        let v = self.add_row(&cut.terms);
        self.values[v] = Value {
            a: Number::integer(cut.current),
            b: Number::ZERO,
        };
        Ok(Some((
            Bound::new(v, true, Number::integer(cut.rhs), false),
            cut.reasons,
        )))
    }
}

#[cfg(test)]
mod tests {
    use super::super::Limit;
    use super::*;
    use crate::testutil::Rng;

    #[test]
    fn integer_cuts_keep_all_grid_points_and_remove_the_fractional_origin() {
        let mut rng = Rng(211703);
        let mut checked = 0;
        for _ in 0..2000 {
            let mut tab = Tableau::new(4);
            let d = 2 + rng.below(11) as i128;
            let mut terms = Vec::new();
            let mut origin = [0; 3];
            let mut moves = [0; 3];
            let mut num = 0;
            let mut coeffs = [0; 3];
            for i in 0..3 {
                let x = rng.below(9) as i128 - 4;
                let c = (1 + rng.below(11) as i128) * if rng.below(2) == 0 { -1 } else { 1 };
                let value = Value {
                    a: Number::integer(x),
                    b: Number::ZERO,
                };
                tab.values[i] = value;
                let dir = rng.below(3) as i128 - 1;
                let upper = Some(Limit {
                    value,
                    reason: Lit::pos(2 * i as u32),
                });
                let lower = Some(Limit {
                    value,
                    reason: Lit::neg(2 * i as u32 + 1),
                });
                if dir <= 0 {
                    tab.bounds[i][0] = upper;
                }
                if dir >= 0 {
                    tab.bounds[i][1] = lower;
                }
                terms.push((i, Number::new(c, d)));
                num += c * x;
                origin[i] = x;
                moves[i] = dir;
                coeffs[i] = c;
            }
            if num % d == 0 {
                continue;
            }
            tab.values[3].a = Number::new(num, d);
            let cut = tab.cut(&Row { basic: 3, terms }).unwrap();
            let holds = |x: [i128; 3]| {
                cut.terms
                    .iter()
                    .map(|&(i, c)| c.num * x[i as usize])
                    .sum::<i128>()
                    >= cut.rhs
            };
            assert!(!holds(origin));
            for k in 0..216 {
                let x =
                    std::array::from_fn(|i| origin[i] + moves[i] * (k / 6i128.pow(i as u32) % 6));
                if (0..3).map(|i| x[i] * coeffs[i]).sum::<i128>() % d == 0 {
                    assert!(holds(x));
                }
            }
            // Independently vary all three coordinates in both
            // directions. Only the recorded premises may limit them.
            for k in 0..125 {
                let x: [i128; 3] =
                    std::array::from_fn(|i| origin[i] + (k / 5i128.pow(i as u32) % 5) - 2);
                if (0..3).map(|i| x[i] * coeffs[i]).sum::<i128>() % d != 0 {
                    continue;
                }
                let active = cut.reasons.iter().all(|l| {
                    let i = (l.var() / 2) as usize;
                    let side = (l.var() % 2) as usize;
                    assert_eq!(l.is_neg(), side == 1);
                    assert_eq!(tab.bounds[i][side].unwrap().reason, *l);
                    if side == 1 {
                        x[i] >= origin[i]
                    } else {
                        x[i] <= origin[i]
                    }
                });
                assert!(!active || holds(x));
            }
            checked += 1;
        }
        assert!(checked > 1200);
    }
}
