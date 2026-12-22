//! Try rational points on disjoint diagonal quadrics. If a form has
//! c_i * (k_i*x_i + b_i)^2 summing to B, any unit vector u gives a
//! corresponding point x_i = (sqrt(B/c_i)*u_i - b_i)/k_i. We require
//! exact rational radii. These proposals never constrain the search.

use super::{IdSet, Number, Result, sqrt};

struct Axis {
    id: u32,
    center: Number,
    radius: Number,
}

#[derive(Default)]
pub(super) struct Directions {
    groups: Vec<Vec<Axis>>,
    used: IdSet<u32>,
}

impl Directions {
    pub(super) fn record(&mut self, bound: Number, terms: &[(u32, Number, Number, Number)]) {
        if !(2..=64).contains(&terms.len()) || self.groups.len() >= 256 {
            return;
        }
        let axis = |&(id, k, b, weight): &(u32, Number, Number, Number)| {
            if self.used.contains(&id) {
                return None;
            }
            Some(Axis {
                id,
                center: b.negate().ok()?.divide(k).ok()?,
                radius: sqrt(bound.divide(weight).ok()?)?.divide(k).ok()?,
            })
        };
        let Some(mut group) = terms.iter().map(axis).collect::<Option<Vec<_>>>() else {
            return;
        };
        group.sort_unstable_by_key(|a| a.id);
        if group.windows(2).any(|p| p[0].id == p[1].id) {
            return;
        }
        self.used.extend(group.iter().map(|a| a.id));
        self.groups.push(group);
    }

    pub(super) fn is_empty(&self) -> bool {
        self.groups.is_empty()
    }

    /// Vary the direction between groups of the same dimension so that
    /// linked equations can have a nonzero difference between points.
    pub(super) fn assign(&self, values: &mut [Number], trial: u32) -> Result<()> {
        let mut counts = [0usize; 65];
        for group in &self.groups {
            let d = group.len();
            let index = counts[d];
            counts[d] += 1;
            for a in group {
                values[a.id as usize] = a.center;
            }
            let mut set = |j: usize, u: Number| -> Result<()> {
                let a = &group[j % d];
                values[a.id as usize] = a.center.add_product(a.radius, u)?;
                Ok(())
            };
            let sign = |mask: usize| if mask & 1 == 0 { 1 } else { -1 };
            match trial {
                // Signed coordinate directions, then distribute the
                // squared norm evenly over four consecutive coordinates.
                0 if index < 2 * d || d < 4 => set(index, Number::integer(sign(index / d)))?,
                0 => {
                    let i = index - 2 * d;
                    for k in 0..4 {
                        set(4 * (i / 16) + k, Number::new(sign(i >> k), 2))?;
                    }
                }
                // Rotate adjacent coordinates using a 3-4-5 triangle.
                1 => {
                    set(index, Number::new(3 * sign(index / d), 5))?;
                    set(index + 1, Number::new(4 * sign(index / d / 2), 5))?;
                }
                // Generate more planar directions with the corresponding
                // double-angle rotation. Limit denominator growth.
                2 => {
                    let (mut x, mut y) = (Number::ONE, Number::ZERO);
                    let (c, s) = (Number::new(7, 25), Number::new(24, 25));
                    for _ in 0..index % 5 {
                        (x, y) = (
                            x.times(c)?.add_product(y, s.negate()?)?,
                            x.times(s)?.add_product(y, c)?,
                        );
                    }
                    set(2 * (index / 5), x)?;
                    set(2 * (index / 5) + 1, y)?;
                }
                // The center itself may satisfy an inequality.
                _ => {}
            }
        }
        Ok(())
    }
}
