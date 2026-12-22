//! Checked rational constants and the finite grid for real differences.
//! Scale by the common denominator times (vertices + 1), then subtract 1
//! from strict upper bounds. Before the subtraction a strictly positive
//! simple cycle weighs at least vertices + 1. It stays nonnegative. A
//! zero-weight cycle with any strict edge was already impossible over the
//! reals. Conversely dividing an integer model by the scale satisfies each
//! original bound. This works for either polarity of every comparison.

use super::{Edge, Error, Number, gcd, large};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct Bound {
    pub(super) from: u32,
    pub(super) to: u32,
    pub(super) bound: Number,
    pub(super) strict: bool,
}

impl Bound {
    pub(super) fn denominator(self, previous: i128) -> Result<i128, Error> {
        let d = self.bound.den;
        previous.checked_mul(d / gcd(previous, d)).ok_or_else(large)
    }

    pub(super) fn scaled(self, scale: i128) -> Result<Edge, Error> {
        debug_assert_eq!(scale % self.bound.den, 0);
        let bound = self
            .bound
            .num
            .checked_mul(scale / self.bound.den)
            .and_then(|n| n.checked_sub(i128::from(self.strict)))
            .ok_or_else(large)?;
        // Leave headroom for paths through 2^32 vertices and for a
        // translation to the origin at the end of the search.
        if !(-(1i128 << 88)..1i128 << 88).contains(&bound) {
            return Err(large());
        }
        Ok(Edge {
            from: self.from,
            to: self.to,
            bound,
        })
    }
}
