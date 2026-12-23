//! Exact pairs of independent real roots in one polynomial basis.
use super::{Element, N, Number, Root, certified};

// Scale the generator of the quadratic extension by an exact power
// of two. This avoids overflow from forming d^3 or d^5 even when
// the original model and its square fit comfortably.
fn balance(d: Number) -> Option<(Number, Number)> {
    let e = (d.num.ilog2() as i32 - d.den.ilog2() as i32) / 2;
    let scale = if e < 0 {
        Number::new(1, 1i128 << -e)
    } else {
        Number::integer(1i128 << e)
    };
    let reduced = d.divide(scale).ok()?.divide(scale).ok()?;
    // Truncation toward zero keeps both shifted magnitudes within the
    // input bit width. Only change bases when this saves coefficient bits.
    let cost = |v: Number| v.num.ilog2() + v.den.ilog2();
    (cost(reduced) < cost(d)).then_some((reduced, scale))
}

/// Write p(X) = E(X²) + X O(X²). If b has odd degree n and s²=d>0
/// is a rational nonsquare, t=b*s has degree 2n. Indeed, b is
/// -E(t²/d)/O(t²/d): O(b²) cannot vanish, since O(X²) is a nonzero
/// polynomial of degree n-1. Thus Q(t) contains both b and t/b=s.
/// Its degree is a multiple of both n and 2, which are coprime.
/// The polynomial (T²/d) O(T²/d)² - E(T²/d)² has degree 2n and
/// vanishes at t, so it is irreducible. Its real roots cover both
/// signs of the square root for every real root of p.
impl Root {
    pub(in super::super) fn with_square(
        p: &[Number],
        d: Number,
        normalize: bool,
        room: &mut usize,
        stopped: impl Fn() -> bool,
    ) -> Option<Vec<(Self, Element, Element)>> {
        // Number is reduced. Reject rational square roots before
        // constructing a polynomial that would split over the rationals.
        if !matches!(p.len(), 4 | 6)
            || p[0].num == 0
            || p.last()?.num == 0
            || d.num <= 0
            || (d.num.isqrt().pow(2) == d.num && d.den.isqrt().pow(2) == d.den)
        {
            return None;
        }
        let target = d;
        let (d, scale) = if normalize {
            balance(d)?
        } else {
            (d, Number::ONE)
        };
        if !certified(p, room)? {
            return None;
        }
        let degree = 2 * (p.len() - 1);
        *room = room.checked_sub(16 * degree * degree)?;
        let mut polynomial = vec![Number::ZERO; degree + 1];
        let mut pieces = [[Number::ZERO; N]; 2];
        for (i, &c) in p.iter().enumerate() {
            let mut k = c;
            for _ in 0..i / 2 {
                k = k.divide(d).ok()?;
            }
            pieces[i % 2][i - i % 2] = k;
        }
        let [even, odd] = pieces;
        let mut convolve = |part: &[Number; N], offset: usize, k: Number| {
            for i in (0..p.len() - 1).step_by(2) {
                for j in (0..p.len() - 1).step_by(2) {
                    let v = part[i].times(part[j]).ok()?.times(k).ok()?;
                    let term = &mut polynomial[i + j + offset];
                    *term = term.plus(v).ok()?;
                }
            }
            Some(())
        };
        convolve(&even, 0, Number::MINUS_ONE)?;
        convolve(&odd, 2, Number::ONE.divide(d).ok()?)?;
        let e = Element::from_coordinates(even).negate().ok()?;
        let o = Element::from_coordinates(odd);
        let fields = Self::from_irreducible(polynomial, room)?;
        // Every real embedding has the same monic polynomial. Reduction
        // and division use only its coefficients. Compute the coordinates
        // once and leave sign tests and replay to each isolating interval.
        let field = fields.first()?;
        if stopped() {
            return None;
        }
        *room = room.checked_sub(4 * degree.pow(3))?;
        let b = field.divide(e, o).ok()?;
        let s = field.divide(Element::basis(0), b).ok()?;
        let s = Element::ZERO.add_scaled(scale, s).ok()?;
        if stopped() || field.times(s, s).ok()? != Element::rational(target) {
            return None;
        }
        Some(fields.into_iter().map(|field| (field, b, s)).collect())
    }
}
