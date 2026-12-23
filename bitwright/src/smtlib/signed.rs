//! Fixed-size two's-complement operations for exact sign comparisons.
//! Arithmetic is modular. Each caller proves that the final signed
//! result fits the chosen width before inspecting its sign.
use core::cmp::Ordering;

#[derive(Clone, Copy)]
pub(super) struct Signed<const N: usize>([u64; N]);

impl<const N: usize> Signed<N> {
    pub(super) fn from(x: i128) -> Self {
        const {
            assert!(N >= 2);
        }
        let mut a = [(x >> 127) as u64; N];
        a[0] = x as u64;
        a[1] = (x >> 64) as u64;
        Self(a)
    }
    pub(super) fn sign(self) -> Ordering {
        if self.0[N - 1] >> 63 != 0 {
            Ordering::Less
        } else if self.0.iter().all(|&x| x == 0) {
            Ordering::Equal
        } else {
            Ordering::Greater
        }
    }
    pub(super) fn sum(mut self, b: Self) -> Self {
        let mut carry = 0;
        for (p, q) in self.0.iter_mut().zip(b.0) {
            let v = u128::from(*p) + u128::from(q) + carry;
            *p = v as u64;
            carry = v >> 64;
        }
        self
    }
    pub(super) fn diff(self, b: Self) -> Self {
        self.sum(Self(b.0.map(|x| !x))).sum(Self::from(1))
    }
    pub(super) fn mul(self, b: Self) -> Self {
        self.by(b)
    }

    pub(super) fn shifted(self, n: usize) -> Self {
        let (words, bits) = (n / 64, n % 64);
        let mut out = [0; N];
        for (i, v) in out.iter_mut().enumerate().skip(words) {
            *v = self.0[i - words] << bits;
            if bits != 0 && i > words {
                *v |= self.0[i - words - 1] >> (64 - bits);
            }
        }
        Self(out)
    }

    // Multiply by the unsigned magnitude and apply the sign afterwards.
    // This also handles a negative operand shorter than N limbs.
    pub(super) fn by<const M: usize>(self, b: Signed<M>) -> Self {
        let negative = b.sign().is_lt();
        let k = if negative { Signed::from(0).diff(b) } else { b };
        let mut out = [0; N];
        for (i, u) in k.0.into_iter().take(N).enumerate() {
            if u == 0 {
                continue;
            }
            let mut carry = 0;
            for (p, &q) in out[i..].iter_mut().zip(&self.0) {
                let v = u128::from(u) * u128::from(q) + u128::from(*p) + carry;
                *p = v as u64;
                carry = v >> 64;
            }
        }
        let result = Self(out);
        if negative {
            Self::from(0).diff(result)
        } else {
            result
        }
    }
}
