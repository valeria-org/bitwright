//! Strict polynomial consequences of signed bounds.
//!
//! A strict inequality A*x^2 + B*x + C > 0 with A < 0 requires a
//! positive discriminant. Indeed B^2 - 4*A*C = (2*A*x+B)^2 - 4*A*P.
//! A nonpositive upper bound on this polynomial refutes the branch.
use super::{Key, NEG, Number, POS, Polynomial, Row, ZERO, flip, product, quotient};

impl Polynomial {
    fn leading(&self) -> Option<&Key> {
        self.0.keys().max_by_key(|m| (m.len(), *m))
    }

    // Add a nonnegative monomial multiple of a mandatory inequality
    // to cancel one term. Strict positivity of self is preserved.
    fn combine(&self, m: &Key, other: &Self, signs: &[u8], room: &mut usize) -> Option<Self> {
        self.cancel_at(m, other, other.leading()?, signs, room)
            .map(|(p, _)| p)
    }

    // Also report whether the multiplier is strictly positive.
    // A strict premise can only transfer strictness in that case.
    fn cancel_at(
        &self,
        m: &Key,
        other: &Self,
        t: &Key,
        signs: &[u8],
        room: &mut usize,
    ) -> Option<(Self, bool)> {
        let f = quotient(m, t)?;
        let c = self.0[m].divide(other.0[t]).ok()?.negate().ok()?;
        let sign = flip(product(&f, signs), c.num < 0);
        if sign & NEG != 0 {
            return None;
        }
        *room = room.checked_sub(self.cost())?;
        let mut out = self.clone();
        for (u, &k) in &other.0 {
            out.add([&f[..], &u[..]].concat(), c.times(k).ok()?, room)?;
        }
        Some((out, sign == POS))
    }

    // A nonnegative multiple of a mandatory bound may eliminate
    // several terms at once. Try the two highest terms that could
    // be positive and keep only a strictly shorter, strict result.
    fn shorten(&self, strict: bool, rows: &[Row], signs: &[u8], room: &mut usize) -> Option<Self> {
        *room = room.checked_sub(self.cost())?;
        let mut keys: Vec<_> = self
            .0
            .iter()
            .filter(|(m, c)| flip(product(m, signs), c.num < 0) & POS != 0)
            .map(|(m, _)| m)
            .collect();
        keys.sort_unstable_by_key(|m| (m.len(), *m));
        let mut best = None;
        let mut size = self.0.len();
        // A weak target also needs a strict premise and a positive
        // multiplier. A lower degree term can avoid zero factors.
        let extra = (!strict && keys.len() > 2).then(|| keys[0]);
        for m in keys.into_iter().rev().take(2).chain(extra) {
            for r in rows {
                if !(2..=8).contains(&r.p.0.len())
                    || r.p.0.len() > self.0.len()
                    || (!strict && !r.strict)
                {
                    continue;
                }
                *room = room.checked_sub(r.p.cost())?;
                for t in r.p.0.keys().filter(|t| !t.is_empty()) {
                    if let Some((h, positive)) = self.cancel_at(m, &r.p, t, signs, room)
                        && h.0.len() < size
                        && (strict || positive)
                    {
                        size = h.0.len();
                        best = Some(h);
                    }
                }
            }
        }
        best
    }

    // Adding nonnegative multiples that cancel leading terms may
    // expose a nonpositive residual. An incomplete reduction proves
    // nothing unless the sign enclosure itself excludes positivity.
    fn excludes(&self, rows: &[Row], signs: &[u8], room: &mut usize) -> Option<bool> {
        if self.signs(signs) & POS == 0 {
            return Some(true);
        }
        for r in rows {
            if !(2..=6).contains(&r.p.0.len()) {
                continue;
            }
            *room = room.checked_sub(self.cost())?;
            let mut h = self.clone();
            for _ in 0..12 {
                *room = room.checked_sub(h.cost() + r.p.cost())?;
                let Some(next) = h.combine(h.leading()?, &r.p, signs, room) else {
                    break;
                };
                if next.signs(signs) & POS == 0 {
                    return Some(true);
                }
                h = next;
            }
        }
        Some(false)
    }

    // Before rejecting a zero leading coefficient, try propagation
    // with an individual factor set to zero. A factor can be removed
    // from consideration only if that weaker branch is inconsistent.
    fn negative(&self, rows: &[Row], signs: &[u8], room: &mut usize) -> Option<bool> {
        let s = self.signs(signs);
        if s != (NEG | ZERO) {
            return Some(s == NEG);
        }
        let mut narrowed = signs.to_vec();
        let mut vars: Vec<_> = self.0.keys().flatten().copied().collect();
        vars.sort_unstable();
        vars.dedup();
        for x in vars {
            let i = x as usize;
            if narrowed[i] & ZERO == 0 || narrowed[i] == ZERO {
                continue;
            }
            let mut trial = narrowed.clone();
            trial[i] = ZERO;
            for r in rows {
                *room = room.checked_sub(r.p.cost())?;
                if r.clone().propagate(&mut trial, room)? {
                    narrowed[i] &= !ZERO;
                    break;
                }
            }
        }
        Some(self.signs(&narrowed) == NEG)
    }

    fn discriminant(&self, rows: &[Row], signs: &[u8], room: &mut usize) -> Option<bool> {
        for x in 0..signs.len() as u8 {
            *room = room.checked_sub(self.cost())?;
            let power = |m: &Key| m.iter().filter(|&&i| i == x).count();
            if self.0.keys().map(power).max() != Some(2) {
                continue;
            }
            let mut coeff = [Self::default(), Self::default(), Self::default()];
            for (m, &v) in &self.0 {
                let key = m.iter().copied().filter(|&i| i != x).collect();
                coeff[power(m)].add(key, v, room)?;
            }
            let [c, b, a] = &coeff;
            if c.0.is_empty() || b.0.is_empty() || !a.negative(rows, signs, room)? {
                continue;
            }
            let mut h = Self::default();
            for (p, q, k) in [(b, b, Number::ONE), (a, c, Number::integer(-4))] {
                for (u, &t) in &p.0 {
                    let scaled = k.times(t).ok()?;
                    for (v, &s) in &q.0 {
                        h.add([&u[..], &v[..]].concat(), scaled.times(s).ok()?, room)?;
                    }
                }
            }
            if h.excludes(rows, signs, room)? {
                return Some(true);
            }
        }
        Some(false)
    }
}

pub(super) fn refutes(
    rows: &[Row],
    signs: &[u8],
    room: &mut usize,
    expired: &impl Fn() -> bool,
) -> Option<bool> {
    for r in rows {
        if expired() {
            return None;
        }
        if !r.strict || !(3..=16).contains(&r.p.0.len()) {
            continue;
        }
        if r.p.discriminant(rows, signs, room)? {
            return Some(true);
        }
        // A two-term premise may remove a pair of terms that would
        // otherwise raise the degree or obscure the discriminant.
        for other in rows {
            if expired() {
                return None;
            }
            if other.p.0.len() != 2 {
                continue;
            }
            for m in r.p.0.keys() {
                *room = room.checked_sub(1 + m.len() + other.p.cost())?;
                if let Some(next) = r.p.combine(m, &other.p, signs, room)
                    && next.0.len() + 2 == r.p.0.len()
                    && next.discriminant(rows, signs, room)?
                {
                    return Some(true);
                }
            }
        }
    }
    for r in rows {
        if expired() {
            return None;
        }
        if !(7..=16).contains(&r.p.0.len()) {
            continue;
        }
        // Each successful reduction yields a strict inequality,
        // even when the initial target was a weak bound.
        let mut current = &r.p;
        let mut reduced;
        for step in 0..3 {
            let Some(h) = current.shorten(r.strict || step > 0, rows, signs, room) else {
                break;
            };
            *room = room.checked_sub(h.cost())?;
            if h.signs(signs) & POS == 0 {
                return Some(true);
            }
            reduced = h;
            current = &reduced;
        }
    }
    Some(false)
}
