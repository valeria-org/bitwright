//! Given p(x)=0 and x²+c(y)x+d(y)=0, write the remainder of p
//! as A(y)x+B(y). A nonzero A allows a proposal x=-B/A at any
//! isolated root of B²-cAB+dA². A relation already linear in x
//! can be substituted into p directly. All rows are checked again.

use super::{Number, Root, Source, Value};

pub(super) struct Link {
    y: usize,
    a: Vec<Number>,
    b: Vec<Number>,
    pub(super) equation: Vec<Number>,
}

fn combine(
    mut z: Vec<Number>,
    a: &[Number],
    b: &[Number],
    negative: bool,
    room: &mut usize,
) -> Option<Vec<Number>> {
    *room = room.checked_sub(1 + a.len() * b.len())?;
    if !a.is_empty() && !b.is_empty() {
        z.resize(z.len().max(a.len() + b.len() - 1), Number::ZERO);
        for (i, &k) in a.iter().enumerate() {
            let k = if negative { k.negate().ok()? } else { k };
            for (j, &v) in b.iter().enumerate() {
                z[i + j] = z[i + j].add_product(k, v).ok()?;
            }
        }
    }
    while z.last() == Some(&Number::ZERO) {
        z.pop();
    }
    Some(z)
}

impl Link {
    pub(super) fn project(
        p: &[Number],
        x: usize,
        q: &Source,
        known: &[Option<Value>],
        room: &mut usize,
    ) -> Option<Self> {
        if p.len() > 6 || !q.0.keys().any(|k| k.contains(&(x as u8))) {
            return None;
        }
        let mut y = None;
        let mut r = [[Number::ZERO; 3]; 3];
        for (m, &c) in &q.0 {
            *room = room.checked_sub(1 + m.len())?;
            let (mut i, mut j, mut c) = (0, 0, c);
            for &v in m {
                let v = v as usize;
                if v == x {
                    i += 1;
                } else if let Some(t) = known[v] {
                    c = c.times(t.as_rational()?).ok()?;
                } else if *y.get_or_insert(v) == v {
                    j += 1;
                } else {
                    return None;
                }
                if i + j > 2 {
                    return None;
                }
            }
            r[i][j] = r[i][j].plus(c).ok()?;
        }
        let lead = r[2][0];
        if r[0][2].num == 0 {
            return None;
        }
        if lead.num == 0 {
            // a(y)x+b(y)=0. Evaluate a^degree * p(-b/a) by Horner's
            // rule, keeping the denominator symbolic until assignment.
            let a = r[1][..2].to_vec();
            if a.iter().all(|v| v.num == 0) {
                return None;
            }
            let b = r[0].to_vec();
            let (&top, rest) = p.split_last()?;
            let mut equation = vec![top];
            let mut den = vec![Number::ONE];
            for &k in rest.iter().rev() {
                den = combine(Vec::new(), &den, &a, false, room)?;
                let v = combine(Vec::new(), &[k], &den, false, room)?;
                equation = combine(v, &equation, &b, true, room)?;
            }
            return Some(Self {
                y: y?,
                a,
                b,
                equation,
            });
        }
        let c = [r[1][0].divide(lead).ok()?, r[1][1].divide(lead).ok()?];
        let d = [
            r[0][0].divide(lead).ok()?,
            r[0][1].divide(lead).ok()?,
            r[0][2].divide(lead).ok()?,
        ];
        let (mut a, mut b) = (Vec::new(), Vec::new());
        for &k in p.iter().rev() {
            let next_a = combine(b, &a, &c, true, room)?;
            b = combine(vec![k], &a, &d, true, room)?;
            a = next_a;
        }
        if a.is_empty() {
            return None;
        }
        let u = combine(Vec::new(), &a, &d, false, room)?;
        let u = combine(u, &b, &c, true, room)?;
        let z = combine(Vec::new(), &b, &b, false, room)?;
        let equation = combine(z, &a, &u, false, room)?;
        Some(Self {
            y: y?,
            a,
            b,
            equation,
        })
    }

    pub(super) fn assign(
        &self,
        point: &mut [Option<Value>],
        x: usize,
        f: &Root,
        room: &mut usize,
    ) -> Option<()> {
        *room = room.checked_sub(100 * (self.a.len() + self.b.len()) + 1000)?;
        let y = Value::basis(0);
        let eval = |p: &[Number]| {
            p.iter().rev().try_fold(Value::ZERO, |z, &c| {
                f.times(z, y)
                    .ok()?
                    .add_scaled(Number::ONE, Value::rational(c))
                    .ok()
            })
        };
        let den = eval(&self.a)?;
        if den == Value::ZERO {
            return None;
        }
        let v = f.divide(eval(&self.b)?.negate().ok()?, den).ok()?;
        point[x] = Some(v);
        point[self.y] = Some(y);
        Some(())
    }
}
