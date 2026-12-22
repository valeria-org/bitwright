//! Euclidean division in linear integer sessions. An auxiliary integer
//! q is uniquely defined by 0 <= t - d*q < d, for positive constant d.
//! Quotient, remainder, and divisibility can all use the same definition.

use super::{Error, Form, Number, State, Val, evaluate, large};

impl Form {
    /// Split t into d*a + b before creating any auxiliary variables.
    /// Multiples of d disappear from b, and shifting a term by any
    /// constant multiple of d leaves the same residual expression.
    fn split(&self, d: i128) -> (Self, Self) {
        let mut a = Vec::new();
        let mut b = Vec::new();
        for &(v, c) in self.row.iter() {
            debug_assert_eq!(c.den, 1);
            let (q, r) = (c.num / d, c.num % d);
            if q != 0 {
                a.push((v, Number::integer(q)));
            }
            if r != 0 {
                b.push((v, Number::integer(r)));
            }
        }
        let v = self.offset.num;
        (
            Self {
                row: a.into(),
                offset: Number::integer(v.div_euclid(d)),
            },
            Self {
                row: b.into(),
                offset: Number::integer(v.rem_euclid(d)),
            },
        )
    }
}

impl State<'_, '_> {
    pub(super) fn divide_integer(
        &mut self,
        f: &Form,
        divisor: &Form,
        remainder: bool,
    ) -> Result<Form, Error> {
        if !divisor.row.is_empty() || divisor.offset.num == 0 {
            return Err(Error::Unsupported(
                "integer division requires a nonzero constant divisor".into(),
            ));
        }
        let signed = divisor.offset.num;
        let d = signed.checked_abs().ok_or_else(large)?;
        if self.model.is_some() {
            // get-value cannot introduce side constraints or replace the
            // model being read. It can evaluate even a fresh term directly.
            let theory = self.env.arithmetic.as_ref().expect("arithmetic");
            let x = evaluate(&f.row, &theory.model_values(&f.row)?)?
                .plus(f.offset)?
                .num;
            let value = if remainder {
                x.rem_euclid(d)
            } else {
                x.checked_div_euclid(signed).ok_or_else(large)?
            };
            return Ok(Form::constant(Number::integer(value)));
        }
        let (mut quotient, mut rest) = f.split(d);
        if !rest.row.is_empty() {
            let key = (rest.clone(), d);
            let theory = self.env.arithmetic.as_mut().expect("arithmetic");
            let cached = theory.quotients.get(&key).copied();
            let id = if let Some(id) = cached {
                id
            } else {
                let Val::Arithmetic(id) = theory.fresh(None, false)? else {
                    unreachable!()
                };
                id
            };
            let q = &theory.terms[id as usize];
            if !remainder {
                quotient = Form::sum(&[quotient, q.clone()], false)?;
            }
            if remainder || cached.is_none() {
                rest = Form::sum(&[rest, q.scaled(Number::integer(d))?], true)?;
            }
            if cached.is_none() {
                let lower = self.arithmetic_atom(&rest.scaled(Number::MINUS_ONE)?, false)?;
                let mut upper = rest.clone();
                upper.offset = upper.offset.plus(Number::integer(-d))?;
                let upper = self.arithmetic_atom(&upper, true)?;
                self.env.out.assertions.extend([lower, upper]);
                self.env
                    .arithmetic
                    .as_mut()
                    .expect("arithmetic")
                    .quotients
                    .insert(key, id);
            }
        }
        if remainder {
            Ok(rest)
        } else if signed < 0 {
            quotient.scaled(Number::MINUS_ONE)
        } else {
            Ok(quotient)
        }
    }
}
