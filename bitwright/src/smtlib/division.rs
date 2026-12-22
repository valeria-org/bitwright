//! Euclidean integer division and exact real quotients. An auxiliary integer
//! q is uniquely defined by 0 <= t - d*q < d, for positive constant d.
//! Quotient, remainder, and divisibility can all use the same definition.
//! Nonlinear sessions allow symbolic divisors of either sign. Keep
//! the defining equation conditional so that zero remains unspecified.

use super::{BinOp, Error, Expr, Form, Number, State, Val, evaluate, large};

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
            if self
                .env
                .arithmetic
                .as_ref()
                .is_some_and(|t| t.products.is_some())
            {
                return self.divide_symbolic(f, divisor, remainder);
            }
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

    fn numeric_zero(&mut self, f: &Form) -> Result<Expr, Error> {
        let le = self.arithmetic_atom(f, false)?;
        let ge = self.arithmetic_atom(&f.scaled(Number::MINUS_ONE)?, false)?;
        self.cx.bin(BinOp::And, le, ge)
    }

    /// For real terms, d*q = n uniquely determines q whenever d != 0.
    /// The guard also matters for x/x and 0/x. Even a quotient that
    /// cancels completely has an independent value if its divisor vanishes.
    pub(super) fn divide_real(&mut self, n: &Form, d: &Form) -> Result<Form, Error> {
        if d.row.is_empty() && d.offset != Number::ZERO {
            return n.scaled(Number::ONE.divide(d.offset)?);
        }
        let t = self.env.arithmetic.as_mut().expect("arithmetic");
        if self.model.is_some() {
            let value = |f: &Form| evaluate(&f.row, &t.model_values(&f.row)?)?.plus(f.offset);
            let x = value(n)?;
            let y = value(d)?;
            return Ok(Form::constant(if y == Number::ZERO {
                t.real_divide_by_zero(x)
            } else {
                x.divide(y)?
            }));
        }
        let (q, first) = t.real_quotient(n, d)?;
        if first && !d.row.is_empty() {
            // If n is a constant multiple of d, avoid introducing a
            // nonlinear product. Cross-check the entire affine form.
            let multiple = n
                .row
                .first()
                .map_or(Some(Number::ZERO), |&(_, c)| c.divide(d.row[0].1).ok())
                .filter(|&k| d.scaled(k).is_ok_and(|f| f == *n));
            let residual = if let Some(k) = multiple {
                Form::sum(&[q.clone(), Form::constant(k)], true)?
            } else {
                let product = t.multiply(&[d.clone(), q.clone()], false)?;
                Form::sum(&[n.clone(), product], true)?
            };
            let zero = self.numeric_zero(d)?;
            let equation = self.numeric_zero(&residual)?;
            self.env
                .out
                .assertions
                .push(self.cx.bin(BinOp::Or, zero, equation)?);
        }
        Ok(q)
    }

    /// d != 0 implies n = d*q + r and 0 <= r < |d|. These conditions
    /// give a unique pair of integers for either sign of d. At zero the
    /// congruence table supplies a consistent interpretation.
    fn divide_symbolic(&mut self, n: &Form, d: &Form, rem: bool) -> Result<Form, Error> {
        let t = self.env.arithmetic.as_mut().expect("arithmetic");
        if self.model.is_some() {
            let value = |f: &Form| evaluate(&f.row, &t.model_values(&f.row)?)?.plus(f.offset);
            let x = value(n)?;
            let y = value(d)?.num;
            let v = if y == 0 {
                t.divide_by_zero(x, rem)
            } else if rem {
                Number::integer(x.num.checked_rem_euclid(y).ok_or_else(large)?)
            } else {
                Number::integer(x.num.checked_div_euclid(y).ok_or_else(large)?)
            };
            return Ok(Form::constant(v));
        }
        if !rem {
            t.products.as_mut().expect("nonlinear").quotient_observed = true;
        }
        let (q, r, first) = t.div_pair(n, d)?;
        if first && !d.row.is_empty() {
            let product = t.multiply(&[d.clone(), q.clone()], false)?;
            let residual = Form::sum(&[n.clone(), product, r.clone()], true)?;
            let zero = self.numeric_zero(d)?;
            let t = self.env.arithmetic.as_mut().expect("arithmetic");
            if let Some(old) = t
                .products
                .as_mut()
                .and_then(|p| p.division(n, d, &q, &r, zero))
            {
                let eq = self.numeric_zero(&Form::sum(&[r.clone(), old], true)?)?;
                self.env
                    .out
                    .assertions
                    .push(self.cx.bin(BinOp::Or, zero, eq)?);
            }
            let equation = self.numeric_zero(&residual)?;
            let nonnegative = self.arithmetic_atom(&r.scaled(Number::MINUS_ONE)?, false)?;
            let positive =
                self.arithmetic_atom(&Form::sum(&[r.clone(), d.clone()], true)?, true)?;
            let negative =
                self.arithmetic_atom(&Form::sum(&[r.clone(), d.clone()], false)?, true)?;
            let upper = self.cx.bin(BinOp::Or, positive, negative)?;
            for pred in [equation, nonnegative, upper] {
                self.env
                    .out
                    .assertions
                    .push(self.cx.bin(BinOp::Or, zero, pred)?);
            }
        }
        Ok(if rem { r } else { q })
    }
}
