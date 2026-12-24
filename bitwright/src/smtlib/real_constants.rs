//! Exact real constants used by floating-point terms outside arithmetic sessions.
use super::*;
use crate::fp::exact::Rational;

fn combine(x: Rational, op: &str, y: Rational) -> Option<Rational> {
    match op {
        "+" => x.plus(y),
        "-" => x.plus(y.negated()),
        "*" => x.times(y),
        "/" => x.over(y),
        _ => None,
    }
}

/// Read a pure numeral expression before the bit-vector integer reader.
/// This preserves support for decimal numerators wider than 512 bits.
/// An annotation or name goes through normal term evaluation, in scope.
/// The error is the form that is no such expression.
fn constant(sx: &Sx<'_>, id: u32) -> Result<Rational, u32> {
    enum Step<'a> {
        Read(u32),
        Neg,
        Binary(u32, &'a str),
    }
    let mut tasks = vec![Step::Read(id)];
    let mut values: Vec<Rational> = Vec::new();
    while let Some(step) = tasks.pop() {
        match step {
            Step::Read(id) => match sx.tok(id) {
                Tok::Lit(s) => values.push(Rational::decimal(s).ok_or(id)?),
                Tok::Sym(_) => return Err(id),
                Tok::List(..) => {
                    let Some((&head, args)) = sx.list(id).and_then(|k| k.split_first()) else {
                        return Err(id);
                    };
                    match (sx.sym(head), args) {
                        (Some("-"), &[x]) => tasks.extend([Step::Neg, Step::Read(x)]),
                        (Some(op @ ("+" | "-" | "*" | "/")), &[x, y]) => {
                            tasks.extend([Step::Binary(id, op), Step::Read(y), Step::Read(x)]);
                        }
                        _ => return Err(id),
                    }
                }
            },
            Step::Neg => {
                let x = values.pop().ok_or(id)?;
                values.push(x.negated());
            }
            Step::Binary(at, op) => {
                let b = values.pop().ok_or(at)?;
                let a = values.pop().ok_or(at)?;
                values.push(combine(a, op, b).ok_or(at)?);
            }
        }
    }
    values.pop().ok_or(id)
}

impl<'s> State<'_, 's> {
    /// The value of a pure numeral expression. The terms along a nested one are tried from the
    /// outside in, so remember what failed: a form around it needs no other look.
    pub(super) fn real_constant(&mut self, sx: &Sx<'s>, id: u32) -> Option<Rational> {
        if self.not_real.is_some_and(|at| sx.contains(id, at)) {
            return None;
        }
        match constant(sx, id) {
            Ok(r) => Some(r),
            Err(at) => {
                self.not_real = Some(at);
                None
            }
        }
    }

    pub(super) fn save_real(&mut self, r: Rational) -> Result<Val, Error> {
        let i = u32::try_from(self.env.reals.len())
            .map_err(|_| Error::Unsupported("too many real constants".into()))?;
        self.env.reals.push(r);
        Ok(Val::Real(i))
    }

    pub(super) fn as_real(&self, v: Val) -> Result<Option<Rational>, Error> {
        Ok(match v {
            Val::Real(i) => Some(self.env.reals[i as usize]),
            Val::Int(e) => self.cx.as_const(e)?.as_ref().map(Rational::integer),
            _ => None,
        })
    }

    pub(super) fn real_operator(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        op: &str,
        args: &[(u32, Val)],
    ) -> Result<Val, Error> {
        if self.env.funs.contains_key(op) || self.env.ufs.contains_key(op) {
            return self.expand(sx, id, op, args);
        }
        if args
            .iter()
            .any(|&(_, v)| matches!(v, Val::RealKey(_) | Val::Projection(..)))
        {
            return self.compare_reals(sx, id, op, args);
        }
        if let ("ite", &[(_, Val::Bool(c)), (_, t), (_, f)]) = (op, args) {
            let yes = self
                .as_real(t)?
                .ok_or_else(|| sx.err(id, "expected real constants"))?;
            let no = self
                .as_real(f)?
                .ok_or_else(|| sx.err(id, "expected real constants"))?;
            if yes == no {
                return self.save_real(yes);
            }
            let bit = self.cx.as_const(c)?;
            #[cfg(feature = "prove")]
            let bit = match (bit, self.model) {
                (None, Some(model)) => model.value(self.cx, c)?,
                _ => bit,
            };
            let Some(bit) = bit else {
                return self.compare_reals(sx, id, op, args);
            };
            return self.save_real(if bit.is_zero() { no } else { yes });
        }
        let mut values = Vec::with_capacity(args.len());
        for &(at, v) in args {
            values.push(
                self.as_real(v)?
                    .ok_or_else(|| sx.err(at, "expected a real constant"))?,
            );
        }
        if let ("-", [x]) = (op, values.as_slice()) {
            return self.save_real(x.negated());
        }
        if values.len() < 2 {
            return Err(sx.err(id, "expected at least two real operands"));
        }
        let answer = match op {
            "distinct" => {
                values.sort_unstable();
                values.windows(2).all(|p| p[0] != p[1])
            }
            "=" => values.windows(2).all(|p| p[0] == p[1]),
            "<" => values.windows(2).all(|p| p[0] < p[1]),
            "<=" => values.windows(2).all(|p| p[0] <= p[1]),
            ">" => values.windows(2).all(|p| p[0] > p[1]),
            ">=" => values.windows(2).all(|p| p[0] >= p[1]),
            "+" | "-" | "*" | "/" => {
                let result = values[1..]
                    .iter()
                    .try_fold(values[0], |a, &b| combine(a, op, b))
                    .ok_or_else(|| {
                        sx.err(
                            id,
                            "real constant exceeds the exact range or divides by zero",
                        )
                    })?;
                return self.save_real(result);
            }
            _ => return Err(sx.err(id, "unsupported real operator in a word session")),
        };
        Ok(Val::Bool(self.cx.bool(answer)?))
    }

    pub(super) fn fp_real(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        args: &[(u32, Val)],
    ) -> Result<Val, Error> {
        let &[(_, Val::Fp(e, f))] = args else {
            return Err(sx.err(id, "fp.to_real needs one floating-point argument"));
        };
        let bits = self.cx.as_const(e)?;
        #[cfg(feature = "prove")]
        let bits = match (bits, self.model) {
            (None, Some(solver)) => solver.value(self.cx, e)?,
            _ => bits,
        };
        if let Some(r) = bits.as_ref().and_then(|b| Rational::finite(f, b)) {
            return self.save_real(r);
        }
        self.project_real(sx, id, e, f)
    }

    pub(super) fn round_real(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        mode: Val,
        f: FpFormat,
        r: Rational,
    ) -> Result<Val, Error> {
        let e = self.rounded(sx, id, mode, |state, rm| {
            let v = r.round(f, rm).ok_or_else(|| {
                Error::Unsupported("a real constant too large to round exactly".into())
            })?;
            state.cx.constant(&v)
        })?;
        Ok(Val::Fp(e, f))
    }
}
