//! Order comparisons of real projections of floating-point words.
//!
//! Finite inputs with 2..=11 exponent bits and 2..=53 significand
//! bits embed exactly in the comparison format. A rational literal may
//! also have up to 90 bits each in its reduced numerator and denominator.
//! For any two different positive anchors (literal or finite input),
//! the larger exceeds the smaller by a relative gap greater than 2^-180.
//! For two fractions this follows by cross multiplication. Against a
//! dyadic m*2^e with m < 2^53, compare p with q*m*2^e if e >= 0,
//! or p*2^(-e) with q*m otherwise. The smaller integer is below
//! 2^90 in the first case and below 2^143 in the second. Two dyadics
//! already have a gap of at least one ulp in the wider source format.
//!
//! The key format has 196 fraction bits. Truncation leaves over 2^14
//! distinct keys in every open gap. There are also that many keys outside
//! the extremes, and between zero and either closest nonzero anchor.
//! Only 3 * 10 * 52 unspecified projections can occur (one NaN, two
//! infinities per format). Any joint weak order therefore has room,
//! including equalities to anchors. No chosen value escapes to arithmetic
//! during solving. Model queries decode each key to a rational in its
//! bin, restoring the exact literal whenever one could have that key.
use super::*;
use crate::fp::exact::Rational;
use crate::fp::exact::order_format;

impl<'s> State<'_, 's> {
    fn exceptions(
        &mut self,
        e: Expr,
        f: FpFormat,
        finite: Expr,
        mut choice: impl FnMut(&mut Self, FpChoice) -> Result<Expr, Error>,
    ) -> Result<Expr, Error> {
        let nan = self.cx.fp_test(f, FpTest::Nan, e)?;
        let inf = self.cx.fp_test(f, FpTest::Infinite, e)?;
        let neg = self.cx.bit(e, f.width().bits() - 1)?;
        let on_nan = choice(self, FpChoice::RealNan)?;
        let positive = choice(self, FpChoice::RealInf { negative: false })?;
        let negative = choice(self, FpChoice::RealInf { negative: true })?;
        let on_inf = self.cx.select(neg, negative, positive)?;
        let number = self.cx.select(inf, on_inf, finite)?;
        self.cx.select(nan, on_nan, number)
    }

    fn projection_key(&mut self, e: Expr, f: FpFormat) -> Result<Expr, Error> {
        let exact = self.cx.fp(
            FpOp::Convert {
                to: order_format(),
                rm: RoundingMode::Rne,
            },
            f,
            &[e],
        )?;
        // Keep only the conversion of a finite value in the circuit.
        // The inverse map from an arbitrary choice to a particular
        // rational is needed only for a model query.
        let fmt = order_format();
        let abs = self.cx.fp_abs(fmt, exact)?;
        let sign = self.cx.bit(e, f.width().bits() - 1)?;
        let zero = self.cx.fp_test(f, FpTest::Zero, e)?;
        let inverted = self.cx.un(UnOp::Not, abs)?;
        let negative = self.cx.select(zero, abs, inverted)?;
        let rank = self.cx.select(sign, negative, abs)?;
        self.exceptions(e, f, rank, |s, which| s.fp_choice(f, which, fmt.width()))
    }

    /// Keep a comparison with a literal in the source precision. An
    /// open upper bound rounds up, a closed one rounds down. This holds
    /// even at the subnormal boundary and at the two overflow points.
    /// For an unspecified value, compare its signed rank directly.
    fn compare_literal(
        &mut self,
        e: Expr,
        f: FpFormat,
        cmp: FpCmpOp,
        q: Rational,
    ) -> Result<Option<Expr>, Error> {
        let (mode, order) = match cmp {
            FpCmpOp::Lt => (RoundingMode::Rtp, CmpOpExt::Slt),
            FpCmpOp::Le => (RoundingMode::Rtn, CmpOpExt::Sle),
            FpCmpOp::Gt => (RoundingMode::Rtn, CmpOpExt::Sgt),
            FpCmpOp::Ge => (RoundingMode::Rtp, CmpOpExt::Sge),
            FpCmpOp::Eq => (RoundingMode::Rtz, CmpOpExt::Eq),
        };
        let (Some(rank), Some(rounded)) = (q.order_rank(), q.round(f, mode)) else {
            return Ok(None);
        };
        let finite = if cmp == FpCmpOp::Eq && Rational::finite(f, &rounded) != Some(q) {
            self.cx.bool(false)?
        } else {
            let value = self.cx.constant(&rounded)?;
            self.cx.fp_cmp(f, cmp, e, value)?
        };
        let bound = self.cx.constant(&rank)?;
        self.exceptions(e, f, finite, |s, which| {
            let raw = s.fp_choice(f, which, rank.width())?;
            s.cx.cmp(order, raw, bound)
        })
        .map(Some)
    }

    pub(super) fn project_real(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        e: Expr,
        f: FpFormat,
    ) -> Result<Val, Error> {
        if f.eb() > 11 || f.sb() > 53 {
            return Err(sx.err(
                id,
                "a symbolic real projection needs at most 11 exponent bits and 53 significand bits",
            ));
        }
        #[cfg(feature = "prove")]
        if self.model.is_some() {
            let key = self.projection_key(e, f)?;
            return self.read_projection(sx, id, key);
        }
        Ok(Val::Projection(e, f))
    }

    pub(super) fn read_projection(
        &mut self,
        _sx: &Sx<'s>,
        _id: u32,
        key: Expr,
    ) -> Result<Val, Error> {
        #[cfg(feature = "prove")]
        if let Some(model) = self.model {
            let r = model
                .value(self.cx, key)?
                .as_ref()
                .and_then(crate::fp::exact::Rational::from_order_rank)
                .ok_or_else(|| _sx.err(_id, "no real value in this model"))?;
            return self.save_real(r);
        }
        Ok(Val::RealKey(key))
    }

    fn key(&mut self, sx: &Sx<'s>, id: u32, v: Val) -> Result<Expr, Error> {
        if let Val::Projection(e, f) = v {
            return self.projection_key(e, f);
        }
        if let Val::RealKey(e) = v {
            return Ok(e);
        }
        let bits = self
            .as_real(v)?
            .and_then(|r| r.order_rank())
            .ok_or_else(|| {
                sx.err(
                    id,
                    "expected a projected real or a literal in the exact comparison range",
                )
            })?;
        self.cx.constant(&bits)
    }

    pub(super) fn compare_reals(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        op: &str,
        args: &[(u32, Val)],
    ) -> Result<Val, Error> {
        if let ("ite", &[(_, Val::Bool(c)), (i, t), (j, f)]) = (op, args) {
            let yes = self.key(sx, i, t)?;
            let no = self.key(sx, j, f)?;
            let e = self.cx.select(c, yes, no)?;
            return self.read_projection(sx, id, e);
        }
        let cmp = match op {
            "=" | "distinct" => FpCmpOp::Eq,
            "<" => FpCmpOp::Lt,
            "<=" => FpCmpOp::Le,
            ">" => FpCmpOp::Gt,
            ">=" => FpCmpOp::Ge,
            _ => {
                return Err(sx.err(
                    id,
                    "symbolic fp.to_real terms support only comparisons and conditionals",
                ));
            }
        };
        if args.len() < 2 {
            return Err(sx.err(id, "expected at least two real operands"));
        }
        if let &[(_, a), (_, b)] = args {
            let reverse = match cmp {
                FpCmpOp::Lt => FpCmpOp::Gt,
                FpCmpOp::Le => FpCmpOp::Ge,
                FpCmpOp::Gt => FpCmpOp::Lt,
                FpCmpOp::Ge => FpCmpOp::Le,
                FpCmpOp::Eq => FpCmpOp::Eq,
            };
            for (v, c, test) in [(a, b, cmp), (b, a, reverse)] {
                if let Val::Projection(e, f) = v
                    && let Some(q) = self.as_real(c)?
                    && let Some(answer) = self.compare_literal(e, f, test, q)?
                {
                    return Ok(Val::Bool(if op == "distinct" {
                        self.cx.un(UnOp::Not, answer)?
                    } else {
                        answer
                    }));
                }
            }
        }
        let keys = args
            .iter()
            .map(|&(i, v)| self.key(sx, i, v))
            .collect::<Result<Vec<_>, _>>()?;
        let order = match cmp {
            FpCmpOp::Lt => CmpOpExt::Slt,
            FpCmpOp::Le => CmpOpExt::Sle,
            FpCmpOp::Gt => CmpOpExt::Sgt,
            FpCmpOp::Ge => CmpOpExt::Sge,
            FpCmpOp::Eq => CmpOpExt::Eq,
        };
        self.comparisons(keys.len(), op == "distinct", |this, i, j| {
            let test = this.cx.cmp(order, keys[i], keys[j])?;
            if op == "distinct" {
                this.cx.un(UnOp::Not, test)
            } else {
                Ok(test)
            }
        })
    }
}
