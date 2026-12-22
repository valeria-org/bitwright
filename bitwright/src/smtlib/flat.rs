//! Read a flat, weighted row without allocating a numeric term for
//! each intermediate literal, product and sum. All other syntax goes
//! through the regular term reader, including functions and bindings.

use super::super::Tok;
use super::{Error, Expr, Form, Number, State, Sx, Val};

fn coefficient(sx: &Sx<'_>, id: u32, real: bool) -> Option<Number> {
    let literal = |id| {
        if let Tok::Lit(text) = sx.tok(id) {
            Number::parse(text, real).ok()
        } else {
            None
        }
    };
    if let Some(&[op, n]) = sx.list(id)
        && sx.sym(op) == Some("-")
    {
        literal(n)?.negate().ok()
    } else {
        literal(id)
    }
}

impl<'s> State<'_, 's> {
    pub(in crate::smtlib::import) fn flat_bound(
        &mut self,
        sx: &Sx<'s>,
        op: &str,
        lhs: u32,
        rhs: u32,
    ) -> Option<Result<Expr, Error>> {
        let t = self.env.arithmetic.as_deref()?;
        if !t.linear
            || t.mixed.is_some()
            || !self.env.ufs.is_empty()
            || !self.env.funs.is_empty()
            || self.scope.len() != 0
            || !self.forced.is_empty()
        {
            return None;
        }
        let real = t.real;
        let reverse = matches!(op, ">" | ">=");
        let b = coefficient(sx, rhs, real)?;
        let offset = if reverse { b } else { b.negate().ok()? };
        let terms = match sx.list(lhs) {
            Some([head, args @ ..]) if sx.sym(*head) == Some("+") && args.len() >= 2 => args,
            _ => std::slice::from_ref(&lhs),
        };
        let mut row = Vec::with_capacity(terms.len());
        for &id in terms {
            let (factor, symbol) = if let Some(&[mul, a, b]) = sx.list(id)
                && sx.sym(mul) == Some("*")
            {
                if let Some(c) = coefficient(sx, a, real) {
                    (c, b)
                } else {
                    (coefficient(sx, b, real)?, a)
                }
            } else {
                (Number::ONE, id)
            };
            let name = sx.sym(symbol)?;
            if matches!(name, "true" | "false") {
                return None;
            }
            let Val::Arithmetic(i) = self.lookup(name)? else {
                return None;
            };
            let f = &self.env.arithmetic.as_deref()?.terms[i as usize];
            let &[(v, Number::ONE)] = &*f.row else {
                return None;
            };
            if f.offset != Number::ZERO {
                return None;
            }
            if factor != Number::ZERO {
                row.push((
                    v,
                    if reverse {
                        factor.negate().ok()?
                    } else {
                        factor
                    },
                ));
            }
        }
        let f = Form::collect(row, offset).ok()?;
        Some(self.arithmetic_atom(&f, matches!(op, "<" | ">")))
    }
}
