//! Exact real models in one fixed algebraic extension.
//! Irrational results are SMT-LIB abstract values. A name is meaningful
//! only in get-value, after it was returned for the current model.

use super::{
    Atom, Error, Form, HashMap, ModelScalar, Number, Rc, Root, State, Sx, Theory, Tower,
    TowerValue, Val,
};
use core::cmp::Ordering;
use std::cell::RefCell;
use std::collections::HashSet;

#[derive(Default)]
struct Names {
    prefix: String,
    entries: Vec<ModelScalar>,
    ids: HashMap<ModelScalar, usize>,
}

// Keep the narrow basis for quadratic towers during model queries as
// well as search. Only public results and abstract names are widened.
enum ExactField {
    Square(Tower, Vec<TowerValue>),
    Polynomial(Box<Root>, Vec<ModelScalar>),
}

// Dispatch once per operation, before collecting or comparing operands.
macro_rules! in_field {
    ($field:expr, |$f:ident,$v:ident,$value:ident| $body:block) => {
        match $field {
            ExactField::Square($f, $v) => {
                type $value = TowerValue;
                $body
            }
            ExactField::Polynomial($f, $v) => {
                type $value = ModelScalar;
                $body
            }
        }
    };
}

impl Tower {
    fn order(&self, x: TowerValue, y: TowerValue) -> Result<Ordering, Error> {
        Ok(self.compare(x, y))
    }
}

impl Root {
    fn order(&self, x: ModelScalar, y: ModelScalar) -> Result<Ordering, Error> {
        self.compare(x, y)
    }
}

impl From<TowerValue> for ModelScalar {
    fn from(x: TowerValue) -> Self {
        let mut v = Self::ZERO.coefficients();
        v[..4].copy_from_slice(&x.coefficients());
        Self::from_coordinates(v)
    }
}

pub(super) struct ExactModel {
    field: ExactField,
    // Forms remain rational. Allocate a temporary column only for
    // a basis element that occurs in a get-value expression.
    basis: [Option<u32>; super::real_root::N - 1],
    names: RefCell<Names>,
}

impl ExactModel {
    pub(super) fn tower(field: Tower, values: impl IntoIterator<Item = TowerValue>) -> Self {
        Self::new(ExactField::Square(field, values.into_iter().collect()))
    }

    pub(super) fn root(field: Root, values: Vec<ModelScalar>) -> Self {
        Self::new(ExactField::Polynomial(Box::new(field), values))
    }

    fn new(field: ExactField) -> Self {
        Self {
            field,
            basis: [None; super::real_root::N - 1],
            names: RefCell::default(),
        }
    }

    pub(super) fn truncate(&mut self, n: usize) {
        match &mut self.field {
            ExactField::Square(_, v) => v.truncate(n + 1),
            ExactField::Polynomial(_, v) => v.truncate(n + 1),
        }
        self.basis = self.basis.map(|v| v.filter(|&i| i as usize <= n));
    }

    pub(super) fn at(&self, i: usize) -> Option<ModelScalar> {
        match &self.field {
            ExactField::Square(_, v) => v.get(i).copied().map(Into::into),
            ExactField::Polynomial(_, v) => v.get(i).copied(),
        }
    }

    pub(super) fn read(&self, t: &Theory, term: &Form) -> Result<String, Error> {
        in_field!(&self.field, |f, values, V| {
            let x = t.exact_form(values, &term.row, term.offset, V::row, |x, y| f.times(x, y))?;
            Ok(self.text(x))
        })
    }

    pub(super) fn text(&self, x: impl Into<ModelScalar>) -> String {
        let x = x.into();
        if let Some(v) = x.as_rational() {
            return v.text(true);
        }
        let mut names = self.names.borrow_mut();
        let id = match names.ids.get(&x) {
            Some(&id) => id,
            None => {
                let id = names.entries.len();
                names.entries.push(x);
                names.ids.insert(x, id);
                id
            }
        };
        format!("(as {}{id} Real)", names.prefix)
    }

    fn resolve(&self, name: &str) -> Option<ModelScalar> {
        let names = self.names.borrow();
        let s = name.strip_prefix(&names.prefix)?;
        if s.starts_with('+') || (s.len() > 1 && s.starts_with('0')) {
            return None;
        }
        names.entries.get(s.parse::<usize>().ok()?).copied()
    }
}

impl super::super::Env {
    pub(in crate::smtlib) fn begin_model(&mut self, epoch: u32) {
        let Some(model) = self.arithmetic.as_mut().and_then(|t| t.exact.as_mut()) else {
            return;
        };
        // Include declared and defined names, including quoted names.
        let mut prefix = format!("@bw_real_{epoch}_");
        let extra = self
            .globals
            .keys()
            .chain(self.funs.keys())
            .chain(self.ufs.keys())
            .filter_map(|s| s.strip_prefix(&prefix))
            .map(|s| 1 + s.bytes().take_while(|&b| b == b'_').count())
            .max()
            .unwrap_or_default();
        prefix.extend(std::iter::repeat_n('_', extra));
        *model.names.get_mut() = Names {
            prefix,
            ..Names::default()
        };
    }
}

impl Theory {
    pub(in crate::smtlib) fn issued_names(&self) -> usize {
        self.exact
            .as_ref()
            .map_or(0, |m| m.names.borrow().entries.len())
    }

    // A get-value may format one result before a later result fails.
    // None of the new names were visible to the caller in that case.
    pub(in crate::smtlib) fn restore_names(&mut self, n: usize) {
        if let Some(model) = &mut self.exact {
            let names = model.names.get_mut();
            for x in names.entries.drain(n.min(names.entries.len())..) {
                names.ids.remove(&x);
            }
        }
    }

    pub(in crate::smtlib::import) fn reserved_value(&self, name: &str) -> bool {
        self.exact.as_ref().is_some_and(|m| {
            let names = m.names.borrow();
            !names.prefix.is_empty() && name.starts_with(&names.prefix)
        })
    }

    fn save_scalar<const N: usize>(&mut self, coordinates: [Number; N]) -> Result<Val, Error> {
        let mut rest = coordinates.into_iter();
        let offset = rest.next().expect("a constant coordinate");
        let mut row = Vec::new();
        for (i, k) in rest.enumerate() {
            if k == Number::ZERO {
                continue;
            }
            let basis = self.exact.as_ref().expect("algebraic model").basis[i];
            let j = if let Some(v) = basis {
                v
            } else {
                self.fresh(None, true)?;
                let n = self.variables.len();
                let m = self.exact.as_mut().expect("algebraic model");
                in_field!(&mut m.field, |_f, values, V| {
                    values.resize(n + 1, V::ZERO);
                    values[n] = V::basis(i);
                });
                m.basis[i] = Some(n as u32);
                n as u32
            };
            row.push((j, k));
        }
        // Earlier reads may have allocated these columns in any order.
        row.sort_unstable_by_key(|&(j, _)| j);
        self.save(
            Form {
                row: Rc::from(row),
                offset,
            },
            true,
        )
    }

    pub(super) fn model_atom(&self, atom: &Atom) -> Result<bool, Error> {
        if let Some(m) = &self.exact {
            in_field!(&m.field, |f, values, V| {
                let x = self.exact_form(values, &atom.row, Number::ZERO, V::row, |x, y| {
                    f.times(x, y)
                })?;
                Ok(atom.accepts(f.order(x, V::rational(atom.bound))?))
            })
        } else {
            atom.holds(&self.model_values(&atom.row)?)
        }
    }
}

impl<'s> State<'_, 's> {
    pub(in crate::smtlib::import) fn abstract_real(
        &mut self,
        name: &str,
    ) -> Option<Result<Val, Error>> {
        self.model?;
        // A stored function body is not part of this get-value command.
        // Its actual arguments may still have been abstract values.
        if self.expanding != 0 || self.scope.closed.is_some() {
            return None;
        }
        let t = self.env.arithmetic.as_mut()?;
        let x = t.exact.as_ref()?.resolve(name)?;
        Some(t.save_scalar(x.coefficients()))
    }

    pub(super) fn model_arithmetic(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        op: &str,
        terms: &[Form],
    ) -> Result<Val, Error> {
        let t = self.env.arithmetic.as_mut().expect("arithmetic");
        let m = t.exact.as_ref().expect("algebraic model");
        in_field!(&m.field, |f, values, V| {
            let xs = terms
                .iter()
                .map(|term| {
                    t.exact_form(values, &term.row, term.offset, V::row, |x, y| f.times(x, y))
                })
                .collect::<Result<Vec<_>, _>>()?;
            if op == "-" && xs.len() == 1 {
                return t.save_scalar(xs[0].negate()?.coefficients());
            }
            if xs.len() < 2 {
                return Err(sx.err(id, "expected at least two operands"));
            }
            // A model has one fixed, independent basis. Exact coordinate
            // equality is enough for = and distinct. All operands have
            // already been checked and evaluated before any short circuit.
            let comparison = match op {
                "=" => Some(xs[1..].iter().all(|x| *x == xs[0])),
                "distinct" if xs.len() <= 8 => {
                    Some(xs.iter().enumerate().all(|(i, x)| !xs[..i].contains(x)))
                }
                "distinct" => {
                    let mut seen = HashSet::with_capacity(xs.len());
                    Some(xs.iter().all(|x| seen.insert(x)))
                }
                "<" | "<=" | ">" | ">=" => {
                    let mut ok = true;
                    for pair in xs.windows(2) {
                        let order = f.order(pair[0], pair[1])?;
                        ok = match op {
                            "<" => order.is_lt(),
                            "<=" => order.is_le(),
                            ">" => order.is_gt(),
                            _ => order.is_ge(),
                        };
                        if !ok {
                            break;
                        }
                    }
                    Some(ok)
                }
                _ => None,
            };
            if let Some(ok) = comparison {
                return Ok(Val::Bool(self.cx.bool(ok)?));
            }
            let mut value = xs[0];
            for &x in &xs[1..] {
                value = match op {
                    "+" => value.add_scaled(Number::ONE, x)?,
                    "-" => value.add_scaled(Number::MINUS_ONE, x)?,
                    "*" => f.times(value, x)?,
                    // Only models without constrained division applications
                    // enter this path. Choose zero uniformly at zero.
                    "/" if x == V::ZERO => V::ZERO,
                    "/" => f.divide(value, x)?,
                    _ => return Err(Error::Unsupported(format!("the arithmetic operator {op}"))),
                };
            }
            t.save_scalar(value.coefficients())
        })
    }
}
