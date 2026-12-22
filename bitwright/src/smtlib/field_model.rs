//! One exact real quadratic extension for a verified SAT model.
//! Irrational results are SMT-LIB abstract values. A name is meaningful
//! only in get-value, after it was returned for the current model.

use super::{Atom, Error, Field, Form, HashMap, Number, Rc, Scalar, State, Sx, Theory, Val};
use std::cell::RefCell;

#[derive(Default)]
struct Names {
    prefix: String,
    entries: Vec<Scalar>,
    ids: HashMap<Scalar, usize>,
}

pub(super) struct QuadraticModel {
    pub(super) field: Field,
    pub(super) values: Vec<Scalar>,
    // Forms stay rational. During get-value, a single temporary column
    // represents the positive square root of the model's radicand.
    basis: Option<u32>,
    names: RefCell<Names>,
}

impl QuadraticModel {
    pub(super) fn new(field: Field, values: Vec<Scalar>) -> Self {
        Self {
            field,
            values,
            basis: None,
            names: RefCell::default(),
        }
    }

    pub(super) fn truncate(&mut self, n: usize) {
        self.values.truncate(n + 1);
        self.basis = self.basis.filter(|&i| i as usize <= n);
    }

    pub(super) fn text(&self, x: Scalar) -> String {
        if x.b == Number::ZERO {
            return x.a.text(true);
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

    fn resolve(&self, name: &str) -> Option<Scalar> {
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
        let Some(model) = self.arithmetic.as_mut().and_then(|t| t.quadratic.as_mut()) else {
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
        self.quadratic
            .as_ref()
            .map_or(0, |m| m.names.borrow().entries.len())
    }

    // A get-value may format one result before a later result fails.
    // None of the new names were visible to the caller in that case.
    pub(in crate::smtlib) fn restore_names(&mut self, n: usize) {
        if let Some(model) = &mut self.quadratic {
            let names = model.names.get_mut();
            for x in names.entries.drain(n.min(names.entries.len())..) {
                names.ids.remove(&x);
            }
        }
    }

    pub(in crate::smtlib::import) fn reserved_value(&self, name: &str) -> bool {
        self.quadratic.as_ref().is_some_and(|m| {
            let names = m.names.borrow();
            !names.prefix.is_empty() && name.starts_with(&names.prefix)
        })
    }

    fn save_scalar(&mut self, x: Scalar) -> Result<Val, Error> {
        if x.b == Number::ZERO {
            return self.save(Form::constant(x.a), true);
        }
        let basis = self.quadratic.as_ref().expect("quadratic model").basis;
        let v = if let Some(i) = basis {
            i
        } else {
            self.fresh(None, true)?;
            let n = self.variables.len();
            let m = self.quadratic.as_mut().expect("quadratic model");
            m.values.resize(n + 1, Scalar::ZERO);
            m.values[n] = Scalar {
                a: Number::ZERO,
                b: Number::ONE,
            };
            m.basis = Some(n as u32);
            n as u32
        };
        self.save(
            Form {
                row: Rc::from([(v, x.b)]),
                offset: x.a,
            },
            true,
        )
    }

    pub(super) fn model_atom(&self, atom: &Atom) -> Result<bool, Error> {
        if let Some(m) = &self.quadratic {
            let x = self.quadratic_form(m, &atom.row, Number::ZERO)?;
            Ok(atom.accepts(m.field.compare(x, Scalar::rational(atom.bound))))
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
        if self.expanding != 0 {
            return None;
        }
        let t = self.env.arithmetic.as_mut()?;
        let x = t.quadratic.as_ref()?.resolve(name)?;
        Some(t.save_scalar(x))
    }

    pub(super) fn model_arithmetic(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        op: &str,
        terms: &[Form],
    ) -> Result<Val, Error> {
        let t = self.env.arithmetic.as_mut().expect("arithmetic");
        let m = t.quadratic.as_ref().expect("quadratic model");
        let f = m.field;
        let xs = terms
            .iter()
            .map(|term| t.quadratic_form(m, &term.row, term.offset))
            .collect::<Result<Vec<_>, _>>()?;
        if op == "-" && xs.len() == 1 {
            return t.save_scalar(xs[0].negate()?);
        }
        if xs.len() < 2 {
            return Err(sx.err(id, "expected at least two operands"));
        }
        if matches!(op, "<" | "<=" | ">" | ">=" | "=" | "distinct") {
            return self.comparisons(xs.len(), op == "distinct", |this, i, j| {
                let order = f.compare(xs[i], xs[j]);
                this.cx.bool(match op {
                    "<" => order.is_lt(),
                    "<=" => order.is_le(),
                    ">" => order.is_gt(),
                    ">=" => order.is_ge(),
                    "=" => order.is_eq(),
                    _ => order.is_ne(),
                })
            });
        }
        let mut value = xs[0];
        for &x in &xs[1..] {
            value = match op {
                "+" => value.plus(x)?,
                "-" => value.add_scaled(Number::MINUS_ONE, x)?,
                "*" => f.times(value, x)?,
                // Only models without constrained division applications
                // enter this path. Choose zero uniformly at zero.
                "/" if x == Scalar::ZERO => Scalar::ZERO,
                "/" => f.divide(value, x)?,
                _ => return Err(Error::Unsupported(format!("the arithmetic operator {op}"))),
            };
        }
        t.save_scalar(value)
    }
}
