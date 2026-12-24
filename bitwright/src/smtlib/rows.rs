//! Two-dimensional arrays in solver sessions.
//!
//! Each observed outer index has a native array as its row. Equal indices
//! must pick the same row of a symbol, so repeated reads select the first
//! matching row. Stores and conditionals are evaluated at the index.
//! A false equality has a witness. A true equality is enforced at all
//! observed indices, including stores and future observations.
//!
//! An extra row represents all unobserved indices. Require equality there
//! only while some index is guaranteed to remain untouched. Otherwise
//! enumerate the whole domain (then no larger than the observed set).
//! Earlier default obligations remain satisfiable by choosing the rows at
//! one index absent from the last prefix that required a default. These
//! rows are private and independent of all later reads.
use super::{ArraySort, CellSort, Sort, State, Sx, Val};
use crate::{ArrayExpr, BinOp, BitVec, Error, Expr, UnOp, ops::CmpOpExt};
use std::collections::{HashMap, hash_map::Entry};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(in crate::smtlib) struct Shape {
    pub(in crate::smtlib) index: CellSort,
    pub(in crate::smtlib) row: ArraySort,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Node {
    Symbol,
    Constant(ArrayExpr),
    Store(u32, Expr, ArrayExpr),
    Ite(Expr, u32, u32),
}

#[derive(Clone, Copy)]
struct Equality {
    shape: Shape,
    flag: Expr,
    a: u32,
    b: u32,
}

#[derive(Default)]
pub(in crate::smtlib) struct Arrays {
    nodes: Vec<(Shape, Node)>,
    shared: HashMap<(Shape, Node), u32>,
    pub(in crate::smtlib) symbols: Vec<(String, u32, Shape)>,
    indices: Vec<(Shape, Expr)>,
    equalities: Vec<Equality>,
    reads: HashMap<(u32, Option<Expr>), ArrayExpr>,
    journal: Vec<(u32, Option<Expr>)>,
}

#[derive(Clone, Default)]
pub(super) struct Mark(usize, usize, usize, usize, usize);

impl Arrays {
    pub(super) fn mark(&self) -> Mark {
        Mark(
            self.nodes.len(),
            self.symbols.len(),
            self.indices.len(),
            self.equalities.len(),
            self.journal.len(),
        )
    }

    pub(super) fn forget(&mut self, mark: &Mark) {
        for key in self.nodes.drain(mark.0..) {
            if !matches!(key.1, Node::Symbol) {
                self.shared.remove(&key);
            }
        }
        self.symbols.truncate(mark.1);
        self.indices.truncate(mark.2);
        self.equalities.truncate(mark.3);
        self.forget_reads(mark.4);
    }

    fn forget_reads(&mut self, len: usize) {
        for key in self.journal.drain(len..) {
            self.reads.remove(&key);
        }
    }

    #[cfg(feature = "prove")]
    pub(in crate::smtlib) fn in_use(&self) -> bool {
        !self.nodes.is_empty()
    }

    fn node(&mut self, shape: Shape, node: Node) -> Val {
        let id = self.nodes.len() as u32;
        // Preserve the equality cache across repeated applications. Every
        // symbol is fresh, including an unconstrained function result.
        let key = (shape, node);
        if !matches!(node, Node::Symbol) {
            match self.shared.entry(key) {
                Entry::Occupied(entry) => return Val::Rows(*entry.get(), shape),
                Entry::Vacant(entry) => {
                    entry.insert(id);
                }
            }
        }
        self.nodes.push(key);
        Val::Rows(id, shape)
    }

    pub(super) fn symbol(&mut self, shape: Shape, name: Option<&str>) -> Val {
        if let Some(name) = name {
            self.symbols
                .push((name.to_owned(), self.nodes.len() as u32, shape));
        }
        self.node(shape, Node::Symbol)
    }

    pub(super) fn ite(&mut self, shape: Shape, c: Expr, a: u32, b: u32) -> Val {
        self.node(shape, Node::Ite(c, a, b))
    }

    fn points(&self, shape: Shape) -> Vec<Expr> {
        self.indices
            .iter()
            .filter_map(|&(s, i)| (s == shape).then_some(i))
            .collect()
    }
}

impl<'s> State<'_, 's> {
    fn reading_model(&self) -> bool {
        #[cfg(feature = "prove")]
        {
            self.model.is_some()
        }
        #[cfg(not(feature = "prove"))]
        {
            false
        }
    }

    pub(super) fn constant_rows(&mut self, shape: Shape, value: Val) -> Result<Val, Error> {
        if self.env.session
            && let Val::ArrNode(a, row) = value
            && row == shape.row
        {
            return Ok(self.env.rows.node(shape, Node::Constant(a)));
        }
        Err(Error::Unsupported(
            "expected a row of the declared array sort in a solver session".into(),
        ))
    }

    pub(super) fn rows_operator(
        &mut self,
        sx: &Sx<'s>,
        args: &[(u32, Val)],
        a: u32,
        shape: Shape,
    ) -> Result<Val, Error> {
        let index = self.cell(sx, args[1], shape.index)?;
        self.observe_row(shape, index)?;
        if args.len() == 2 {
            let row = self.row_at(shape, a, Some(index))?;
            return Ok(Val::ArrNode(row, shape.row));
        }
        self.check_sort(sx, args[2].0, args[2].1, Sort::Array(shape.row))?;
        let Val::ArrNode(row, _) = args[2].1 else {
            return Err(sx.err(args[2].0, "expected a row of the declared sort"));
        };
        // A read put back at the same address leaves the whole array
        // unchanged. Reuse an existing read without materializing a new row.
        if self.env.rows.reads.get(&(a, Some(index))) == Some(&row) {
            return Ok(Val::Rows(a, shape));
        }
        Ok(self.env.rows.node(shape, Node::Store(a, index, row)))
    }

    fn observe_row(&mut self, shape: Shape, index: Expr) -> Result<(), Error> {
        if self.env.rows.indices.contains(&(shape, index)) {
            return Ok(());
        }
        self.env.rows.indices.push((shape, index));
        if !self.reading_model() {
            for i in 0..self.env.rows.equalities.len() {
                let eq = self.env.rows.equalities[i];
                if eq.shape == shape {
                    self.agree(eq, Some(index))?;
                }
            }
        }
        Ok(())
    }

    pub(super) fn empty_row(&mut self, row: ArraySort) -> Result<ArrayExpr, Error> {
        let zero = self.cx.zero(row.element.width())?;
        self.cx.array_const(row.index.width(), zero)
    }

    fn symbol_row(
        &mut self,
        shape: Shape,
        a: u32,
        index: Option<Expr>,
    ) -> Result<ArrayExpr, Error> {
        let arrays = &self.env.rows;
        #[cfg(feature = "prove")]
        if let Some(model) = self.model {
            if let Some(i) = index {
                let missing = || Error::Unsupported("missing array index in model".into());
                let x = model.value(self.cx, i)?.ok_or_else(missing)?;
                for &(s, j) in &arrays.indices {
                    if s == shape
                        && let Some(&v) = arrays.reads.get(&(a, Some(j)))
                        && model.value(self.cx, j)?.ok_or_else(missing)? == x
                    {
                        return Ok(v);
                    }
                }
            }
            if let Some(&v) = arrays.reads.get(&(a, None)) {
                return Ok(v);
            }
            return self.empty_row(shape.row);
        }
        let mut row = self
            .cx
            .fresh_array_symbol(shape.row.index.width(), shape.row.element.width())?;
        if let Some(i) = index {
            for &(s, j) in &arrays.indices {
                if s == shape
                    && let Some(&other) = arrays.reads.get(&(a, Some(j)))
                {
                    let same = self.cx.cmp(CmpOpExt::Eq, i, j)?;
                    row = self.cx.array_ite(same, other, row)?;
                }
            }
        }
        Ok(row)
    }

    fn row_at(&mut self, shape: Shape, a: u32, index: Option<Expr>) -> Result<ArrayExpr, Error> {
        let mark = self.env.rows.journal.len();
        let result = self.cached_row(shape, a, index);
        if self.reading_model() {
            self.env.rows.forget_reads(mark);
        }
        result
    }

    // Evaluate the expression DAG in postorder. Long sequences of stores
    // and shared branches use neither the call stack nor repeated expansion.
    fn cached_row(
        &mut self,
        shape: Shape,
        a: u32,
        index: Option<Expr>,
    ) -> Result<ArrayExpr, Error> {
        let mut todo = vec![a];
        while let Some(&at) = todo.last() {
            let arrays = &self.env.rows;
            if arrays.reads.contains_key(&(at, index)) {
                todo.pop();
                continue;
            }
            let mut child = |id| {
                let v = arrays.reads.get(&(id, index)).copied();
                if v.is_none() {
                    todo.push(id);
                }
                v
            };
            let row = match arrays.nodes[at as usize].1 {
                Node::Symbol => self.symbol_row(shape, at, index)?,
                Node::Constant(v) => v,
                Node::Store(_, i, v) if index == Some(i) => v,
                Node::Store(base, i, v) => {
                    let Some(old) = child(base) else { continue };
                    if let Some(j) = index {
                        let same = self.cx.cmp(CmpOpExt::Eq, i, j)?;
                        self.cx.array_ite(same, v, old)?
                    } else {
                        old
                    }
                }
                Node::Ite(c, x, y) => {
                    let Some(left) = child(x) else { continue };
                    let Some(right) = child(y) else { continue };
                    self.cx.array_ite(c, left, right)?
                }
            };
            todo.pop();
            self.env.rows.reads.insert((at, index), row);
            self.env.rows.journal.push((at, index));
        }
        Ok(self.env.rows.reads[&(a, index)])
    }

    fn row_equal(
        &mut self,
        shape: Shape,
        a: u32,
        b: u32,
        index: Option<Expr>,
    ) -> Result<Expr, Error> {
        let x = self.row_at(shape, a, index)?;
        let y = self.row_at(shape, b, index)?;
        self.array_equal(Val::ArrNode(x, shape.row), Val::ArrNode(y, shape.row))
    }

    fn agree(&mut self, eq: Equality, index: Option<Expr>) -> Result<(), Error> {
        let same = self.row_equal(eq.shape, eq.a, eq.b, index)?;
        let different = self.cx.un(UnOp::Not, eq.flag)?;
        let constraint = self.cx.bin(BinOp::Or, different, same)?;
        self.env.out.assertions.push(constraint);
        Ok(())
    }

    pub(super) fn equal_rows(&mut self, shape: Shape, a: u32, b: u32) -> Result<Expr, Error> {
        if a == b {
            return self.cx.bool(true);
        }
        if let Some(eq) = self
            .env
            .rows
            .equalities
            .iter()
            .find(|e| (e.a == a && e.b == b) || (e.a == b && e.b == a))
        {
            return Ok(eq.flag);
        }
        let w = shape.index.width();
        // On very small domains, the constant rows give a complete test.
        // Subsequent reads already agree with these rows by congruence.
        if w.bits() <= 2 {
            let mut same = self.cx.bool(true)?;
            for k in 0..1_u64 << w.bits() {
                let key = self.cx.constant(&BitVec::wrapping_from_u64(w, k))?;
                self.observe_row(shape, key)?;
                let e = self.row_equal(shape, a, b, Some(key))?;
                same = self.cx.bin(BinOp::And, same, e)?;
            }
            return Ok(same);
        }
        let model = self.reading_model();
        let witness = if model {
            None
        } else {
            let index = self.private_symbol(w)?;
            self.observe_row(shape, index)?;
            Some(index)
        };
        let observed = self.env.rows.points(shape);
        let mut points = Vec::new();
        if let Some(size) = 1usize
            .checked_shl(w.bits().into())
            .filter(|&n| n <= observed.len())
        {
            for i in 0..size {
                let j = self.cx.constant(&BitVec::wrapping_from_u64(w, i as u64))?;
                self.observe_row(shape, j)?;
                points.push(Some(j));
            }
        } else {
            points.extend(observed.into_iter().map(Some));
            points.push(None);
        }
        if model {
            let mut same = self.cx.bool(true)?;
            for i in points {
                let e = self.row_equal(shape, a, b, i)?;
                same = self.cx.bin(BinOp::And, same, e)?;
            }
            return Ok(same);
        }
        let flag = self.row_equal(shape, a, b, witness)?;
        let eq = Equality { shape, flag, a, b };
        for i in points {
            if i != witness {
                self.agree(eq, i)?;
            }
        }
        self.env.rows.equalities.push(eq);
        Ok(flag)
    }

    #[cfg(feature = "prove")]
    pub(in crate::smtlib) fn model_rows(
        &mut self,
        shape: Shape,
        a: u32,
    ) -> Result<Interpretation, Error> {
        let model = self.model.expect("model query");
        let default = self.row_at(shape, a, None)?;
        let mut entries = Vec::new();
        let mut seen = std::collections::HashSet::new();
        for index in self.env.rows.points(shape) {
            if matches!(self.env.rows.nodes[a as usize].1, Node::Symbol)
                && !self.env.rows.reads.contains_key(&(a, Some(index)))
            {
                continue;
            }
            let key = model
                .value(self.cx, index)?
                .ok_or_else(|| Error::Unsupported("missing array index in model".into()))?;
            if seen.insert(key) {
                entries.push((key, self.row_at(shape, a, Some(index))?));
            }
        }
        Ok(Interpretation { default, entries })
    }
}

#[cfg(feature = "prove")]
pub(in crate::smtlib) struct Interpretation {
    pub(in crate::smtlib) default: ArrayExpr,
    pub(in crate::smtlib) entries: Vec<(BitVec, ArrayExpr)>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Context, Width};

    fn id(v: Val) -> u32 {
        let Val::Rows(i, _) = v else { unreachable!() };
        i
    }

    #[test]
    fn sharing_respects_shape_scope_and_fresh_symbols() -> Result<(), Error> {
        let mut cx = Context::new();
        let mut arrays = Arrays::default();
        let bit = CellSort::Bool;
        let shape = Shape {
            index: bit,
            row: ArraySort {
                index: bit,
                element: bit,
            },
        };
        let off = cx.bool(false)?;
        let row = cx.array_const(Width::W1, off)?;
        let a = id(arrays.symbol(shape, None));
        let b = id(arrays.symbol(shape, None));
        assert_ne!(a, b);
        let zero = id(arrays.node(shape, Node::Constant(row)));
        let other = Shape {
            index: CellSort::Bv(Width::W1),
            ..shape
        };
        assert_ne!(zero, id(arrays.node(other, Node::Constant(row))));
        let mark = arrays.mark();
        let store = Node::Store(a, off, row);
        let c = id(arrays.node(shape, store));
        let d = id(arrays.ite(shape, off, b, c));
        let size = arrays.nodes.len();
        for _ in 0..128 {
            assert_eq!(c, id(arrays.node(shape, store)));
            assert_eq!(d, id(arrays.ite(shape, off, b, c)));
        }
        assert_eq!(size, arrays.nodes.len());
        arrays.forget(&mark);
        assert_eq!(zero, id(arrays.node(shape, Node::Constant(row))));
        // The next fresh symbol reuses the slot where the store was.
        let fresh = id(arrays.symbol(shape, None));
        assert_eq!(fresh, c);
        assert_ne!(fresh, id(arrays.node(shape, store)));
        assert_ne!(d, id(arrays.ite(shape, off, b, fresh)));
        Ok(())
    }

    #[test]
    fn storing_a_cached_read_requires_the_same_table_and_address() -> Result<(), Error> {
        let mut cx = Context::new();
        let mut env = super::super::Env::new(true);
        let bodies = super::super::Bodies::default();
        let mut state = State::new(&mut cx, &mut env, &bodies);
        let sx = Sx::default();
        let bit = CellSort::Bool;
        let shape = Shape {
            index: bit,
            row: ArraySort {
                index: bit,
                element: bit,
            },
        };
        let a = state.env.rows.symbol(shape, None);
        let b = state.env.rows.symbol(shape, None);
        let i = Val::Bool(state.cx.bool(false)?);
        let j = Val::Bool(state.cx.bool(true)?);
        let row = state.rows_operator(&sx, &[(0, a), (0, i)], id(a), shape)?;
        let mut store = |table, key| {
            state.rows_operator(&sx, &[(0, table), (0, key), (0, row)], id(table), shape)
        };
        assert_eq!(a, store(a, i)?);
        assert_ne!(a, store(a, j)?);
        assert_ne!(b, store(b, i)?);
        Ok(())
    }
}
