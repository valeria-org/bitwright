//! Reuse of a satisfying assignment as the assertion stack changes.

use super::{BitVec, Context, Error, Expr, Model, Solver, default_for_symbol};
use crate::SymbolKey;

pub(super) enum Reuse {
    /// The retained model also satisfies the suffix and this check's assumptions.
    Holds,
    /// The suffix and assumptions share no symbols with the retained prefix.
    Independent,
    /// Reconsider the entire question.
    Full,
}

/// The solver's retained model is sorted by key and binds every word in the
/// assertions it satisfies. Individual slice answers need not be sorted.
pub(super) fn lookup(model: &Model, key: &SymbolKey) -> Option<BitVec> {
    let i = model.binary_search_by(|(k, _)| k.cmp(key)).ok()?;
    Some(model[i].1)
}

/// Read only the part of the previous model needed by this slice. In particular,
/// do not build a map of *every* binding for *each* independent slice.
pub(super) fn project(cx: &mut Context, es: &[Expr], model: &Model) -> Result<Model, Error> {
    let symbols = cx.symbols_in(es)?;
    let mut values = Vec::with_capacity(symbols.len());
    for id in symbols {
        if let (Some(k), Some(w)) = (cx.symbol_key(id), cx.symbol_width(id)) {
            let v = lookup(model, k)
                .filter(|v| v.width() == w)
                .unwrap_or_else(|| default_for_symbol(cx, k, w));
            values.push((k.clone(), v));
        }
    }
    Ok(values)
}

/// Commit updates only once all slices succeeded. Inserting a small extension
/// in place avoids copying and sorting the entire model on each check.
pub(super) fn merge(model: &mut Model, mut updates: Model) {
    if updates.len() <= 8 {
        for (k, v) in updates {
            match model.binary_search_by(|(key, _)| key.cmp(&k)) {
                Ok(i) => model[i].1 = v,
                Err(i) => model.insert(i, (k, v)),
            }
        }
    } else {
        // Stable sorting and retaining the first binding gives updates priority.
        updates.append(model);
        updates.sort_by(|(a, _), (b, _)| a.cmp(b));
        updates.dedup_by(|(a, _), (b, _)| a == b);
        *model = updates;
    }
}

impl Solver {
    pub(super) fn reuse(&mut self, cx: &mut Context, assumptions: &[Expr]) -> Result<Reuse, Error> {
        let Some(model) = self.model.as_mut() else {
            return Ok(Reuse::Full);
        };
        if self.model_prefix.is_empty() {
            return Ok(Reuse::Full);
        }
        let suffix = &self.assertions[self.model_prefix.end..];
        if suffix.is_empty() && assumptions.is_empty() {
            return Ok(Reuse::Holds);
        }
        let added: Vec<_> = suffix.iter().chain(assumptions).copied().collect();
        let mut values = project(cx, &added, model)?;
        // An omitted *array* binding can mean the zero array, so lack of a
        // binding alone cannot show independence for an array expression.
        if self.cfg.slice
            && !added.iter().any(|e| cx.has_arrays(e.index()))
            && values.iter().all(|(k, _)| lookup(model, k).is_none())
        {
            return Ok(Reuse::Independent);
        }
        let arrays = self.array_model.as_deref().unwrap_or(&[]);
        if super::holds_with_arrays(cx, &added, &values, arrays)? {
            values.retain(|(k, _)| lookup(model, k).is_none());
            merge(model, values);
            return Ok(Reuse::Holds);
        }
        Ok(Reuse::Full)
    }
}
