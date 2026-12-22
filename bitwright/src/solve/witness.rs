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
    pub(super) fn reuse(
        &mut self,
        cx: &mut Context,
        assumptions: &[Expr],
        deadline: Option<crate::engine::Deadline<'_>>,
    ) -> Result<Reuse, Error> {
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
        if super::holds_with_arrays_until(cx, &added, &values, arrays, deadline)? == Some(true) {
            values.retain(|(k, _)| lookup(model, k).is_none());
            merge(model, values);
            return Ok(Reuse::Holds);
        }
        Ok(Reuse::Full)
    }
}

#[cfg(feature = "smtlib")]
impl Solver {
    /// New comparisons may refer to old numeric variables via *fresh*
    /// Boolean symbols. Set their bits from the retained numeric model.
    /// No new binding is committed unless the whole suffix holds.
    pub(crate) fn replay_arithmetic(
        &mut self,
        cx: &mut Context,
        assumptions: &[Expr],
        mut comparison: impl FnMut(crate::SymbolId) -> Result<Option<bool>, Error>,
    ) -> Result<bool, Error> {
        let Some(model) = self.model.as_mut() else {
            return Ok(false);
        };
        let suffix = &self.assertions[self.model_prefix.end..];
        if !suffix.is_empty() || !assumptions.is_empty() {
            let added: Vec<_> = suffix.iter().chain(assumptions).copied().collect();
            let mut values = Vec::new();
            for id in cx.symbols_in(&added)? {
                let key = cx.symbol_key(id).expect("live symbol");
                let old = lookup(model, key);
                let value = match comparison(id) {
                    Ok(Some(b)) => BitVec::from_bool(b),
                    Ok(None) => old.unwrap_or_else(|| BitVec::from_bool(false)),
                    // A candidate may exceed the numeric representation
                    // while a different satisfying model fits.
                    Err(_) => return Ok(false),
                };
                if old.is_some_and(|v| v != value) {
                    return Ok(false);
                }
                values.push((key.clone(), value));
            }
            if !super::holds(cx, &added, &values)? {
                return Ok(false);
            }
            values.retain(|(key, _)| lookup(model, key).is_none());
            merge(model, values);
        }
        self.accept_last_model();
        Ok(true)
    }
}
