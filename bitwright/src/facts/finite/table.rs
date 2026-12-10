use super::{BTreeSet, BitVec, OpCode, Path, Search, Values, facts_at};

impl Search<'_> {
    pub(super) fn table_read(
        &mut self,
        array: u32,
        index: u32,
        depth: u8,
        path: Path,
    ) -> Option<Values> {
        if self.cx.node(array).op == OpCode::ArrSym {
            return None;
        }
        let mut out = BTreeSet::new();
        if let Some(keys) = self.values(index, depth, path) {
            for key in keys.iter() {
                self.read_index(array, index, Some(key), depth, path, &mut out)?;
            }
        } else {
            // Even an unknown index can have a finite image in a table whose
            // stored values and default are all bounded.
            self.read_index(array, index, None, depth, path, &mut out)?;
        }
        self.collect(out)
    }

    fn read_index(
        &mut self,
        array: u32,
        index: u32,
        key: Option<&BitVec>,
        depth: u8,
        path: Path,
        out: &mut BTreeSet<BitVec>,
    ) -> Option<()> {
        let mut pending = vec![(array, path)];
        while let Some((id, path)) = pending.pop() {
            self.spend(1)?;
            let n = self.cx.node(id);
            let value = match n.op {
                OpCode::ArrConst => n.a,
                OpCode::ArrStore => {
                    let hit = self.store_matches(n.b, index, key, path);
                    if hit != Some(true) {
                        pending.push((n.a, path));
                    }
                    if hit == Some(false) {
                        continue;
                    }
                    n.c
                }
                OpCode::ArrIte => {
                    self.visit_arms(n, path, |arm, next| pending.push((arm, next)));
                    continue;
                }
                // An unconstrained base can supply any element at this index.
                _ => return None,
            };
            let values = self.values(value, depth, path)?;
            self.spend(values.len())?;
            out.extend(values.iter().copied());
            if out.len() > self.limit {
                return None;
            }
        }
        Some(())
    }

    fn store_matches(
        &mut self,
        write: u32,
        read: u32,
        key: Option<&BitVec>,
        path: Path,
    ) -> Option<bool> {
        if write == read {
            return Some(true);
        }
        if let (Some(key), Some(address)) = (key, self.cx.const_val(write)) {
            return Some(address == *key);
        }
        if (path.len != 0 || self.scoped)
            && let Some(equal) = self.path_bounds(path).decide(crate::CmpOp::Eq, write, read)
        {
            return Some(equal);
        }
        let key = key?;
        let local = if path.len == 0 {
            None
        } else {
            self.path_bounds(path).fact(write)
        };
        let facts = local.or_else(|| facts_at(self.cx, self.scoped, write))?;
        if !facts.contains(key) {
            Some(false)
        } else {
            facts.as_constant().map(|v| v == *key)
        }
    }
}
