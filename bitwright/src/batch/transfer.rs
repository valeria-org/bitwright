//! Dense scratch for the many short copies between callers, store and
//! workers. The map is reused only as storage. Each copy overwrites or
//! clears every entry it touched, even if a constructor rejected a node.
use super::{Context, Error};

#[derive(Default)]
pub(super) struct Transfer {
    ids: Vec<u32>,
    touched: Vec<u32>,
    stack: Vec<(u32, bool)>,
}

impl Transfer {
    pub(super) fn copy(
        &mut self,
        dst: &mut Context,
        src: &Context,
        root: u32,
    ) -> Result<u32, Error> {
        // Bound memory for long-lived arenas queried only sparsely.
        if src.len() > 1 << 20 {
            return Ok(dst.import(src, &[src.handle(root)])?[0].index());
        }
        if self.ids.len() < src.len() {
            self.ids.resize(src.len(), u32::MAX);
        }
        let result = self.walk(dst, src, root);
        self.stack.clear();
        for i in self.touched.drain(..) {
            self.ids[i as usize] = u32::MAX;
        }
        result
    }

    fn walk(&mut self, dst: &mut Context, src: &Context, root: u32) -> Result<u32, Error> {
        // Match Context::import_mapped's operand and symbol insertion order.
        self.stack.push((root, false));
        while let Some((i, expanded)) = self.stack.pop() {
            if self.ids[i as usize] != u32::MAX {
                continue;
            }
            let n = src.node(i);
            if !expanded && n.op.arity() != 0 {
                self.stack.push((i, true));
                for c in n.children() {
                    if self.ids[c as usize] == u32::MAX {
                        self.stack.push((c, false));
                    }
                }
                continue;
            }
            let mut kids = [0u32; 3];
            for (p, c) in n.children().enumerate() {
                kids[p] = self.ids[c as usize];
            }
            self.ids[i as usize] = dst.import_node(src, i, kids)?;
            self.touched.push(i);
        }
        Ok(self.ids[root as usize])
    }
}
