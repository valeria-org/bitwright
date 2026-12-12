//! An unconditional, bounded rewrite over the store DAG. A previously read
//! node has the same normalized result under any path. Do not query facts
//! here: in particular, no demanded mask may be inferred from just one user.
use super::{Budget, Context, Cost, End, Error, IdMap, OpCode, Res, Store};
use crate::{BinOp, UnOp};

impl Store {
    pub(super) fn normalize(&mut self, root: u32, limit: Budget) -> Result<(Res, Cost), Error> {
        let unchanged = || {
            Ok((
                Res::Simplified {
                    expr: root,
                    end: End::Completed,
                },
                Cost::default(),
            ))
        };
        let cap = limit.node_visits.min(limit.rewrites).min(8192);
        // Even when a full table scan would be too costly, large select
        // trees still admit a single bounded pass over their guards.
        let tables = cap.min(limit.pass_work / 32).min(limit.new_nodes / 4);
        let cap = if self.cx.meta[root as usize].ops & (1 << OpCode::Select as u8) != 0 {
            cap.min(limit.pass_work / 16).min(limit.new_nodes / 2)
        } else {
            tables
        };
        // Keep extension boundaries, array sorts and float payloads intact.
        if cap < 16 || self.cx.meta[root as usize].ops >> (OpCode::Ext1o0 as u8) != 0 {
            return unchanged();
        }
        let mut left = cap;
        let Ok(order) = self.cx.try_post_order_ids(&[root], |_| false, &mut || {
            left = left.checked_sub(1).ok_or(())?;
            Ok::<_, ()>(())
        }) else {
            return unchanged();
        };
        if order.len() < 16 {
            return unchanged();
        }
        let mut cost = Cost {
            tasks: 1,
            ..Cost::default()
        };
        cost.simplify.node_visits = order.len() as u64;
        // Reserve a rebuild and up to three constructors for an affine
        // result per visited node. Charge identically on shared subgraphs.
        let full = order.len() as u64 <= tables;
        let constructors = if full { 4 } else { 2 };
        cost.simplify.pass_work = 8 * constructors * order.len() as u64;
        cost.simplify.rewrites = order.len() as u64;
        cost.simplify.new_nodes = constructors * order.len() as u64;
        // The cheaper walk has a different normal form. It can neither
        // seed nor read the full table cache, regardless of query order.
        let mut local = IdMap::default();
        let normal = if full { &mut self.normal } else { &mut local };
        for i in order {
            if normal.contains_key(&i) {
                continue;
            }
            let node = self.cx.node(i);
            let mut kids = [0u32; 3];
            let mut changed = false;
            for (p, c) in node.children().enumerate() {
                kids[p] = normal[&c];
                changed |= kids[p] != c;
            }
            if node.op == OpCode::Select {
                // Prune only this pair of edges. A shared inner select may
                // still need both arms when used outside the outer guard.
                kids[1] = super::arms::arm(&self.cx, kids[0], true, kids[1]);
                kids[2] = super::arms::arm(&self.cx, kids[0], false, kids[2]);
                changed |= kids[1] != node.b || kids[2] != node.c;
            }
            let mut id = if changed {
                self.cx.rebuild(i, kids)?
            } else {
                i
            };
            if full && self.cx.wid(id) <= 64 {
                id = reduce(&mut self.cx, id)?;
            }
            normal.insert(i, id);
        }
        Ok((
            Res::Simplified {
                expr: normal[&root],
                end: End::Completed,
            },
            cost,
        ))
    }
}

/// A bitwise region over at most two words. Each column gives all bits of the
/// result for one assignment to the two input bits. Arbitrary constants
/// remain in their bit positions. There is no variable shift or carry here.
#[derive(Default)]
struct Columns {
    inputs: [Option<u32>; 2],
}
impl Columns {
    fn read(&mut self, cx: &Context, id: u32, depth: u8) -> Option<[u64; 4]> {
        let x = cx.node(id);
        if x.op == OpCode::Const {
            return Some([cx.const_val(id)?.limbs()[0]; 4]);
        }
        if depth != 0 {
            match x.op {
                OpCode::Not => return Some(self.read(cx, x.a, depth - 1)?.map(|t| !t)),
                OpCode::And | OpCode::Or | OpCode::Xor => {
                    let a = self.read(cx, x.a, depth - 1)?;
                    let b = self.read(cx, x.b, depth - 1)?;
                    return Some(std::array::from_fn(|i| match x.op {
                        OpCode::And => a[i] & b[i],
                        OpCode::Or => a[i] | b[i],
                        _ => a[i] ^ b[i],
                    }));
                }
                _ => {}
            }
        }
        if *self.inputs[0].get_or_insert(id) == id {
            Some([0, !0, 0, !0])
        } else if *self.inputs[1].get_or_insert(id) == id {
            Some([0, 0, !0, !0])
        } else {
            None
        }
    }
}
fn reduce(cx: &mut Context, id: u32) -> Result<u32, Error> {
    let x = cx.node(id);
    let w = x.width;
    let mask = u64::MAX >> (64 - w);
    if matches!(x.op, OpCode::And | OpCode::Or | OpCode::Xor) && cx.meta[id as usize].tree >= 6 {
        let mut cols = Columns::default();
        if let Some(table) = cols.read(cx, id, 4)
            && let Some(a) = cols.inputs[0]
        {
            let [k, p, q, s] = table.map(|v| v & mask);
            let (dx, dy) = (k ^ p, k ^ q);
            if k ^ s == dx ^ dy && (dx == 0 || dx == mask) && (dy == 0 || dy == mask) {
                let b = cols.inputs[1];
                let base = match (dx != 0, dy != 0, b) {
                    (false, false, _) => return cx.mk_const_u64(w, k),
                    (true, false, _) => a,
                    (false, true, Some(y)) => y,
                    (true, true, Some(y)) => cx.c_bin(BinOp::Xor, a, y)?,
                    _ => return Ok(id),
                };
                if k == 0 {
                    return Ok(base);
                }
                if k == mask {
                    return cx.c_un(UnOp::Not, base);
                }
                let c = cx.mk_const_u64(w, k)?;
                return cx.c_bin(BinOp::Xor, base, c);
            }
        }
    }
    if x.op == OpCode::Add {
        // (v * k + ~v * k) * c == -k * c in the operand ring.
        let (a, b) = (cx.node(x.a), cx.node(x.b));
        if a.op == OpCode::Mul && b.op == OpCode::Mul && a.b == b.b {
            let mut p = a.a;
            let mut q = b.a;
            let common = if let (Some((f, u, v)), true) = (factors(cx, p, q), cx.is_const(a.b)) {
                p = u;
                q = v;
                Some(f)
            } else {
                None
            };
            if complements(cx, p, q, mask) {
                let k = match common {
                    Some(f) => cx.c_bin(BinOp::Mul, f, a.b)?,
                    None => a.b,
                };
                return cx.c_un(UnOp::Neg, k);
            }
        }
    }
    Ok(id)
}

fn factors(cx: &Context, a: u32, b: u32) -> Option<(u32, u32, u32)> {
    let (a, b) = (cx.node(a), cx.node(b));
    if a.op != OpCode::Mul || b.op != OpCode::Mul {
        return None;
    }
    for (f, u) in [(a.a, a.b), (a.b, a.a)] {
        if f == b.a {
            return Some((f, u, b.b));
        }
        if f == b.b {
            return Some((f, u, b.a));
        }
    }
    None
}

fn complements(cx: &Context, x: u32, y: u32, mask: u64) -> bool {
    let (a, b) = (cx.node(x), cx.node(y));
    (a.op == OpCode::Not && a.a == y)
        || (b.op == OpCode::Not && b.a == x)
        || (a.op == OpCode::Xor
            && b.op == OpCode::Xor
            && a.a == b.a
            && matches!((cx.const_val(a.b),cx.const_val(b.b)),(Some(p),Some(q)) if p.limbs()[0]^q.limbs()[0]==mask))
}
