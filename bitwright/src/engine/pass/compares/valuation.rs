//! Let h(x) = ctz(x), including h(0) = W. Two words agree modulo 2^k
//! exactly when h(x ^ y) >= k, equivalently h(x - y) >= k. Only the
//! observed count is preserved. The underlying words need not agree.
use super::{BinOp, Context, Counter, Fin, OpCode, Runner, Step, Stop, UnOp, finish_word};
use crate::expr::Node;

fn odd(cx: &Context, x: u32) -> bool {
    let n = cx.node(x);
    let id = if n.op == OpCode::Or { n.b } else { x };
    cx.const_val(id).is_some_and(|k| k.bit(0) == Some(true))
}

// All these maps are permutations modulo 2^k for every k. A shared
// operand can depend on both words, since the argument is pointwise.
fn cancel(cx: &Context, x: Node, y: Node) -> Option<(u32, u32)> {
    if x.op != y.op {
        return None;
    }
    match x.op {
        OpCode::Neg | OpCode::Not => Some((x.a, y.a)),
        OpCode::Sub if x.a == y.a => Some((x.b, y.b)),
        OpCode::Sub if x.b == y.b => Some((x.a, y.a)),
        OpCode::Add | OpCode::Xor | OpCode::Mul => {
            for (p, k) in [(x.a, x.b), (x.b, x.a)] {
                if (y.a == k || y.b == k) && (x.op != OpCode::Mul || odd(cx, k)) {
                    return Some((p, if y.a == k { y.b } else { y.a }));
                }
            }
            None
        }
        _ => None,
    }
}

// h(a | b) >= k iff both words vanish modulo 2^k. In that case
// adding, subtracting or xoring a multiple of b into a is reversible.
fn row(cx: &Context, a: u32, b: u32) -> Option<u32> {
    let n = cx.node(a);
    if n.op == OpCode::Neg {
        return Some(n.a);
    }
    if matches!(n.op, OpCode::Add | OpCode::Sub | OpCode::Xor) {
        for (x, t) in [(n.a, n.b), (n.b, n.a)] {
            let m = cx.node(t);
            if t == b
                || (m.op == OpCode::Mul && (m.a == b || m.b == b))
                || (m.op == OpCode::Shl && m.a == b)
            {
                return Some(x);
            }
        }
    }
    None
}

// Distinguish an unsigned shift amount from a count of the same word.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Term {
    Unsigned(u32),
    Height(u32),
    Distance(u32, u32),
}

/// The *clipped* value min(W, constant + sum(terms)). Keep repeated
/// factors, and stop instead of expanding a shared product unboundedly.
#[derive(Default, PartialEq, Eq)]
struct Sum {
    constant: u16,
    terms: [Option<Term>; 6],
}

impl Sum {
    fn push(&mut self, t: Term) -> Option<()> {
        *self.terms.iter_mut().find(|p| p.is_none())? = Some(t);
        Some(())
    }
}

fn minimum(cx: &Context, id: u32) -> Option<(u32, u32)> {
    let n = cx.node(id);
    if n.width == 1 && n.op == OpCode::And {
        return Some((n.a, n.b));
    }
    if n.op != OpCode::Select {
        return None;
    }
    let test = cx.node(n.a);
    (matches!(test.op, OpCode::Ult | OpCode::Ule) && (test.a, test.b) == (n.b, n.c))
        .then_some((n.b, n.c))
}

fn literal(cx: &Context, id: u32) -> Option<u64> {
    cx.const_val(id)?.to_u64()
}

struct Scan<'a> {
    cx: &'a Context,
    w: u16,
    left: u32,
}

impl Scan<'_> {
    fn visit(&mut self) -> Option<()> {
        self.left = self.left.checked_sub(1)?;
        Some(())
    }

    fn distance(&mut self, mut x: u32, mut y: u32) -> Option<(u32, u32)> {
        loop {
            self.visit()?;
            let Some((a, b)) = cancel(self.cx, self.cx.node(x), self.cx.node(y)) else {
                return Some((x, y));
            };
            (x, y) = (a, b);
        }
    }

    // Only propose smaller replacements. In particular never expand
    // a bare ctz(product) into a larger sum and saturation test.
    fn shorten(&mut self, id: u32) -> Option<(u32, Option<(BinOp, u32)>)> {
        let n = self.cx.node(id);
        match n.op {
            OpCode::Neg => Some((n.a, None)),
            OpCode::Mul if odd(self.cx, n.a) => Some((n.b, None)),
            OpCode::Mul if odd(self.cx, n.b) => Some((n.a, None)),
            OpCode::Xor | OpCode::Sub => {
                let (x, y) = self.distance(n.a, n.b)?;
                ((x, y) != (n.a, n.b)).then_some((x, Some((BinOp::Xor, y))))
            }
            OpCode::Or => {
                for (a, b) in [(n.a, n.b), (n.b, n.a)] {
                    if let Some(x) = row(self.cx, a, b) {
                        return Some((x, Some((BinOp::Or, b))));
                    }
                }
                None
            }
            _ => None,
        }
    }

    // Products add heights, and left shifts add unsigned amounts.
    // These are mathematical sums clipped at W, with no machine wrap.
    fn height(&mut self, id: u32, out: &mut Sum) -> Option<()> {
        self.visit()?;
        let n = self.cx.node(id);
        match n.op {
            OpCode::Const => {
                let z = crate::facts::known::trailing_zeros(&self.cx.const_val(id)?);
                out.constant = (out.constant + z as u16).min(self.w);
                Some(())
            }
            OpCode::Neg => self.height(n.a, out),
            OpCode::Mul => {
                self.height(n.a, out)?;
                self.height(n.b, out)
            }
            OpCode::Shl => {
                self.height(n.a, out)?;
                self.count(n.b, out)?;
                Some(())
            }
            OpCode::Sub | OpCode::Xor => {
                let (x, y) = self.distance(n.a, n.b)?;
                out.push(Term::Distance(x.min(y), x.max(y)))
            }
            OpCode::Or if odd(self.cx, id) => Some(()),
            _ => out.push(Term::Height(id)),
        }
    }

    // Recognize min(k, W-a), including the bit-sized spelling
    // k & x when a = ctz(x) = 1-x. The caller must establish a <= W.
    fn headroom(&self, a: u32, b: u32) -> Option<u32> {
        let (p, q) = minimum(self.cx, b)?;
        for (k, t) in [(p, q), (q, p)] {
            let d = self.cx.node(t);
            if d.op == OpCode::Sub && d.b == a && literal(self.cx, d.a) == Some(u64::from(self.w)) {
                return Some(k);
            }
            if self.w == 1 && self.cx.node(a).op == OpCode::Ctz && self.cx.node(a).a == t {
                return Some(k);
            }
        }
        None
    }

    // Collect min(W, value) but return an upper bound on the UNCLIPPED
    // word. u64::MAX denotes unknown, also for wider words. Ordinary
    // addition must fit even when both inputs are zero and h(0) = W.
    fn count(&mut self, id: u32, out: &mut Sum) -> Option<u64> {
        self.visit()?;
        let cx = self.cx;
        let n = cx.node(id);
        let w = u64::from(self.w);
        let mut hi = u64::MAX;
        match n.op {
            OpCode::Ctz => {
                self.height(n.a, out)?;
                return Some(w);
            }
            OpCode::Const => {
                let k = literal(cx, id).unwrap_or(u64::MAX);
                out.constant = (out.constant + k.min(w) as u16).min(self.w);
                return Some(k);
            }
            OpCode::Select => {
                if let Some((x, y)) = minimum(cx, id) {
                    for (a, b) in [(x, y), (y, x)] {
                        if literal(cx, b) == Some(w) {
                            self.count(a, out)?;
                            return Some(w);
                        }
                    }
                }
            }
            OpCode::Add | OpCode::Shl => {
                // Constructors store a + a as a << 1.
                let (x, y) = if n.op == OpCode::Add {
                    (n.a, n.b)
                } else if literal(cx, n.b) == Some(1) {
                    (n.a, n.a)
                } else {
                    return None;
                };
                // a + min(k, W-a) cannot wrap for a <= W, even when
                // the unclipped shift k is an arbitrary unsigned word.
                for (a, b) in [(x, y), (y, x)] {
                    if let Some(k) = self.headroom(a, b) {
                        if self.count(a, out)? > w {
                            return None;
                        }
                        self.count(k, out)?;
                        return Some(w);
                    }
                }
                let bound = self.count(x, out)?.checked_add(self.count(y, out)?)?;
                return (self.w >= 64 || bound < (1u64 << self.w)).then_some(bound);
            }
            OpCode::And => hi = literal(cx, n.b).unwrap_or(hi),
            OpCode::URem if literal(cx, n.b) == Some(w) => hi = w - 1,
            _ => {}
        }
        out.push(Term::Unsigned(id))?;
        Some(hi)
    }

    fn normalized(&mut self, x: u32) -> Option<Sum> {
        let mut out = Sum::default();
        if self.count(x, &mut out)? > u64::from(self.w) {
            return None;
        }
        out.terms.sort_unstable();
        Some(out)
    }
}

pub(super) fn reduce(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    id: u32,
) -> Result<Option<Step>, Stop> {
    let n = cx.node(id);
    let cap = super::super::region_cap(r).min(32);
    let mut scan = Scan {
        cx,
        w: cx.wid(n.a),
        left: cap,
    };
    let before = cx.len() as u32;
    if n.op == OpCode::Ctz {
        let cut = scan.shorten(n.a);
        r.meter
            .charge(Counter::PassWork, u64::from(cap - scan.left))?;
        let Some((x, pair)) = cut else {
            return Ok(None);
        };
        let e = r.build(cx, |cx| {
            let arg = if let Some((op, y)) = pair {
                cx.c_bin(op, x, y)?
            } else {
                x
            };
            cx.c_un(UnOp::Ctz, arg)
        })?;
        if cx.is_const(e) && r.hooks.is_some_and(|h| !h.fold_known(cx, cx.handle(id))) {
            super::super::discard(r, cx, before);
            return Ok(None);
        }
        let atoms = [x, pair.map_or(x, |(_, y)| y)];
        let used = 1 + usize::from(pair.is_some());
        return finish_word(r, cx, id, e, before, &atoms[..used], Fin::FINAL, false).map(Some);
    }
    let (a, b) = (cx.node(n.a).op, cx.node(n.b).op);
    if !matches!(
        (a, b),
        (OpCode::Ctz, OpCode::Ctz | OpCode::Select | OpCode::Add)
            | (OpCode::Select | OpCode::Add, OpCode::Ctz)
    ) {
        return Ok(None);
    }
    let same = scan
        .normalized(n.a)
        .is_some_and(|x| scan.normalized(n.b) == Some(x));
    r.meter
        .charge(Counter::PassWork, u64::from(cap - scan.left))?;
    if !same || r.hooks.is_some_and(|h| !h.fold_known(cx, cx.handle(id))) {
        return Ok(None);
    }
    let e = super::bool_const(r, cx, n.op == OpCode::Eq)?;
    finish_word(r, cx, id, e, before, &[], Fin::FINAL, false).map(Some)
}
