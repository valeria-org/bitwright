//! Recognize equations in the propositional encoding of numeric bounds.
use super::{Atom, Context, Theory};
use crate::expr::OpCode;

pub(super) struct Problem<'a> {
    pub(super) cx: &'a Context,
    pub(super) t: &'a Theory,
}

#[derive(Clone, Copy)]
pub(super) struct Literal(pub(super) u32, pub(super) bool);

impl Problem<'_> {
    pub(super) fn signed(&self, l: Literal) -> Literal {
        let n = self.cx.node(l.0);
        if n.op == OpCode::Not {
            Literal(n.a, !l.1)
        } else {
            l
        }
    }

    pub(super) fn split(&self, l: Literal, and: bool) -> Option<[Literal; 2]> {
        let Literal(id, s) = self.signed(l);
        let n = self.cx.node(id);
        (n.op == if s == and { OpCode::And } else { OpCode::Or })
            .then_some([Literal(n.a, s), Literal(n.b, s)])
    }

    // If l holds, the returned literals have equal truth values.
    // A wide comparison also has a one-bit result, so check both inputs.
    pub(super) fn equivalence(&self, l: Literal) -> Option<[Literal; 2]> {
        let Literal(id, positive) = self.signed(l);
        let n = self.cx.node(id);
        let same = match n.op {
            OpCode::Eq => positive,
            OpCode::Ne | OpCode::Xor => !positive,
            _ => return None,
        };
        (self.cx.node(n.a).width == 1 && self.cx.node(n.b).width == 1)
            .then_some([Literal(n.a, true), Literal(n.b, same)])
    }

    pub(super) fn conditional(&self, l: Literal) -> Option<[Literal; 3]> {
        let Literal(id, positive) = self.signed(l);
        let n = self.cx.node(id);
        (n.op == OpCode::Select && n.width == 1 && self.cx.node(n.a).width == 1).then_some([
            Literal(n.a, true),
            Literal(n.b, positive),
            Literal(n.c, positive),
        ])
    }

    pub(super) fn bound(&self, l: Literal) -> Option<Atom> {
        let Literal(id, s) = self.signed(l);
        let n = self.cx.node(id);
        if n.op != OpCode::Sym {
            return None;
        }
        let (a, _, _) = &self.t.atoms[*self.t.by_symbol.get(&crate::SymbolId(n.a))?];
        if s {
            Some(a.clone())
        } else {
            a.opposite(self.t.real).ok()
        }
    }

    pub(super) fn equation(&self, l: Literal) -> Option<Atom> {
        let [a, b] = self.split(l, true)?;
        let (a, b) = (self.bound(a)?, self.bound(b)?);
        (!a.strict && !b.strict && a.lower != b.lower && a.bound == b.bound && a.row == b.row)
            .then_some(a)
    }
}
