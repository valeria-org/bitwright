//! BTOR2 word-level & array-level sequential hardware format parser and emitter.

use core::fmt::Write as _;

use crate::error::Error;
use crate::expr::{ArrayExpr, Context, Expr, OpCode};
use crate::hash::IdMap;
use crate::ops::{BinOp, CmpOp, UnOp};
use crate::{BitVec, Width};

use super::{ArrayState, StateVar, TransitionSystem};

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum BtorSort {
    Bv(Width),
    Array(Width, Width),
}

#[derive(Copy, Clone, Debug)]
enum BtorNode {
    Bv(Expr),
    Array(ArrayExpr),
}

fn parse_nid(tok: &str) -> Result<i64, Error> {
    tok.parse::<i64>()
        .map_err(|_| Error::Unsupported(format!("invalid BTOR2 id: `{tok}`")))
}

fn parse_u32(tok: &str) -> Result<u32, Error> {
    tok.parse::<u32>()
        .map_err(|_| Error::Unsupported(format!("invalid BTOR2 numeral: `{tok}`")))
}

/// Parses an arbitrary-width (1..=512 bit) binary, hex, or decimal constant (including signed
/// negative decimal values wrapped mod 2^W).
fn parse_bv_radix(w: Width, s: &str, radix: u32) -> Result<BitVec, Error> {
    let bits = w.bits() as usize;
    let nlimbs = bits.div_ceil(64);
    let mut limbs = [0u64; 8];
    let (neg, digits) = if radix == 10 {
        match s.strip_prefix('-') {
            Some(rest) => (true, rest),
            None => (false, s),
        }
    } else {
        (false, s)
    };
    if digits.is_empty() {
        return Err(Error::Unsupported(format!("empty BTOR2 constant `{s}`")));
    }
    for ch in digits.chars() {
        let Some(d) = ch.to_digit(radix) else {
            return Err(Error::Unsupported(format!(
                "invalid digit `{ch}` in base-{radix} BTOR2 constant `{s}`"
            )));
        };
        let mut carry = u128::from(d);
        for slot in &mut limbs[..nlimbs] {
            let v = u128::from(*slot) * u128::from(radix) + carry;
            *slot = v as u64;
            carry = v >> 64;
        }
    }
    let bv = BitVec::wrapping_from_limbs(w, &limbs[..nlimbs]);
    if neg {
        Ok(BitVec::apply_un(UnOp::Neg, &bv)?)
    } else {
        Ok(bv)
    }
}

/// Parses a BTOR2 model into a [`TransitionSystem`] inside `cx`.
///
/// Supports bit-vectors (`1..=512` bits), arrays (`sort array`, `read`, `write`, `init`, `next`),
/// signed-ID negation, all BTOR2 arithmetic/bitwise/comparison/overflow/shift/rotate/reduction/
/// slice/extension/ite operators, `bad`, `constraint`, and `output`. Fails closed with
/// [`Error::Unsupported`] on liveness properties (`fair`, `justice`).
pub fn parse_btor2(cx: &mut Context, text: &str) -> Result<TransitionSystem, Error> {
    let mut sorts: IdMap<u32, BtorSort> = IdMap::default();
    let mut nodes: IdMap<u32, BtorNode> = IdMap::default();
    let mut state_idx: IdMap<u32, usize> = IdMap::default();
    let mut arr_state_idx: IdMap<u32, usize> = IdMap::default();
    let mut ts = TransitionSystem::new();

    let get_bv =
        |cx: &mut Context, nodes: &IdMap<u32, BtorNode>, raw: i64| -> Result<Expr, Error> {
            let neg = raw < 0;
            let id = raw.unsigned_abs() as u32;
            match nodes.get(&id) {
                Some(&BtorNode::Bv(e)) => {
                    if neg {
                        cx.not(e)
                    } else {
                        Ok(e)
                    }
                }
                Some(BtorNode::Array(_)) => Err(Error::Unsupported(format!(
                    "expected bit-vector node for BTOR2 id {raw}, got array"
                ))),
                None => Err(Error::Unsupported(format!("undefined BTOR2 node id {raw}"))),
            }
        };
    let get_arr = |nodes: &IdMap<u32, BtorNode>, raw: i64| -> Result<ArrayExpr, Error> {
        if raw < 0 {
            return Err(Error::Unsupported(format!(
                "cannot negate array BTOR2 id {raw}"
            )));
        }
        let id = raw as u32;
        match nodes.get(&id) {
            Some(&BtorNode::Array(a)) => Ok(a),
            _ => Err(Error::Unsupported(format!(
                "expected array node for BTOR2 id {raw}"
            ))),
        }
    };

    for (line_no, raw_line) in text.lines().enumerate() {
        let line = match raw_line.split_once(';') {
            Some((before, _)) => before.trim(),
            None => raw_line.trim(),
        };
        if line.is_empty() {
            continue;
        }
        let toks: Vec<&str> = line.split_whitespace().collect();
        if toks.len() < 2 {
            return Err(Error::Unsupported(format!(
                "BTOR2 line {}: malformed `{line}`",
                line_no + 1
            )));
        }
        let nid = parse_u32(toks[0])?;
        let tag = toks[1];

        let need = |min: usize| -> Result<(), Error> {
            if toks.len() < min {
                Err(Error::Unsupported(format!(
                    "BTOR2 line {}: `{tag}` missing operands",
                    line_no + 1
                )))
            } else {
                Ok(())
            }
        };

        match tag {
            "sort" => {
                need(4)?;
                match toks[2] {
                    "bitvec" => {
                        let w = Width::new(parse_u32(toks[3])? as u16)?;
                        sorts.insert(nid, BtorSort::Bv(w));
                    }
                    "array" => {
                        need(5)?;
                        let is = parse_u32(toks[3])?;
                        let es = parse_u32(toks[4])?;
                        let (Some(&BtorSort::Bv(iw)), Some(&BtorSort::Bv(ew))) =
                            (sorts.get(&is), sorts.get(&es))
                        else {
                            return Err(Error::Unsupported(format!(
                                "BTOR2 line {}: array sort requires bitvec index and element sorts",
                                line_no + 1
                            )));
                        };
                        sorts.insert(nid, BtorSort::Array(iw, ew));
                    }
                    other => {
                        return Err(Error::Unsupported(format!(
                            "BTOR2 line {}: unsupported sort `{other}`",
                            line_no + 1
                        )));
                    }
                }
            }
            "input" => {
                need(3)?;
                let sid = parse_u32(toks[2])?;
                let name = toks
                    .get(3)
                    .map(|s| (*s).to_string())
                    .unwrap_or_else(|| format!("in_{nid}"));
                match sorts.get(&sid) {
                    Some(&BtorSort::Bv(w)) => {
                        let sym = cx.symbol(name.as_str(), w)?;
                        nodes.insert(nid, BtorNode::Bv(sym));
                        ts.add_input(name, sym);
                    }
                    Some(&BtorSort::Array(iw, ew)) => {
                        let sym = cx.array_symbol(name.as_str(), iw, ew)?;
                        nodes.insert(nid, BtorNode::Array(sym));
                        ts.add_array_state(ArrayState {
                            name,
                            symbol: sym,
                            init: None,
                            next: None,
                        });
                    }
                    None => {
                        return Err(Error::Unsupported(format!(
                            "BTOR2 line {}: unknown sort {sid}",
                            line_no + 1
                        )));
                    }
                }
            }
            "state" => {
                need(3)?;
                let sid = parse_u32(toks[2])?;
                let name = toks
                    .get(3)
                    .map(|s| (*s).to_string())
                    .unwrap_or_else(|| format!("st_{nid}"));
                match sorts.get(&sid) {
                    Some(&BtorSort::Bv(w)) => {
                        let sym = cx.symbol(name.as_str(), w)?;
                        nodes.insert(nid, BtorNode::Bv(sym));
                        state_idx.insert(nid, ts.states.len());
                        ts.add_state(StateVar {
                            name,
                            symbol: sym,
                            init: None,
                            next: None,
                        });
                    }
                    Some(&BtorSort::Array(iw, ew)) => {
                        let sym = cx.array_symbol(name.as_str(), iw, ew)?;
                        nodes.insert(nid, BtorNode::Array(sym));
                        arr_state_idx.insert(nid, ts.array_states.len());
                        ts.add_array_state(ArrayState {
                            name,
                            symbol: sym,
                            init: None,
                            next: None,
                        });
                    }
                    None => {
                        return Err(Error::Unsupported(format!(
                            "BTOR2 line {}: unknown sort {sid}",
                            line_no + 1
                        )));
                    }
                }
            }
            "zero" | "one" | "ones" => {
                need(3)?;
                let sid = parse_u32(toks[2])?;
                let Some(&BtorSort::Bv(w)) = sorts.get(&sid) else {
                    return Err(Error::Unsupported(format!(
                        "BTOR2 line {}: `{tag}` requires bitvec sort",
                        line_no + 1
                    )));
                };
                let e = match tag {
                    "zero" => cx.zero(w)?,
                    "one" => cx.one(w)?,
                    _ => cx.ones(w)?,
                };
                nodes.insert(nid, BtorNode::Bv(e));
            }
            "const" | "constd" | "consth" => {
                need(4)?;
                let sid = parse_u32(toks[2])?;
                let Some(&BtorSort::Bv(w)) = sorts.get(&sid) else {
                    return Err(Error::Unsupported(format!(
                        "BTOR2 line {}: `{tag}` requires bitvec sort",
                        line_no + 1
                    )));
                };
                let radix = match tag {
                    "const" => 2,
                    "constd" => 10,
                    _ => 16,
                };
                let v = parse_bv_radix(w, toks[3], radix)?;
                let e = cx.constant(&v)?;
                nodes.insert(nid, BtorNode::Bv(e));
            }
            "init" | "next" => {
                need(5)?;
                let sid = parse_u32(toks[2])?;
                let st_id = parse_u32(toks[3])?;
                let val_raw = parse_nid(toks[4])?;
                match sorts.get(&sid) {
                    Some(&BtorSort::Bv(_)) => {
                        let Some(&idx) = state_idx.get(&st_id) else {
                            return Err(Error::Unsupported(format!(
                                "BTOR2 line {}: `{tag}` target {st_id} is not a bitvec state",
                                line_no + 1
                            )));
                        };
                        let val = get_bv(cx, &nodes, val_raw)?;
                        if tag == "init" {
                            ts.states[idx].init = Some(val);
                        } else {
                            ts.states[idx].next = Some(val);
                        }
                    }
                    Some(&BtorSort::Array(iw, _)) => {
                        let Some(&idx) = arr_state_idx.get(&st_id) else {
                            return Err(Error::Unsupported(format!(
                                "BTOR2 line {}: `{tag}` target {st_id} is not an array state",
                                line_no + 1
                            )));
                        };
                        // BTOR2 allows `init` of an array with either an array expression OR a
                        // single element bit-vector (meaning a constant array).
                        let aval = match nodes.get(&(val_raw.unsigned_abs() as u32)) {
                            Some(&BtorNode::Array(a)) if val_raw >= 0 => a,
                            Some(&BtorNode::Bv(_)) => {
                                let v = get_bv(cx, &nodes, val_raw)?;
                                cx.array_const(iw, v)?
                            }
                            _ => {
                                return Err(Error::Unsupported(format!(
                                    "BTOR2 line {}: invalid array `{tag}` value {val_raw}",
                                    line_no + 1
                                )));
                            }
                        };
                        if tag == "init" {
                            ts.array_states[idx].init = Some(aval);
                        } else {
                            ts.array_states[idx].next = Some(aval);
                        }
                    }
                    None => {
                        return Err(Error::Unsupported(format!(
                            "BTOR2 line {}: unknown sort {sid}",
                            line_no + 1
                        )));
                    }
                }
            }
            "bad" => {
                need(3)?;
                let e = get_bv(cx, &nodes, parse_nid(toks[2])?)?;
                let name = toks
                    .get(3)
                    .map(|s| (*s).to_string())
                    .unwrap_or_else(|| format!("bad_{nid}"));
                ts.add_bad(name, e);
            }
            "constraint" => {
                need(3)?;
                let e = get_bv(cx, &nodes, parse_nid(toks[2])?)?;
                ts.add_constraint(e);
            }
            "output" => {
                need(3)?;
                let e = get_bv(cx, &nodes, parse_nid(toks[2])?)?;
                let name = toks
                    .get(3)
                    .map(|s| (*s).to_string())
                    .unwrap_or_else(|| format!("out_{nid}"));
                ts.add_output(name, e);
            }
            "fair" | "justice" => {
                return Err(Error::Unsupported(format!(
                    "BTOR2 liveness property `{tag}` is not supported"
                )));
            }
            // Unary bit-vector ops.
            "not" | "neg" | "inc" | "dec" | "redand" | "redor" | "redxor" => {
                need(4)?;
                let a = get_bv(cx, &nodes, parse_nid(toks[3])?)?;
                let w = cx.width(a)?;
                let res = match tag {
                    "not" => cx.not(a)?,
                    "neg" => cx.neg(a)?,
                    "inc" => {
                        let one = cx.one(w)?;
                        cx.add(a, one)?
                    }
                    "dec" => {
                        let one = cx.one(w)?;
                        cx.sub(a, one)?
                    }
                    "redand" => {
                        let ones = cx.ones(w)?;
                        cx.eq(a, ones)?
                    }
                    "redor" => {
                        let z = cx.zero(w)?;
                        cx.ne(a, z)?
                    }
                    "redxor" => {
                        let pop = cx.popcnt(a)?;
                        cx.extract(pop, 0, Width::W1)?
                    }
                    _ => unreachable!(),
                };
                nodes.insert(nid, BtorNode::Bv(res));
            }
            // Indexed casts and slices.
            "uext" | "sext" => {
                need(5)?;
                let sid = parse_u32(toks[2])?;
                let Some(&BtorSort::Bv(target_w)) = sorts.get(&sid) else {
                    return Err(Error::Unsupported(format!(
                        "BTOR2 line {}: `{tag}` requires bitvec sort",
                        line_no + 1
                    )));
                };
                let a = get_bv(cx, &nodes, parse_nid(toks[3])?)?;
                let delta = parse_u32(toks[4])? as u16;
                let src_w = cx.width(a)?.bits();
                if src_w + delta != target_w.bits() {
                    return Err(crate::WidthError::Mismatch {
                        left: target_w.bits(),
                        right: src_w + delta,
                    }
                    .into());
                }
                let res = if delta == 0 {
                    a
                } else if tag == "uext" {
                    cx.zext(a, target_w)?
                } else {
                    cx.sext(a, target_w)?
                };
                nodes.insert(nid, BtorNode::Bv(res));
            }
            "slice" => {
                need(6)?;
                let a = get_bv(cx, &nodes, parse_nid(toks[3])?)?;
                let hi = parse_u32(toks[4])? as u16;
                let lo = parse_u32(toks[5])? as u16;
                if hi < lo {
                    return Err(Error::Unsupported(format!(
                        "BTOR2 line {}: slice hi < lo ({hi} < {lo})",
                        line_no + 1
                    )));
                }
                let w = Width::new(hi - lo + 1)?;
                let res = cx.extract(a, lo, w)?;
                nodes.insert(nid, BtorNode::Bv(res));
            }
            // Array read / write.
            "read" => {
                need(5)?;
                let arr = get_arr(&nodes, parse_nid(toks[3])?)?;
                let idx = get_bv(cx, &nodes, parse_nid(toks[4])?)?;
                let res = cx.array_select(arr, idx)?;
                nodes.insert(nid, BtorNode::Bv(res));
            }
            "write" => {
                need(6)?;
                let arr = get_arr(&nodes, parse_nid(toks[3])?)?;
                let idx = get_bv(cx, &nodes, parse_nid(toks[4])?)?;
                let val = get_bv(cx, &nodes, parse_nid(toks[5])?)?;
                let res = cx.array_store(arr, idx, val)?;
                nodes.insert(nid, BtorNode::Array(res));
            }
            // Ternary ITE (BV or Array).
            "ite" => {
                need(6)?;
                let sid = parse_u32(toks[2])?;
                let cond = get_bv(cx, &nodes, parse_nid(toks[3])?)?;
                match sorts.get(&sid) {
                    Some(&BtorSort::Bv(_)) => {
                        let t = get_bv(cx, &nodes, parse_nid(toks[4])?)?;
                        let e = get_bv(cx, &nodes, parse_nid(toks[5])?)?;
                        let res = cx.select(cond, t, e)?;
                        nodes.insert(nid, BtorNode::Bv(res));
                    }
                    Some(&BtorSort::Array(..)) => {
                        let t = get_arr(&nodes, parse_nid(toks[4])?)?;
                        let e = get_arr(&nodes, parse_nid(toks[5])?)?;
                        let res = cx.array_ite(cond, t, e)?;
                        nodes.insert(nid, BtorNode::Array(res));
                    }
                    None => {
                        return Err(Error::Unsupported(format!(
                            "BTOR2 line {}: unknown sort {sid}",
                            line_no + 1
                        )));
                    }
                }
            }
            // Equality / disequality (works on both BV and Array).
            "eq" | "neq" => {
                need(5)?;
                let raw_a = parse_nid(toks[3])?;
                let raw_b = parse_nid(toks[4])?;
                let is_arr =
                    raw_a >= 0 && matches!(nodes.get(&(raw_a as u32)), Some(BtorNode::Array(_)));
                let res = if is_arr {
                    let a = get_arr(&nodes, raw_a)?;
                    let b = get_arr(&nodes, raw_b)?;
                    let eq = cx.array_eq(a, b)?;
                    if tag == "neq" { cx.not(eq)? } else { eq }
                } else {
                    let a = get_bv(cx, &nodes, raw_a)?;
                    let b = get_bv(cx, &nodes, raw_b)?;
                    if tag == "eq" {
                        cx.eq(a, b)?
                    } else {
                        cx.ne(a, b)?
                    }
                };
                nodes.insert(nid, BtorNode::Bv(res));
            }
            // Binary bit-vector operators.
            _ => {
                need(5)?;
                let a = get_bv(cx, &nodes, parse_nid(toks[3])?)?;
                let b = get_bv(cx, &nodes, parse_nid(toks[4])?)?;
                let res = match tag {
                    "ult" => cx.ult(a, b)?,
                    "ulte" => cx.ule(a, b)?,
                    "ugt" => cx.ugt(a, b)?,
                    "ugte" => cx.uge(a, b)?,
                    "slt" => cx.slt(a, b)?,
                    "slte" => cx.sle(a, b)?,
                    "sgt" => cx.sgt(a, b)?,
                    "sgte" => cx.sge(a, b)?,
                    "and" => cx.and(a, b)?,
                    "or" => cx.or(a, b)?,
                    "xor" => cx.xor(a, b)?,
                    "nand" => {
                        let t = cx.and(a, b)?;
                        cx.not(t)?
                    }
                    "nor" => {
                        let t = cx.or(a, b)?;
                        cx.not(t)?
                    }
                    "xnor" => {
                        let t = cx.xor(a, b)?;
                        cx.not(t)?
                    }
                    "iff" => cx.eq(a, b)?,
                    "implies" => {
                        let na = cx.not(a)?;
                        cx.or(na, b)?
                    }
                    "add" => cx.add(a, b)?,
                    "sub" => cx.sub(a, b)?,
                    "mul" => cx.mul(a, b)?,
                    "udiv" => cx.udiv(a, b)?,
                    "urem" => cx.urem(a, b)?,
                    "sdiv" => cx.sdiv(a, b)?,
                    "srem" => cx.srem(a, b)?,
                    "smod" => cx.bv_smod(a, b)?,
                    "sll" => cx.shl(a, b)?,
                    "srl" => cx.lshr(a, b)?,
                    "sra" => cx.ashr(a, b)?,
                    "rol" => cx.rotl(a, b)?,
                    "ror" => cx.rotr(a, b)?,
                    "concat" => cx.concat(a, b)?,
                    "uaddo" | "saddo" | "usubo" | "ssubo" | "umulo" | "smulo" | "sdivo" => {
                        cx.bv_overflow(tag, a, b)?
                    }
                    other => {
                        return Err(Error::Unsupported(format!(
                            "BTOR2 line {}: unsupported operator `{other}`",
                            line_no + 1
                        )));
                    }
                };
                nodes.insert(nid, BtorNode::Bv(res));
            }
        }
    }

    ts.validate(cx)?;
    Ok(ts)
}

/// Emits a [`TransitionSystem`] in BTOR2 text format.
pub fn emit_btor2(cx: &mut Context, ts: &TransitionSystem) -> Result<String, Error> {
    ts.validate(cx)?;
    struct Emitter {
        out: String,
        next_id: u32,
        bv_sorts: IdMap<u16, u32>,
        arr_sorts: IdMap<(u16, u16), u32>,
    }
    impl Emitter {
        fn alloc(&mut self) -> u32 {
            let id = self.next_id;
            self.next_id += 1;
            id
        }
        fn bv_sort(&mut self, w: u16) -> u32 {
            if let Some(&sid) = self.bv_sorts.get(&w) {
                return sid;
            }
            let sid = self.alloc();
            let _ = writeln!(self.out, "{sid} sort bitvec {w}");
            self.bv_sorts.insert(w, sid);
            sid
        }
        fn arr_sort(&mut self, iw: u16, ew: u16) -> u32 {
            if let Some(&sid) = self.arr_sorts.get(&(iw, ew)) {
                return sid;
            }
            let is = self.bv_sort(iw);
            let es = self.bv_sort(ew);
            let sid = self.alloc();
            let _ = writeln!(self.out, "{sid} sort array {is} {es}");
            self.arr_sorts.insert((iw, ew), sid);
            sid
        }
    }
    let mut em = Emitter {
        out: String::new(),
        next_id: 1,
        bv_sorts: IdMap::default(),
        arr_sorts: IdMap::default(),
    };
    let mut node_to_btor: IdMap<u32, u32> = IdMap::default();

    // Declare inputs and states first.
    for (name, sym) in &ts.inputs {
        let id = cx.id(*sym)?;
        let sid = em.bv_sort(cx.wid(id));
        let bid = em.alloc();
        let _ = writeln!(em.out, "{bid} input {sid} {name}");
        node_to_btor.insert(id, bid);
    }
    for st in &ts.states {
        let id = cx.id(st.symbol)?;
        let sid = em.bv_sort(cx.wid(id));
        let bid = em.alloc();
        let _ = writeln!(em.out, "{bid} state {sid} {}", st.name);
        node_to_btor.insert(id, bid);
    }
    for ast in &ts.array_states {
        let id = cx.array_id(ast.symbol)?;
        let (iw, ew) = cx.array_sort(ast.symbol)?;
        let sid = em.arr_sort(iw.bits(), ew.bits());
        let bid = em.alloc();
        let _ = writeln!(em.out, "{bid} state {sid} {}", ast.name);
        node_to_btor.insert(id, bid);
    }

    // Gather all roots referenced by init/next/constraints/bad/outputs.
    let mut roots: Vec<u32> = Vec::new();
    for st in &ts.states {
        if let Some(e) = st.init {
            roots.push(cx.id(e)?);
        }
        if let Some(e) = st.next {
            roots.push(cx.id(e)?);
        }
    }
    for ast in &ts.array_states {
        if let Some(a) = ast.init {
            let aid = cx.array_id(a)?;
            if cx.node(aid).op == OpCode::ArrConst {
                roots.push(cx.node(aid).a);
            } else {
                roots.push(aid);
            }
        }
        if let Some(a) = ast.next {
            roots.push(cx.array_id(a)?);
        }
    }
    for &e in &ts.init_constraints {
        roots.push(cx.id(e)?);
    }
    for &e in &ts.constraints {
        roots.push(cx.id(e)?);
    }
    for (_, e) in &ts.bad {
        roots.push(cx.id(*e)?);
    }
    for (_, e) in &ts.outputs {
        roots.push(cx.id(*e)?);
    }

    let order = cx.post_order_ids(&roots);
    for id in order {
        if node_to_btor.contains_key(&id) {
            continue;
        }
        let n = cx.node(id);
        let bid = match n.op {
            OpCode::Const => {
                let v = cx.const_val(id).unwrap();
                let sid = em.bv_sort(n.width);
                let bid = em.alloc();
                if v.is_zero() {
                    let _ = writeln!(em.out, "{bid} zero {sid}");
                } else if v.is_ones() {
                    let _ = writeln!(em.out, "{bid} ones {sid}");
                } else {
                    let mut bits = String::with_capacity(n.width as usize);
                    for k in (0..n.width).rev() {
                        bits.push(if v.bit(k) == Some(true) { '1' } else { '0' });
                    }
                    let _ = writeln!(em.out, "{bid} const {sid} {bits}");
                }
                bid
            }
            OpCode::Sym => {
                let sid = em.bv_sort(n.width);
                let bid = em.alloc();
                let _ = writeln!(em.out, "{bid} input {sid} sym_{id}");
                bid
            }
            OpCode::ArrSym => {
                let (iw, ew) = cx.array_sort_of(id).unwrap();
                let sid = em.arr_sort(iw.bits(), ew.bits());
                let bid = em.alloc();
                let _ = writeln!(em.out, "{bid} state {sid} arr_{id}");
                bid
            }
            OpCode::ArrConst => {
                return Err(Error::Unsupported(
                    "BTOR2 only supports constant arrays as direct `init` values".into(),
                ));
            }
            OpCode::ArrStore => {
                let (iw, ew) = cx.array_sort_of(id).unwrap();
                let sid = em.arr_sort(iw.bits(), ew.bits());
                let bid = em.alloc();
                let _ = writeln!(
                    em.out,
                    "{bid} write {sid} {} {} {}",
                    node_to_btor[&n.a], node_to_btor[&n.b], node_to_btor[&n.c]
                );
                bid
            }
            OpCode::ArrIte => {
                let (iw, ew) = cx.array_sort_of(id).unwrap();
                let sid = em.arr_sort(iw.bits(), ew.bits());
                let bid = em.alloc();
                let _ = writeln!(
                    em.out,
                    "{bid} ite {sid} {} {} {}",
                    node_to_btor[&n.a], node_to_btor[&n.b], node_to_btor[&n.c]
                );
                bid
            }
            OpCode::ArrSelect => {
                let sid = em.bv_sort(n.width);
                let bid = em.alloc();
                let _ = writeln!(
                    em.out,
                    "{bid} read {sid} {} {}",
                    node_to_btor[&n.a], node_to_btor[&n.b]
                );
                bid
            }
            OpCode::ArrEq => {
                let sid = em.bv_sort(1);
                let bid = em.alloc();
                let _ = writeln!(
                    em.out,
                    "{bid} eq {sid} {} {}",
                    node_to_btor[&n.a], node_to_btor[&n.b]
                );
                bid
            }
            OpCode::Not | OpCode::Neg => {
                let sid = em.bv_sort(n.width);
                let bid = em.alloc();
                let op = if n.op == OpCode::Not { "not" } else { "neg" };
                let _ = writeln!(em.out, "{bid} {op} {sid} {}", node_to_btor[&n.a]);
                bid
            }
            OpCode::Zext | OpCode::Sext => {
                let sid = em.bv_sort(n.width);
                let delta = n.width - cx.wid(n.a);
                let bid = em.alloc();
                let op = if n.op == OpCode::Zext { "uext" } else { "sext" };
                let _ = writeln!(em.out, "{bid} {op} {sid} {} {delta}", node_to_btor[&n.a]);
                bid
            }
            OpCode::Extract => {
                let sid = em.bv_sort(n.width);
                let lo = n.b as u16;
                let hi = lo + n.width - 1;
                let bid = em.alloc();
                let _ = writeln!(em.out, "{bid} slice {sid} {} {hi} {lo}", node_to_btor[&n.a]);
                bid
            }
            OpCode::Concat => {
                let sid = em.bv_sort(n.width);
                let bid = em.alloc();
                let _ = writeln!(
                    em.out,
                    "{bid} concat {sid} {} {}",
                    node_to_btor[&n.a], node_to_btor[&n.b]
                );
                bid
            }
            OpCode::Select => {
                let sid = em.bv_sort(n.width);
                let bid = em.alloc();
                let _ = writeln!(
                    em.out,
                    "{bid} ite {sid} {} {} {}",
                    node_to_btor[&n.a], node_to_btor[&n.b], node_to_btor[&n.c]
                );
                bid
            }
            op => {
                let sid = em.bv_sort(n.width);
                let name = if let Some(b) = op.as_bin() {
                    match b {
                        BinOp::Add => "add",
                        BinOp::Sub => "sub",
                        BinOp::Mul => "mul",
                        BinOp::UDiv => "udiv",
                        BinOp::URem => "urem",
                        BinOp::SDiv => "sdiv",
                        BinOp::SRem => "srem",
                        BinOp::And => "and",
                        BinOp::Or => "or",
                        BinOp::Xor => "xor",
                        BinOp::Shl => "sll",
                        BinOp::LShr => "srl",
                        BinOp::AShr => "sra",
                        BinOp::RotL => "rol",
                        BinOp::RotR => "ror",
                        _ => {
                            return Err(Error::Unsupported(format!(
                                "BTOR2 export does not support `{b:?}`"
                            )));
                        }
                    }
                } else if let Some(c) = op.as_cmp() {
                    match c {
                        CmpOp::Eq => "eq",
                        CmpOp::Ne => "neq",
                        CmpOp::Ult => "ult",
                        CmpOp::Ule => "ulte",
                        CmpOp::Slt => "slt",
                        CmpOp::Sle => "slte",
                    }
                } else {
                    return Err(Error::Unsupported(format!(
                        "BTOR2 export does not support `{op:?}`"
                    )));
                };
                let bid = em.alloc();
                let _ = writeln!(
                    em.out,
                    "{bid} {name} {sid} {} {}",
                    node_to_btor[&n.a], node_to_btor[&n.b]
                );
                bid
            }
        };
        node_to_btor.insert(id, bid);
    }

    // Emit init and next clauses.
    for st in &ts.states {
        let st_id = cx.id(st.symbol)?;
        let sid = em.bv_sort(cx.wid(st_id));
        let st_bid = node_to_btor[&st_id];
        if let Some(init_e) = st.init {
            let iid = node_to_btor[&cx.id(init_e)?];
            let bid = em.alloc();
            let _ = writeln!(em.out, "{bid} init {sid} {st_bid} {iid}");
        }
        if let Some(next_e) = st.next {
            let nid = node_to_btor[&cx.id(next_e)?];
            let bid = em.alloc();
            let _ = writeln!(em.out, "{bid} next {sid} {st_bid} {nid}");
        }
    }
    for ast in &ts.array_states {
        let st_id = cx.array_id(ast.symbol)?;
        let (iw, ew) = cx.array_sort(ast.symbol)?;
        let sid = em.arr_sort(iw.bits(), ew.bits());
        let st_bid = node_to_btor[&st_id];
        if let Some(init_a) = ast.init {
            let init_id = cx.array_id(init_a)?;
            let iid = if cx.node(init_id).op == OpCode::ArrConst {
                node_to_btor[&cx.node(init_id).a]
            } else {
                node_to_btor[&init_id]
            };
            let bid = em.alloc();
            let _ = writeln!(em.out, "{bid} init {sid} {st_bid} {iid}");
        }
        if let Some(next_a) = ast.next {
            let nid = node_to_btor[&cx.array_id(next_a)?];
            let bid = em.alloc();
            let _ = writeln!(em.out, "{bid} next {sid} {st_bid} {nid}");
        }
    }
    // BTOR2 constraints hold in every frame. Guard initial predicates with a
    // latch that starts at one and becomes zero after the first transition.
    if !ts.init_constraints.is_empty() {
        let sid = em.bv_sort(1);
        let mut name = String::from("__bitwright_initial");
        while ts.inputs.iter().any(|(n, _)| n == &name)
            || ts.states.iter().any(|s| s.name == name)
            || ts.array_states.iter().any(|s| s.name == name)
        {
            name.push('_');
        }
        let one = em.alloc();
        let zero = em.alloc();
        let first = em.alloc();
        let init = em.alloc();
        let next = em.alloc();
        let _ = writeln!(em.out, "{one} one {sid}");
        let _ = writeln!(em.out, "{zero} zero {sid}");
        let _ = writeln!(em.out, "{first} state {sid} {name}");
        let _ = writeln!(em.out, "{init} init {sid} {first} {one}");
        let _ = writeln!(em.out, "{next} next {sid} {first} {zero}");
        for &c in &ts.init_constraints {
            let predicate = node_to_btor[&cx.id(c)?];
            let guard = em.alloc();
            let constraint = em.alloc();
            let _ = writeln!(em.out, "{guard} implies {sid} {first} {predicate}");
            let _ = writeln!(em.out, "{constraint} constraint {guard}");
        }
    }
    for &c in &ts.constraints {
        let cid = node_to_btor[&cx.id(c)?];
        let bid = em.alloc();
        let _ = writeln!(em.out, "{bid} constraint {cid}");
    }
    for (name, b) in &ts.bad {
        let b_id = node_to_btor[&cx.id(*b)?];
        let bid = em.alloc();
        let _ = writeln!(em.out, "{bid} bad {b_id} {name}");
    }
    for (name, o) in &ts.outputs {
        let o_id = node_to_btor[&cx.id(*o)?];
        let bid = em.alloc();
        let _ = writeln!(em.out, "{bid} output {o_id} {name}");
    }

    Ok(em.out)
}
