//! AIGER 1.0 and 1.9 ASCII (`aag`) and binary (`aig`) parser, emitter, and bridge to
//! [`TransitionSystem`] and [`prove::aig::Aig`](crate::prove::aig::Aig).

use core::fmt::Write as _;
use std::collections::HashSet;

use crate::Width;
use crate::error::Error;
use crate::expr::{Context, Expr};
use crate::hash::IdMap;

use super::{StateVar, TransitionSystem};

/// Initial reset value of an AIGER latch.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash)]
pub enum Reset {
    /// Reset to 0 (the AIGER 1.0 default).
    #[default]
    Zero,
    /// Reset to 1 (AIGER 1.9).
    One,
    /// Uninitialized / non-deterministic initial value (`reset == lit` in AIGER 1.9).
    Undef,
}

/// One latch in an AIGER circuit.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct Latch {
    /// Even positive variable literal (`2 * var`).
    pub lit: u32,
    /// Next-state literal.
    pub next: u32,
    /// Initial reset value at cycle 0.
    pub reset: Reset,
}

/// One AND gate `lhs = rhs0 ∧ rhs1`.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct AndGate {
    /// Even output literal (`2 * var`).
    pub lhs: u32,
    /// First operand literal (`rhs0 >= rhs1` in binary AIGER).
    pub rhs0: u32,
    /// Second operand literal.
    pub rhs1: u32,
}

/// An AIGER 1.0 / 1.9 circuit.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Aiger {
    /// Maximum variable index `M`.
    pub max_var: u32,
    /// Input variable literals (even).
    pub inputs: Vec<u32>,
    /// Latch definitions.
    pub latches: Vec<Latch>,
    /// Output literals.
    pub outputs: Vec<u32>,
    /// Bad-state literals (AIGER 1.9 `B`).
    pub bad: Vec<u32>,
    /// Invariant constraint literals (AIGER 1.9 `C`).
    pub constraints: Vec<u32>,
    /// AND gate definitions.
    pub ands: Vec<AndGate>,
    /// Symbol table entries `(tag, name)`, e.g. `("i0", "clk_en")`, `("l0", "cnt0")`.
    pub symbols: Vec<(String, String)>,
    /// Optional trailing comment section (after `c\n`).
    pub comments: String,
}

fn parse_u32(tok: &str, what: &str) -> Result<u32, Error> {
    tok.parse::<u32>()
        .map_err(|_| Error::Unsupported(format!("invalid AIGER {what}: `{tok}`")))
}

type HeaderCounts = (u32, usize, usize, usize, usize, usize, usize);

fn parse_header(line: &str, want_magic: &str) -> Result<HeaderCounts, Error> {
    let parts: Vec<&str> = line.split_whitespace().collect();
    if parts.len() < 6 || parts.len() > 10 || parts[0] != want_magic {
        return Err(Error::Unsupported(format!(
            "invalid AIGER header: `{line}`"
        )));
    }
    let m = parse_u32(parts[1], "M")?;
    let i = parse_u32(parts[2], "I")? as usize;
    let l = parse_u32(parts[3], "L")? as usize;
    let o = parse_u32(parts[4], "O")? as usize;
    let a = parse_u32(parts[5], "A")? as usize;
    let b = parts.get(6).map_or(Ok(0), |s| parse_u32(s, "B"))? as usize;
    let c = parts.get(7).map_or(Ok(0), |s| parse_u32(s, "C"))? as usize;
    let j = parts.get(8).map_or(Ok(0), |s| parse_u32(s, "J"))? as usize;
    let f = parts.get(9).map_or(Ok(0), |s| parse_u32(s, "F"))? as usize;
    if j != 0 || f != 0 {
        return Err(Error::Unsupported(
            "AIGER justice/fairness liveness properties are not supported".into(),
        ));
    }
    if (i + l + a) as u64 > u64::from(m) {
        return Err(Error::Unsupported(
            "AIGER header I + L + A exceeds M".into(),
        ));
    }
    Ok((m, i, l, o, a, b, c))
}

fn parse_reset(lit: u32, tok: Option<&str>) -> Result<Reset, Error> {
    match tok {
        None | Some("0") => Ok(Reset::Zero),
        Some("1") => Ok(Reset::One),
        Some(s) => {
            let v = parse_u32(s, "latch reset")?;
            if v == lit {
                Ok(Reset::Undef)
            } else {
                Err(Error::Unsupported(format!(
                    "invalid latch reset `{s}` for latch literal {lit}"
                )))
            }
        }
    }
}

fn decode_leb128(bytes: &[u8], pos: &mut usize) -> Result<u32, Error> {
    let mut result: u32 = 0;
    let mut shift: u32 = 0;
    loop {
        let Some(&byte) = bytes.get(*pos) else {
            return Err(Error::Unsupported(
                "unexpected EOF in binary AIGER delta".into(),
            ));
        };
        *pos += 1;
        if shift >= 32 {
            return Err(Error::Unsupported(
                "overflow in binary AIGER LEB128 delta".into(),
            ));
        }
        result |= u32::from(byte & 0x7f) << shift;
        if byte & 0x80 == 0 {
            return Ok(result);
        }
        shift += 7;
    }
}

fn encode_leb128(mut x: u32, out: &mut Vec<u8>) {
    while x >= 0x80 {
        out.push(((x & 0x7f) as u8) | 0x80);
        x >>= 7;
    }
    out.push(x as u8);
}

impl Aiger {
    /// Parses an ASCII AIGER (`aag`) circuit (1.0 or 1.9).
    pub fn parse_ascii(text: &str) -> Result<Aiger, Error> {
        let mut lines = text.lines();
        let header = lines
            .next()
            .ok_or_else(|| Error::Unsupported("empty AIGER input".into()))?;
        let (max_var, ni, nl, no, na, nb, nc) = parse_header(header, "aag")?;
        let max_lit = max_var.saturating_mul(2).saturating_add(1);
        let check_lit = |lit: u32| -> Result<u32, Error> {
            if lit > max_lit {
                Err(Error::Unsupported(format!(
                    "AIGER literal {lit} exceeds 2*M+1"
                )))
            } else {
                Ok(lit)
            }
        };
        let check_var_lit = |lit: u32| -> Result<u32, Error> {
            if lit < 2 || lit & 1 != 0 || lit > max_lit {
                Err(Error::Unsupported(format!(
                    "AIGER variable literal must be even and in 2..=2*M, got {lit}"
                )))
            } else {
                Ok(lit)
            }
        };

        let mut inputs = Vec::with_capacity(ni);
        for _ in 0..ni {
            let line = lines
                .next()
                .ok_or_else(|| Error::Unsupported("truncated AIGER inputs".into()))?;
            inputs.push(check_var_lit(parse_u32(line.trim(), "input")?)?);
        }
        let mut latches = Vec::with_capacity(nl);
        for _ in 0..nl {
            let line = lines
                .next()
                .ok_or_else(|| Error::Unsupported("truncated AIGER latches".into()))?;
            let parts: Vec<&str> = line.split_whitespace().collect();
            if parts.len() < 2 || parts.len() > 3 {
                return Err(Error::Unsupported(format!(
                    "invalid AIGER latch line: `{line}`"
                )));
            }
            let lit = check_var_lit(parse_u32(parts[0], "latch")?)?;
            let next = check_lit(parse_u32(parts[1], "latch next")?)?;
            let reset = parse_reset(lit, parts.get(2).copied())?;
            latches.push(Latch { lit, next, reset });
        }
        let mut outputs = Vec::with_capacity(no);
        for _ in 0..no {
            let line = lines
                .next()
                .ok_or_else(|| Error::Unsupported("truncated AIGER outputs".into()))?;
            outputs.push(check_lit(parse_u32(line.trim(), "output")?)?);
        }
        let mut bad = Vec::with_capacity(nb);
        for _ in 0..nb {
            let line = lines
                .next()
                .ok_or_else(|| Error::Unsupported("truncated AIGER bad states".into()))?;
            bad.push(check_lit(parse_u32(line.trim(), "bad")?)?);
        }
        let mut constraints = Vec::with_capacity(nc);
        for _ in 0..nc {
            let line = lines
                .next()
                .ok_or_else(|| Error::Unsupported("truncated AIGER constraints".into()))?;
            constraints.push(check_lit(parse_u32(line.trim(), "constraint")?)?);
        }
        let mut ands = Vec::with_capacity(na);
        for _ in 0..na {
            let line = lines
                .next()
                .ok_or_else(|| Error::Unsupported("truncated AIGER AND gates".into()))?;
            let parts: Vec<&str> = line.split_whitespace().collect();
            if parts.len() != 3 {
                return Err(Error::Unsupported(format!(
                    "invalid AIGER AND line: `{line}`"
                )));
            }
            let lhs = check_var_lit(parse_u32(parts[0], "AND lhs")?)?;
            let rhs0 = check_lit(parse_u32(parts[1], "AND rhs0")?)?;
            let rhs1 = check_lit(parse_u32(parts[2], "AND rhs1")?)?;
            ands.push(AndGate { lhs, rhs0, rhs1 });
        }

        let mut symbols = Vec::new();
        let mut comments = String::new();
        let mut in_comments = false;
        for line in lines {
            if in_comments {
                if !comments.is_empty() {
                    comments.push('\n');
                }
                comments.push_str(line);
                continue;
            }
            if line == "c" {
                in_comments = true;
                continue;
            }
            if line.is_empty() {
                continue;
            }
            if let Some((tag, name)) = line.split_once(' ') {
                symbols.push((tag.to_string(), name.to_string()));
            }
        }

        Ok(Aiger {
            max_var,
            inputs,
            latches,
            outputs,
            bad,
            constraints,
            ands,
            symbols,
            comments,
        })
    }

    /// Parses a binary AIGER (`aig`) circuit (1.0 or 1.9).
    pub fn parse_binary(bytes: &[u8]) -> Result<Aiger, Error> {
        let mut pos = 0usize;
        let read_line = |pos: &mut usize| -> Result<String, Error> {
            let start = *pos;
            while *pos < bytes.len() && bytes[*pos] != b'\n' {
                *pos += 1;
            }
            if *pos >= bytes.len() {
                return Err(Error::Unsupported(
                    "truncated binary AIGER header/line".into(),
                ));
            }
            let end = if *pos > start && bytes[*pos - 1] == b'\r' {
                *pos - 1
            } else {
                *pos
            };
            *pos += 1;
            std::str::from_utf8(&bytes[start..end])
                .map(str::to_string)
                .map_err(|_| Error::Unsupported("non-UTF-8 line in binary AIGER".into()))
        };

        let header = read_line(&mut pos)?;
        let (max_var, ni, nl, no, na, nb, nc) = parse_header(&header, "aig")?;
        if (ni + nl + na) as u32 != max_var {
            return Err(Error::Unsupported(
                "binary AIGER requires M == I + L + A".into(),
            ));
        }
        let max_lit = max_var.saturating_mul(2).saturating_add(1);
        let check_lit = |lit: u32| -> Result<u32, Error> {
            if lit > max_lit {
                Err(Error::Unsupported(format!(
                    "AIGER literal {lit} exceeds 2*M+1"
                )))
            } else {
                Ok(lit)
            }
        };

        let inputs: Vec<u32> = (0..ni).map(|k| ((k + 1) as u32) * 2).collect();
        let mut latches = Vec::with_capacity(nl);
        for k in 0..nl {
            let lit = ((ni + k + 1) as u32) * 2;
            let line = read_line(&mut pos)?;
            let parts: Vec<&str> = line.split_whitespace().collect();
            if parts.is_empty() || parts.len() > 2 {
                return Err(Error::Unsupported(format!(
                    "invalid binary AIGER latch line: `{line}`"
                )));
            }
            let next = check_lit(parse_u32(parts[0], "latch next")?)?;
            let reset = parse_reset(lit, parts.get(1).copied())?;
            latches.push(Latch { lit, next, reset });
        }
        let mut outputs = Vec::with_capacity(no);
        for _ in 0..no {
            let line = read_line(&mut pos)?;
            outputs.push(check_lit(parse_u32(line.trim(), "output")?)?);
        }
        let mut bad = Vec::with_capacity(nb);
        for _ in 0..nb {
            let line = read_line(&mut pos)?;
            bad.push(check_lit(parse_u32(line.trim(), "bad")?)?);
        }
        let mut constraints = Vec::with_capacity(nc);
        for _ in 0..nc {
            let line = read_line(&mut pos)?;
            constraints.push(check_lit(parse_u32(line.trim(), "constraint")?)?);
        }

        let mut ands = Vec::with_capacity(na);
        for k in 0..na {
            let lhs = ((ni + nl + k + 1) as u32) * 2;
            let delta0 = decode_leb128(bytes, &mut pos)?;
            let delta1 = decode_leb128(bytes, &mut pos)?;
            let rhs0 = lhs
                .checked_sub(delta0)
                .ok_or_else(|| Error::Unsupported("invalid binary AIGER delta0".into()))?;
            let rhs1 = rhs0
                .checked_sub(delta1)
                .ok_or_else(|| Error::Unsupported("invalid binary AIGER delta1".into()))?;
            ands.push(AndGate { lhs, rhs0, rhs1 });
        }

        let mut symbols = Vec::new();
        let mut comments = String::new();
        if pos < bytes.len() {
            let tail = String::from_utf8_lossy(&bytes[pos..]);
            let mut in_comments = false;
            for line in tail.lines() {
                if in_comments {
                    if !comments.is_empty() {
                        comments.push('\n');
                    }
                    comments.push_str(line);
                    continue;
                }
                if line == "c" {
                    in_comments = true;
                    continue;
                }
                if let Some((tag, name)) = line.split_once(' ') {
                    symbols.push((tag.to_string(), name.to_string()));
                }
            }
        }

        Ok(Aiger {
            max_var,
            inputs,
            latches,
            outputs,
            bad,
            constraints,
            ands,
            symbols,
            comments,
        })
    }

    /// Emits this circuit in ASCII AIGER (`aag`) format.
    pub fn to_ascii(&self) -> String {
        let mut s = String::new();
        if self.bad.is_empty() && self.constraints.is_empty() {
            let _ = writeln!(
                s,
                "aag {} {} {} {} {}",
                self.max_var,
                self.inputs.len(),
                self.latches.len(),
                self.outputs.len(),
                self.ands.len()
            );
        } else {
            let _ = writeln!(
                s,
                "aag {} {} {} {} {} {} {}",
                self.max_var,
                self.inputs.len(),
                self.latches.len(),
                self.outputs.len(),
                self.ands.len(),
                self.bad.len(),
                self.constraints.len()
            );
        }
        for &inp in &self.inputs {
            let _ = writeln!(s, "{inp}");
        }
        for l in &self.latches {
            match l.reset {
                Reset::Zero => {
                    let _ = writeln!(s, "{} {}", l.lit, l.next);
                }
                Reset::One => {
                    let _ = writeln!(s, "{} {} 1", l.lit, l.next);
                }
                Reset::Undef => {
                    let _ = writeln!(s, "{} {} {}", l.lit, l.next, l.lit);
                }
            }
        }
        for &o in &self.outputs {
            let _ = writeln!(s, "{o}");
        }
        for &b in &self.bad {
            let _ = writeln!(s, "{b}");
        }
        for &c in &self.constraints {
            let _ = writeln!(s, "{c}");
        }
        for g in &self.ands {
            let _ = writeln!(s, "{} {} {}", g.lhs, g.rhs0, g.rhs1);
        }
        for (tag, name) in &self.symbols {
            let _ = writeln!(s, "{tag} {name}");
        }
        if !self.comments.is_empty() {
            s.push_str("c\n");
            s.push_str(&self.comments);
            if !self.comments.ends_with('\n') {
                s.push('\n');
            }
        }
        s
    }

    /// Emits this circuit in canonical binary AIGER (`aig`) format, normalizing variable indices
    /// into strict binary AIGER order (`inputs`, `latches`, topologically ordered `ands` with
    /// `rhs0 >= rhs1`).
    pub fn to_binary(&self) -> Result<Vec<u8>, Error> {
        let norm = self.canonicalize_for_binary()?;
        let mut out = Vec::new();
        let header = if norm.bad.is_empty() && norm.constraints.is_empty() {
            format!(
                "aig {} {} {} {} {}\n",
                norm.max_var,
                norm.inputs.len(),
                norm.latches.len(),
                norm.outputs.len(),
                norm.ands.len()
            )
        } else {
            format!(
                "aig {} {} {} {} {} {} {}\n",
                norm.max_var,
                norm.inputs.len(),
                norm.latches.len(),
                norm.outputs.len(),
                norm.ands.len(),
                norm.bad.len(),
                norm.constraints.len()
            )
        };
        out.extend_from_slice(header.as_bytes());
        for l in &norm.latches {
            let line = match l.reset {
                Reset::Zero => format!("{}\n", l.next),
                Reset::One => format!("{} 1\n", l.next),
                Reset::Undef => format!("{} {}\n", l.next, l.lit),
            };
            out.extend_from_slice(line.as_bytes());
        }
        for &o in &norm.outputs {
            out.extend_from_slice(format!("{o}\n").as_bytes());
        }
        for &b in &norm.bad {
            out.extend_from_slice(format!("{b}\n").as_bytes());
        }
        for &c in &norm.constraints {
            out.extend_from_slice(format!("{c}\n").as_bytes());
        }
        for g in &norm.ands {
            let (hi, lo) = if g.rhs0 >= g.rhs1 {
                (g.rhs0, g.rhs1)
            } else {
                (g.rhs1, g.rhs0)
            };
            if g.lhs <= hi {
                return Err(Error::Unsupported(
                    "cyclic or non-topological AND gate in binary AIGER export".into(),
                ));
            }
            encode_leb128(g.lhs - hi, &mut out);
            encode_leb128(hi - lo, &mut out);
        }
        for (tag, name) in &norm.symbols {
            out.extend_from_slice(format!("{tag} {name}\n").as_bytes());
        }
        if !norm.comments.is_empty() {
            out.extend_from_slice(b"c\n");
            out.extend_from_slice(norm.comments.as_bytes());
            if !norm.comments.ends_with('\n') {
                out.push(b'\n');
            }
        }
        Ok(out)
    }

    /// Renumbers variables so inputs are `1..=I`, latches are `I+1..=I+L`, and AND gates are
    /// topologically ordered `I+L+1..=I+L+A` with `lhs > rhs0 >= rhs1`.
    fn canonicalize_for_binary(&self) -> Result<Aiger, Error> {
        let mut map: IdMap<u32, u32> = IdMap::default();
        map.insert(0, 0);
        let mut next_var = 1u32;

        let mut inputs = Vec::with_capacity(self.inputs.len());
        for &lit in &self.inputs {
            let new_lit = next_var * 2;
            next_var += 1;
            map.insert(lit >> 1, new_lit);
            inputs.push(new_lit);
        }

        let mut latch_new_lits = Vec::with_capacity(self.latches.len());
        for l in &self.latches {
            let new_lit = next_var * 2;
            next_var += 1;
            map.insert(l.lit >> 1, new_lit);
            latch_new_lits.push(new_lit);
        }

        let mut gate_by_var: IdMap<u32, AndGate> = IdMap::default();
        for &g in &self.ands {
            gate_by_var.insert(g.lhs >> 1, g);
        }

        // Topological post-order walk over all AND gates.
        let mut ands = Vec::with_capacity(self.ands.len());
        let mut state: IdMap<u32, u8> = IdMap::default(); // 1 = visiting, 2 = done
        let mut stack: Vec<(u32, bool)> = Vec::new();
        for &g in &self.ands {
            let v = g.lhs >> 1;
            if state.contains_key(&v) {
                continue;
            }
            stack.push((v, false));
            while let Some((cur, expanded)) = stack.pop() {
                if state.get(&cur) == Some(&2) {
                    continue;
                }
                if !expanded {
                    if state.get(&cur) == Some(&1) {
                        return Err(Error::Unsupported("combinational cycle in AIGER".into()));
                    }
                    state.insert(cur, 1);
                    stack.push((cur, true));
                    if let Some(&ag) = gate_by_var.get(&cur) {
                        for rhs in [ag.rhs1, ag.rhs0] {
                            let rv = rhs >> 1;
                            if gate_by_var.contains_key(&rv) && state.get(&rv) != Some(&2) {
                                stack.push((rv, false));
                            }
                        }
                    }
                } else {
                    state.insert(cur, 2);
                    let ag = gate_by_var[&cur];
                    let remap = |lit: u32, map: &IdMap<u32, u32>| -> Result<u32, Error> {
                        let base = *map.get(&(lit >> 1)).ok_or_else(|| {
                            Error::Unsupported(format!("undefined AIGER literal {lit}"))
                        })?;
                        Ok(base ^ (lit & 1))
                    };
                    let r0 = remap(ag.rhs0, &map)?;
                    let r1 = remap(ag.rhs1, &map)?;
                    let (hi, lo) = if r0 >= r1 { (r0, r1) } else { (r1, r0) };
                    let new_lit = next_var * 2;
                    next_var += 1;
                    map.insert(cur, new_lit);
                    ands.push(AndGate {
                        lhs: new_lit,
                        rhs0: hi,
                        rhs1: lo,
                    });
                }
            }
        }

        let remap = |lit: u32| -> Result<u32, Error> {
            let base = *map
                .get(&(lit >> 1))
                .ok_or_else(|| Error::Unsupported(format!("undefined AIGER literal {lit}")))?;
            Ok(base ^ (lit & 1))
        };

        let mut latches = Vec::with_capacity(self.latches.len());
        for (l, &new_lit) in self.latches.iter().zip(&latch_new_lits) {
            latches.push(Latch {
                lit: new_lit,
                next: remap(l.next)?,
                reset: l.reset,
            });
        }
        let outputs: Result<Vec<u32>, _> = self.outputs.iter().map(|&o| remap(o)).collect();
        let bad: Result<Vec<u32>, _> = self.bad.iter().map(|&b| remap(b)).collect();
        let constraints: Result<Vec<u32>, _> = self.constraints.iter().map(|&c| remap(c)).collect();

        Ok(Aiger {
            max_var: next_var - 1,
            inputs,
            latches,
            outputs: outputs?,
            bad: bad?,
            constraints: constraints?,
            ands,
            symbols: self.symbols.clone(),
            comments: self.comments.clone(),
        })
    }

    /// Converts this AIGER circuit into a 1-bit [`TransitionSystem`] inside `cx`.
    pub fn to_transition_system(&self, cx: &mut Context) -> Result<TransitionSystem, Error> {
        let mut sym_names: IdMap<(u8, usize), String> = IdMap::default();
        for (tag, name) in &self.symbols {
            if let Some(first) = tag.as_bytes().first()
                && let Some(idx) = tag.get(1..).and_then(|s| s.parse::<usize>().ok())
            {
                sym_names.insert((*first, idx), name.clone());
            }
        }

        let mut ts = TransitionSystem::new();
        let mut var_expr: IdMap<u32, Expr> = IdMap::default();
        let f_const = cx.bool(false)?;
        let t_const = cx.bool(true)?;
        var_expr.insert(0, f_const);

        // AIGER labels are optional and need not be unique. Keep the display names
        // unambiguous too: simulation uses them to look up inputs and free states.
        let reserved: HashSet<_> = sym_names
            .iter()
            .filter_map(|(&(kind, _), name)| matches!(kind, b'i' | b'l').then_some(name.as_str()))
            .collect();
        let mut used = HashSet::new();
        let mut signal_name = |kind: u8, idx: usize| {
            let tag = format!("{}{idx}", char::from(kind));
            let label = sym_names.get(&(kind, idx));
            let mut name = label.unwrap_or(&tag).clone();
            if (label.is_none() && reserved.contains(name.as_str())) || used.contains(&name) {
                name = format!("{name}.{tag}");
                while reserved.contains(name.as_str()) || used.contains(&name) {
                    name.push('_');
                }
            }
            used.insert(name.clone());
            name
        };
        for (idx, &lit) in self.inputs.iter().enumerate() {
            let name = signal_name(b'i', idx);
            let sym = cx.symbol(name.as_str(), Width::W1)?;
            var_expr.insert(lit >> 1, sym);
            ts.add_input(name, sym);
        }
        let mut latch_syms = Vec::with_capacity(self.latches.len());
        for (idx, l) in self.latches.iter().enumerate() {
            let name = signal_name(b'l', idx);
            let sym = cx.symbol(name.as_str(), Width::W1)?;
            var_expr.insert(l.lit >> 1, sym);
            latch_syms.push((name, sym, l));
        }

        let mut gate_by_var: IdMap<u32, AndGate> = IdMap::default();
        for &g in &self.ands {
            gate_by_var.insert(g.lhs >> 1, g);
        }

        // Iteratively evaluate AND gates in topological order.
        let mut visiting: IdMap<u32, bool> = IdMap::default();
        let mut eval_lit = |cx: &mut Context, root_lit: u32| -> Result<Expr, Error> {
            let root_var = root_lit >> 1;
            if !var_expr.contains_key(&root_var) {
                let mut stack = vec![(root_var, false)];
                while let Some((v, expanded)) = stack.pop() {
                    if var_expr.contains_key(&v) {
                        continue;
                    }
                    let Some(&ag) = gate_by_var.get(&v) else {
                        return Err(Error::Unsupported(format!("undefined AIGER var {v}")));
                    };
                    if !expanded {
                        if visiting.insert(v, true).is_some() {
                            return Err(Error::Unsupported("cycle in AIGER AND gates".into()));
                        }
                        stack.push((v, true));
                        for rhs in [ag.rhs1, ag.rhs0] {
                            let rv = rhs >> 1;
                            if !var_expr.contains_key(&rv) {
                                stack.push((rv, false));
                            }
                        }
                    } else {
                        let e0 = {
                            let base = var_expr[&(ag.rhs0 >> 1)];
                            if ag.rhs0 & 1 == 1 {
                                cx.not(base)?
                            } else {
                                base
                            }
                        };
                        let e1 = {
                            let base = var_expr[&(ag.rhs1 >> 1)];
                            if ag.rhs1 & 1 == 1 {
                                cx.not(base)?
                            } else {
                                base
                            }
                        };
                        let e = cx.and(e0, e1)?;
                        var_expr.insert(v, e);
                    }
                }
            }
            let base = var_expr[&root_var];
            if root_lit & 1 == 1 {
                cx.not(base)
            } else {
                Ok(base)
            }
        };

        for (name, sym, l) in latch_syms {
            let next = eval_lit(cx, l.next)?;
            let init = match l.reset {
                Reset::Zero => Some(f_const),
                Reset::One => Some(t_const),
                Reset::Undef => None,
            };
            ts.add_state(StateVar {
                name,
                symbol: sym,
                init,
                next: Some(next),
            });
        }
        for (idx, &o) in self.outputs.iter().enumerate() {
            let name = sym_names
                .get(&(b'o', idx))
                .cloned()
                .unwrap_or_else(|| format!("o{idx}"));
            let e = eval_lit(cx, o)?;
            ts.add_output(name, e);
        }
        for (idx, &b) in self.bad.iter().enumerate() {
            let name = sym_names
                .get(&(b'b', idx))
                .cloned()
                .unwrap_or_else(|| format!("b{idx}"));
            let e = eval_lit(cx, b)?;
            ts.add_bad(name, e);
        }
        for &c in &self.constraints {
            let e = eval_lit(cx, c)?;
            ts.add_constraint(e);
        }

        Ok(ts)
    }

    /// Exports a combinational [`prove::aig::Aig`](crate::prove::aig::Aig) directly into an
    /// [`Aiger`] circuit (`rhs0 >= rhs1` canonicalized for binary AIGER export).
    #[cfg(feature = "prove")]
    pub fn from_aig(
        aig: &crate::prove::aig::Aig,
        inputs: &[crate::prove::aig::L],
        outputs: &[crate::prove::aig::L],
    ) -> Aiger {
        let mut map: IdMap<u32, u32> = IdMap::default();
        map.insert(0, 0);
        let mut next_var = 1u32;
        let mut aig_inputs = Vec::with_capacity(inputs.len());
        for &l in inputs {
            let var = l >> 1;
            let new_lit = next_var * 2;
            next_var += 1;
            map.insert(var, new_lit);
            aig_inputs.push(new_lit);
        }
        // Include any unmarked AIG input nodes encountered.
        for n in 1..aig.len() {
            if aig.is_input(n) && !map.contains_key(&(n as u32)) {
                let new_lit = next_var * 2;
                next_var += 1;
                map.insert(n as u32, new_lit);
                aig_inputs.push(new_lit);
            }
        }
        let mut ands = Vec::new();
        for n in 1..aig.len() {
            if let Some((a, b)) = aig.gate(n) {
                let ra = map[&(a >> 1)] ^ (a & 1);
                let rb = map[&(b >> 1)] ^ (b & 1);
                // `Aig::and` stores `a <= b`; binary AIGER requires `rhs0 >= rhs1`.
                let (hi, lo) = if ra >= rb { (ra, rb) } else { (rb, ra) };
                let new_lit = next_var * 2;
                next_var += 1;
                map.insert(n as u32, new_lit);
                ands.push(AndGate {
                    lhs: new_lit,
                    rhs0: hi,
                    rhs1: lo,
                });
            }
        }
        let aig_outputs = outputs.iter().map(|&l| map[&(l >> 1)] ^ (l & 1)).collect();
        Aiger {
            max_var: next_var - 1,
            inputs: aig_inputs,
            latches: Vec::new(),
            outputs: aig_outputs,
            bad: Vec::new(),
            constraints: Vec::new(),
            ands,
            symbols: Vec::new(),
            comments: String::new(),
        }
    }

    /// Loads this AIGER's inputs, latches (treated as primary AIG inputs), and AND gates into a
    /// [`prove::aig::Aig`](crate::prove::aig::Aig), returning `(aig, input_and_latch_lits, output_lits)`.
    #[cfg(feature = "prove")]
    pub fn to_aig(
        &self,
    ) -> Result<
        (
            crate::prove::aig::Aig,
            Vec<crate::prove::aig::L>,
            Vec<crate::prove::aig::L>,
        ),
        Error,
    > {
        use crate::prove::aig::{Aig, FALSE, L};
        let norm = self.canonicalize_for_binary()?;
        let mut g = Aig::new();
        let mut map: IdMap<u32, L> = IdMap::default();
        map.insert(0, FALSE);
        let mut in_lits = Vec::with_capacity(norm.inputs.len() + norm.latches.len());
        for &inp in &norm.inputs {
            let l = g.input();
            map.insert(inp >> 1, l);
            in_lits.push(l);
        }
        for latch in &norm.latches {
            let l = g.input();
            map.insert(latch.lit >> 1, l);
            in_lits.push(l);
        }
        for gate in &norm.ands {
            let a = map[&(gate.rhs0 >> 1)] ^ (gate.rhs0 & 1);
            let b = map[&(gate.rhs1 >> 1)] ^ (gate.rhs1 & 1);
            let out = g.and(a, b);
            map.insert(gate.lhs >> 1, out);
        }
        let out_lits: Vec<L> = norm
            .outputs
            .iter()
            .map(|&o| map[&(o >> 1)] ^ (o & 1))
            .collect();
        Ok((g, in_lits, out_lits))
    }

    /// Bit-blasts a word-level [`TransitionSystem`] (without array states) into a canonical
    /// [`Aiger`] circuit.
    #[cfg(feature = "prove")]
    pub fn from_transition_system(
        cx: &mut Context,
        ts: &TransitionSystem,
        max_nodes: usize,
    ) -> Result<Aiger, Error> {
        use crate::prove::Blaster;
        ts.validate(cx)?;
        if !ts.array_states.is_empty() {
            return Err(Error::Unsupported(
                "AIGER export does not support array states".into(),
            ));
        }
        if !ts.init_constraints.is_empty() {
            return Err(Error::Unsupported(
                "AIGER export does not support arbitrary init_constraints".into(),
            ));
        }
        let mut b = Blaster::new(cx, max_nodes);

        // Blast inputs first so their AIG input nodes get created cleanly.
        let mut input_bits = Vec::new();
        let mut symbols = Vec::new();
        for (name, sym) in &ts.inputs {
            let id = b.cx.id(*sym)?;
            let bits = b.blast(id)?;
            for (bit_idx, &l) in bits.iter().enumerate() {
                let sname = if bits.len() == 1 {
                    name.clone()
                } else {
                    format!("{name}[{bit_idx}]")
                };
                symbols.push((format!("i{}", input_bits.len()), sname));
                input_bits.push(l);
            }
        }
        let mut state_bits = Vec::new();
        let mut latch_resets = Vec::new();
        for st in &ts.states {
            let id = b.cx.id(st.symbol)?;
            let bits = b.blast(id)?;
            let init_const = match st.init {
                Some(ie) => match b.cx.as_const(ie)? {
                    Some(cv) => Some(cv),
                    None => {
                        return Err(Error::Unsupported(
                            "AIGER export requires constant or unconstrained latch init values"
                                .into(),
                        ));
                    }
                },
                None => None,
            };
            for (bit_idx, &l) in bits.iter().enumerate() {
                let sname = if bits.len() == 1 {
                    st.name.clone()
                } else {
                    format!("{}[{bit_idx}]", st.name)
                };
                symbols.push((format!("l{}", state_bits.len()), sname));
                state_bits.push(l);
                let r = match init_const {
                    Some(cv) => {
                        if cv.bit(bit_idx as u16) == Some(true) {
                            Reset::One
                        } else {
                            Reset::Zero
                        }
                    }
                    None => Reset::Undef,
                };
                latch_resets.push(r);
            }
        }

        // Blast next-state functions, outputs, bad, constraints.
        let mut next_lits = Vec::with_capacity(state_bits.len());
        for st in &ts.states {
            let w = b.cx.width(st.symbol)?.bits() as usize;
            if let Some(ne) = st.next {
                let nid = b.cx.id(ne)?;
                next_lits.extend(b.blast(nid)?);
            } else {
                for bit_idx in 0..w {
                    let free = b.g.input();
                    let name = if w == 1 {
                        format!("{}.free", st.name)
                    } else {
                        format!("{}.free[{bit_idx}]", st.name)
                    };
                    symbols.push((format!("i{}", input_bits.len()), name));
                    input_bits.push(free);
                    next_lits.push(free);
                }
            }
        }
        let mut out_lits = Vec::new();
        for (name, oe) in &ts.outputs {
            let oid = b.cx.id(*oe)?;
            let bits = b.blast(oid)?;
            for (bit_idx, &l) in bits.iter().enumerate() {
                let sname = if bits.len() == 1 {
                    name.clone()
                } else {
                    format!("{name}[{bit_idx}]")
                };
                symbols.push((format!("o{}", out_lits.len()), sname));
                out_lits.push(l);
            }
        }
        let mut bad_lits = Vec::new();
        for (name, be) in &ts.bad {
            let bid = b.cx.id(*be)?;
            let l = b.blast(bid)?[0];
            symbols.push((format!("b{}", bad_lits.len()), name.clone()));
            bad_lits.push(l);
        }
        let mut con_lits = Vec::new();
        for &ce in &ts.constraints {
            let cid = b.cx.id(ce)?;
            con_lits.push(b.blast(cid)?[0]);
        }

        // Build canonical AIGER numbering: inputs -> latches -> gates.
        let mut map: IdMap<u32, u32> = IdMap::default();
        map.insert(0, 0);
        let mut next_var = 1u32;
        let mut aig_inputs = Vec::with_capacity(input_bits.len());
        for &l in &input_bits {
            let new_lit = next_var * 2;
            next_var += 1;
            map.insert(l >> 1, new_lit);
            aig_inputs.push(new_lit);
        }
        // Any remaining AIG inputs (e.g., extra free symbols) become primary inputs.
        for n in 1..b.g.len() {
            if b.g.is_input(n)
                && !map.contains_key(&(n as u32))
                && !state_bits.iter().any(|&sl| (sl >> 1) == n as u32)
            {
                let new_lit = next_var * 2;
                next_var += 1;
                map.insert(n as u32, new_lit);
                aig_inputs.push(new_lit);
            }
        }
        let mut latch_lits = Vec::with_capacity(state_bits.len());
        for &l in &state_bits {
            let new_lit = next_var * 2;
            next_var += 1;
            map.insert(l >> 1, new_lit);
            latch_lits.push(new_lit);
        }
        let mut ands = Vec::new();
        for n in 1..b.g.len() {
            if let Some((a, c)) = b.g.gate(n) {
                let ra = map[&(a >> 1)] ^ (a & 1);
                let rc = map[&(c >> 1)] ^ (c & 1);
                let (hi, lo) = if ra >= rc { (ra, rc) } else { (rc, ra) };
                let new_lit = next_var * 2;
                next_var += 1;
                map.insert(n as u32, new_lit);
                ands.push(AndGate {
                    lhs: new_lit,
                    rhs0: hi,
                    rhs1: lo,
                });
            }
        }
        let remap = |l: u32| map[&(l >> 1)] ^ (l & 1);
        let latches: Vec<Latch> = latch_lits
            .into_iter()
            .zip(next_lits)
            .zip(latch_resets)
            .map(|((lit, next), reset)| Latch {
                lit,
                next: remap(next),
                reset,
            })
            .collect();
        Ok(Aiger {
            max_var: next_var - 1,
            inputs: aig_inputs,
            latches,
            outputs: out_lits.into_iter().map(remap).collect(),
            bad: bad_lits.into_iter().map(remap).collect(),
            constraints: con_lits.into_iter().map(remap).collect(),
            ands,
            symbols,
            comments: String::new(),
        })
    }
}
