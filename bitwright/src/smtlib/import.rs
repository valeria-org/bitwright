//! SMT-LIB 2.6 import of a QF_BV subset, and of floating-point (QF_BVFP) terms.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::error::Error;
use crate::expr::{Context, Expr};
use crate::fp::{FpCmpOp, FpFormat, FpOp, FpTest, RoundingMode};
use crate::ops::{BinOp, CmpOpExt, UnOp};
use crate::text::SyntaxError;
use crate::{BitVec, SymbolKey, Width};

#[cfg(feature = "prove")]
#[path = "arithmetic.rs"]
pub(super) mod arithmetic;
#[path = "fp_relations.rs"]
mod fp_relations;
#[path = "int.rs"]
mod int;
#[path = "real_constants.rs"]
mod real_constants;
#[path = "real_order.rs"]
mod real_order;
#[cfg(feature = "prove")]
pub(super) use int::decimal;
#[cfg(feature = "prove")]
#[path = "query_index.rs"]
mod query_index;
#[path = "rows.rs"]
pub(super) mod rows;
#[path = "wide.rs"]
mod wide;
#[path = "wide_arrays.rs"]
pub(super) mod wide_arrays;
use wide::MAX_WIDE;
pub(super) use wide::Wide;
use wide_arrays::Shape as WideShape;

/// The reader counts depth at the points where evaluation can recurse.
const MAX_DEPTH: usize = 512;

/// A script's declarations, definitions and assertions, in order.
#[derive(Clone, Debug, Default)]
#[non_exhaustive]
pub struct Import {
    /// Declared constants (`declare-const`, or `declare-fun` without parameters) as symbols. A
    /// `Bool` constant is a 1-bit symbol.
    pub symbols: Vec<(String, Expr)>,
    /// Definitions without parameters (`define-fun`), by name. A `Bool` is a 1-bit expression.
    pub definitions: Vec<(String, Expr)>,
    /// Asserted formulas, as 1-bit expressions.
    pub assertions: Vec<Expr>,
    /// Declared arrays, as memories (see [`crate::memory`]): a `select` is a load of their
    /// final contents' history, so a model's values for the reads' symbols
    /// ([`Memory::reads`](crate::memory::Memory::reads)) give the array's cells.
    pub arrays: Vec<(String, crate::memory::Memory)>,
}

impl Import {
    /// The definition named `name`.
    pub fn definition(&self, name: &str) -> Option<Expr> {
        self.definitions
            .iter()
            .find(|(n, _)| n == name)
            .map(|&(_, e)| e)
    }
}

/// Reads a QF_BV script into `cx`.
///
/// Accepted: `set-logic`, `set-info`, `set-option`, `declare-const`, `declare-fun` without
/// parameters, `define-fun` (one with parameters is expanded where it is applied),
/// `define-const`, `define-sort` and `declare-sort` without parameters (the reader keeps
/// declared sorts distinct and represents their elements by opaque 64-bit values), `assert`, the query commands (`check-sat`, `get-model`,
/// `get-value`, `echo`), which are ignored, and `exit`, which ends the script: no command after
/// it runs (the whole text must still be well formed). Sorts are `Bool` and `(_ BitVec n)` with
/// `1 ≤ n ≤ 512`. Terms are literals (`#b…`, `#x…`, `(_ bvN n)`), `let`, `ite`, `=`,
/// `distinct`, `(! t :named n)` (`n` names `t` from there on, as a definition), the core
/// Boolean operators, and every operator of the QF_BV theory and its
/// extensions (`bvnand`, `bvnor`, `bvxnor`, `bvcomp`, `bvsmod`, the overflow predicates
/// `bvnego`, `bvuaddo`, `bvsaddo`, `bvusubo`, `bvssubo`, `bvumulo`, `bvsmulo`, `bvsdivo`, the `u`/`s` comparisons,
/// `repeat`, `rotate_left`, `rotate_right`, `zero_extend`, `sign_extend`, `extract`).
///
/// Floats: the sorts `(_ FloatingPoint eb sb)`, `Float16`, `Float32`, `Float64`, `Float128`
/// (a float constant is a symbol of `eb + sb` bits holding its encoding) and `RoundingMode`
/// (its five constants, by either name; a declared one is a 3-bit symbol asserted below 5,
/// and a term with it as an operand is read once for each mode, the symbol choosing); `(fp s e m)`,
/// `(_ +zero eb sb)`, `-zero`, `+oo`, `-oo`, `NaN`; every operator of the FloatingPoint
/// theory, the comparisons chainable; `to_fp` from bits, a float, a signed integer or a real
/// constant (a numeral, a decimal, `(- r)`, `(/ n m)`), `to_fp_unsigned`, `fp.to_ubv` and
/// `fp.to_sbv` (saturating, as bitwright defines them), and z3's `fp.to_ieee_bv` (a NaN as the
/// canonical one). `=` on floats treats every NaN as one value. What SMT-LIB leaves open
/// (the zero `fp.min` of `+0` and `−0` returns, conversions out of range) takes bitwright's
/// definitions here; a solver session ([`run`](super::run)) leaves it open, as symbols.
///
/// Arrays (QF_ABV): the sort `(Array (_ BitVec n) (_ BitVec m))`, declared constants of it,
/// `select` and `store`, read as [`memory`](crate::memory) loads and stores; an array chosen
/// by `ite`, a constant array (`(as const …)`) and a store into either are read through
/// element by element, and an equality of arrays is a Boolean with the constraints of
/// extensionality: an index where the two differ when it is false, and agreement at every
/// index the script reads or writes when it is true. Equalities involving
/// constant arrays also check agreement outside those indices.
///
/// Uninterpreted functions (`declare-fun` with parameters, over bit-vectors, Booleans and
/// floats): each application is a symbol of its own, named `f!k`, and for every two
/// applications of one function an assertion is added that their results are equal where all
/// their arguments are. Those assertions are the function's whole meaning; they are among
/// [`Import::assertions`], before the assertion whose terms made the applications.
///
/// Anything else is an error. Symbol names `#k` and `$k` (decimal `k`) read as integer and
/// fresh keys, so an [`export`](super::export)ed script reads back to the same symbols.
pub fn import(cx: &mut Context, script: &str) -> Result<Import, Error> {
    // A syntax error anywhere fails the import before any command runs.
    let mut env = Env::new(false);
    env.reserve(check(script)?);
    let mut st = State::new(cx, &mut env);
    // Then one top-level form at a time: syntax buffers are bounded by the largest command.
    let mut sx = Sx::default();
    let mut pos = 0;
    while let Some(top) = sx.read(script, &mut pos)? {
        st.command(&sx, top)?;
        if st.env.exited {
            break;
        }
    }
    st.complete_array_equalities()?;
    Ok(env.out)
}

// ----- the reader ----------------------------------------------------------------------------

/// A token of a form: a symbol or literal borrowed from the script, or a list.
#[derive(Copy, Clone, Debug)]
pub(super) enum Tok<'s> {
    /// A symbol or keyword, bars removed.
    Sym(&'s str),
    /// A numeral, `#b`/`#x` literal, or string.
    Lit(&'s str),
    /// A list, whose elements are `kids[start..end]`.
    List(u32, u32),
}

/// A lexeme: a parenthesis or an atom.
enum Lex<'s> {
    Open,
    Close,
    Atom(Tok<'s>),
}

fn syntax(message: &str, start: usize, end: usize) -> Error {
    Error::Syntax(SyntaxError::new(message, start, end))
}

/// The lexeme at or after `*i`, skipping blanks and comments, with its span; `None` at the end.
#[inline(always)]
fn lex<'s>(src: &'s str, i: &mut usize) -> Result<Option<(Lex<'s>, usize, usize)>, Error> {
    let b = src.as_bytes();
    while *i < b.len() {
        let start = *i;
        match b[start] {
            b' ' | b'\t' | b'\r' | b'\n' => *i += 1,
            b';' => {
                while *i < b.len() && b[*i] != b'\n' {
                    *i += 1;
                }
            }
            b'(' => {
                *i += 1;
                return Ok(Some((Lex::Open, start, *i)));
            }
            b')' => {
                *i += 1;
                return Ok(Some((Lex::Close, start, *i)));
            }
            b'|' => {
                *i += 1;
                while *i < b.len() && b[*i] != b'|' {
                    if b[*i] == b'\\' {
                        return Err(syntax("'\\' in a quoted symbol", *i, *i + 1));
                    }
                    *i += 1;
                }
                if *i >= b.len() {
                    return Err(syntax("unterminated quoted symbol", start, *i));
                }
                *i += 1;
                let name = &src[start + 1..*i - 1];
                return Ok(Some((Lex::Atom(Tok::Sym(name)), start, *i)));
            }
            b'"' => {
                *i += 1;
                loop {
                    if *i >= b.len() {
                        return Err(syntax("unterminated string", start, *i));
                    }
                    if b[*i] == b'"' {
                        if b.get(*i + 1) == Some(&b'"') {
                            *i += 2;
                            continue;
                        }
                        *i += 1;
                        break;
                    }
                    *i += 1;
                }
                return Ok(Some((Lex::Atom(Tok::Lit(&src[start..*i])), start, *i)));
            }
            _ => {
                while *i < b.len()
                    && !matches!(
                        b[*i],
                        b' ' | b'\t' | b'\r' | b'\n' | b'(' | b')' | b';' | b'|' | b'"'
                    )
                {
                    *i += 1;
                }
                let s = &src[start..*i];
                let tok = if s.starts_with('#') || s.as_bytes()[0].is_ascii_digit() {
                    Tok::Lit(s)
                } else {
                    Tok::Sym(s)
                };
                return Ok(Some((Lex::Atom(tok), start, *i)));
            }
        }
    }
    Ok(None)
}

/// Checks the syntax of the whole script (balance, depth, quoted symbols and strings) without
/// building anything, reserving prefixes of numbered symbols for array reads.
pub(super) fn check(src: &str) -> Result<HashSet<&str>, Error> {
    // Every open list: its start, its depth, its elements so far, and its head.
    let mut open: Vec<(usize, usize, usize, Option<&str>)> = Vec::new();
    let mut i = 0;
    let mut reserved_read_prefixes = HashSet::new();
    while let Some((lexeme, start, end)) = lex(src, &mut i)? {
        match lexeme {
            Lex::Open => {
                let depth = match open.last() {
                    Some(&(_, d, items, head)) => d + list_depth(items, head, src, i, true)?,
                    None => 0,
                };
                if depth >= MAX_DEPTH {
                    return Err(syntax("nested too deeply", start, end));
                }
                open.push((start, depth, 0, None));
            }
            Lex::Close => {
                if open.pop().is_none() {
                    return Err(syntax("unbalanced ')'", start, end));
                }
                if let Some(parent) = open.last_mut() {
                    parent.2 += 1;
                }
            }
            Lex::Atom(tok) => {
                if let Some(list) = open.last_mut() {
                    if list.2 == 0
                        && let Tok::Sym(head) = tok
                    {
                        list.3 = Some(head);
                    }
                    list.2 += 1;
                }
                if let Tok::Sym(name) = tok
                    && let Some((prefix, index)) = name.rsplit_once('.')
                    && !index.is_empty()
                    && index.bytes().all(|b| b.is_ascii_digit())
                {
                    reserved_read_prefixes.insert(prefix);
                }
            }
        }
    }
    match open.last() {
        Some(&(start, ..)) => Err(syntax("unbalanced '('", start, src.len())),
        None => Ok(reserved_read_prefixes),
    }
}

/// Consecutive stores and choices share one iterative evaluator. Let
/// bodies and chains of a single associative operator are iterative too.
/// Charge depth when crossing between these groups, where the reader
/// can still make a recursive call.
fn list_depth(
    items: usize,
    head: Option<&str>,
    src: &str,
    mut pos: usize,
    strings: bool,
) -> Result<usize, Error> {
    match head {
        Some("str.++")
            if strings
                && matches!(
                    lex(src, &mut pos)?,
                    Some((Lex::Atom(Tok::Sym("str.++")), ..))
                ) =>
        {
            Ok(0)
        }
        Some("let") if items == 2 => Ok(0),
        Some("store" | "ite")
            if matches!(
                lex(src, &mut pos)?,
                Some((Lex::Atom(Tok::Sym("store" | "ite")), ..))
            ) =>
        {
            Ok(0)
        }
        Some(op @ ("and" | "or" | "+" | "*")) if matches!(lex(src, &mut pos)?, Some((Lex::Atom(Tok::Sym(h)), ..)) if h == op) => {
            Ok(0)
        }
        _ => Ok(1),
    }
}

/// One s-expression node stored by byte span into `Sx::src`, so parsed trees have no
/// lifetime dependency and can be cached across `define-fun` applications without re-lexing.
#[derive(Copy, Clone)]
enum SpanTok {
    Sym(usize, usize),
    Lit(usize, usize),
    List(u32, u32),
}

/// One top-level form: its tokens with their spans in the script. The buffers are reused from
/// one form to the next, or borrowed from a cached [`ParsedFun`].
#[derive(Default)]
pub(super) struct Sx<'s> {
    /// The text the form was read from.
    src: &'s str,
    nodes: std::borrow::Cow<'s, [(SpanTok, usize, usize)]>,
    /// The elements of every list, each list's contiguous.
    kids: std::borrow::Cow<'s, [u32]>,
    /// While reading: the elements of the open lists read so far.
    stack: Vec<u32>,
    /// While reading: each open list's start, where its elements begin in `stack`, and its
    /// depth (see [`list_depth`]).
    open: Vec<(usize, usize, usize)>,
}

/// Pre-parsed body of a parameterized `define-fun`, reused with zero re-lexing at every call.
struct ParsedBody {
    src: String,
    nodes: Vec<(SpanTok, usize, usize)>,
    kids: Vec<u32>,
    root: u32,
}

impl ParsedBody {
    fn parse(src: String) -> Result<Self, Error> {
        let mut sx = Sx::default();
        let Some(root) = sx.read(&src, &mut 0)? else {
            return Err(syntax("the function has no body", 0, src.len()));
        };
        let nodes = sx.nodes.into_owned();
        let kids = sx.kids.into_owned();
        Ok(ParsedBody {
            src,
            nodes,
            kids,
            root,
        })
    }

    fn as_sx(&self) -> Sx<'_> {
        Sx {
            src: &self.src,
            nodes: std::borrow::Cow::Borrowed(&self.nodes),
            kids: std::borrow::Cow::Borrowed(&self.kids),
            stack: Vec::new(),
            open: Vec::new(),
        }
    }
}

impl<'s> Sx<'s> {
    /// Reads the form at or after `*pos`, replacing the previous one: its root, or `None` at the
    /// end of the script.
    pub(super) fn read(&mut self, src: &'s str, pos: &mut usize) -> Result<Option<u32>, Error> {
        self.read_form(src, pos, false)
    }

    /// During the syntax prepass a run of concatenations can be one
    /// level. Only string sessions consume it iteratively. Check the
    /// usual depth here for any other use of the same symbol.
    pub(super) fn read_form(
        &mut self,
        src: &'s str,
        pos: &mut usize,
        strings: bool,
    ) -> Result<Option<u32>, Error> {
        self.src = src;
        self.nodes.to_mut().clear();
        self.kids.to_mut().clear();
        self.stack.clear();
        self.open.clear();
        while let Some((lexeme, start, end)) = lex(src, pos)? {
            let node = match lexeme {
                Lex::Open => {
                    let depth = match self.open.last() {
                        Some(&(_, base, d)) => {
                            let head = self.stack.get(base).and_then(|&id| self.sym(id));
                            d + list_depth(self.stack.len() - base, head, src, *pos, strings)?
                        }
                        None => 0,
                    };
                    if depth >= MAX_DEPTH {
                        return Err(syntax("nested too deeply", start, end));
                    }
                    self.open.push((start, self.stack.len(), depth));
                    continue;
                }
                Lex::Close => {
                    let Some((list_start, base, _)) = self.open.pop() else {
                        return Err(syntax("unbalanced ')'", start, end));
                    };
                    let kids = self.kids.to_mut();
                    let first = kids.len() as u32;
                    kids.extend_from_slice(&self.stack[base..]);
                    self.stack.truncate(base);
                    (SpanTok::List(first, kids.len() as u32), list_start, end)
                }
                Lex::Atom(tok) => {
                    let span_tok = match tok {
                        Tok::Sym(_) if src.as_bytes().get(start) == Some(&b'|') => {
                            SpanTok::Sym(start + 1, end - 1)
                        }
                        Tok::Sym(_) => SpanTok::Sym(start, end),
                        Tok::Lit(_) => SpanTok::Lit(start, end),
                        Tok::List(a, b) => SpanTok::List(a, b),
                    };
                    (span_tok, start, end)
                }
            };
            let nodes = self.nodes.to_mut();
            let id = nodes.len() as u32;
            nodes.push(node);
            if self.open.is_empty() {
                return Ok(Some(id));
            }
            self.stack.push(id);
        }
        match self.open.last() {
            Some(&(start, ..)) => Err(syntax("unbalanced '('", start, src.len())),
            None => Ok(None),
        }
    }

    pub(super) fn tok(&self, id: u32) -> Tok<'s> {
        match self.nodes[id as usize].0 {
            SpanTok::Sym(a, b) => Tok::Sym(&self.src[a..b]),
            SpanTok::Lit(a, b) => Tok::Lit(&self.src[a..b]),
            SpanTok::List(a, b) => Tok::List(a, b),
        }
    }

    /// The form `id` as written.
    pub(super) fn text(&self, id: u32) -> &'s str {
        let (_, s, e) = self.nodes[id as usize];
        &self.src[s..e]
    }

    pub(super) fn err(&self, id: u32, message: &str) -> Error {
        let (_, s, e) = self.nodes[id as usize];
        syntax(message, s, e)
    }

    pub(super) fn list(&self, id: u32) -> Option<&[u32]> {
        match self.tok(id) {
            Tok::List(a, b) => Some(&self.kids[a as usize..b as usize]),
            _ => None,
        }
    }

    /// Collect an associative expression in source order without
    /// recursively evaluating its spine. Preserve each inner arity check.
    pub(super) fn operands<'a>(
        &self,
        op: &str,
        args: &'a [u32],
        min: usize,
    ) -> Result<std::borrow::Cow<'a, [u32]>, Error> {
        let nested = |id| {
            let (&head, rest) = self.list(id)?.split_first()?;
            (self.sym(head) == Some(op)).then_some(rest)
        };
        if !args.iter().any(|&a| nested(a).is_some()) {
            return Ok(std::borrow::Cow::Borrowed(args));
        }
        let mut pending: Vec<_> = args.iter().rev().copied().collect();
        let mut flat = Vec::new();
        while let Some(a) = pending.pop() {
            if let Some(children) = nested(a) {
                if children.len() < min {
                    return Err(self.err(a, "wrong number of operands"));
                }
                pending.extend(children.iter().rev().copied());
            } else {
                flat.push(a);
            }
        }
        Ok(std::borrow::Cow::Owned(flat))
    }

    pub(super) fn sym(&self, id: u32) -> Option<&'s str> {
        match self.tok(id) {
            Tok::Sym(s) => Some(s),
            _ => None,
        }
    }

    pub(super) fn name(&self, id: u32) -> Result<&'s str, Error> {
        self.sym(id)
            .ok_or_else(|| self.err(id, "expected a symbol"))
    }

    pub(super) fn numeral(&self, id: u32) -> Result<u32, Error> {
        match self.tok(id) {
            Tok::Lit(s) if s.bytes().all(|c| c.is_ascii_digit()) => s
                .parse::<u32>()
                .map_err(|_| self.err(id, "numeral out of range")),
            _ => Err(self.err(id, "expected a numeral")),
        }
    }

    fn width(&self, id: u32, n: u32) -> Result<Width, Error> {
        u16::try_from(n)
            .ok()
            .and_then(|n| Width::new(n).ok())
            .ok_or_else(|| self.err(id, "bit-vector widths must be 1..=512"))
    }

    fn sort(&self, id: u32, defined: &HashMap<String, Sort>) -> Result<Sort, Error> {
        if let Some(&sort) = self.sym(id).and_then(|name| defined.get(name)) {
            return Ok(sort);
        }
        match self.sym(id) {
            Some("Bool") => return Ok(Sort::Bool),
            Some("Int") => return Ok(Sort::Int),
            Some("Real") => return Ok(Sort::Real),
            Some("RoundingMode") => return Ok(Sort::Rm),
            Some("Float16") => return Ok(Sort::Fp(FpFormat::F16)),
            Some("Float32") => return Ok(Sort::Fp(FpFormat::F32)),
            Some("Float64") => return Ok(Sort::Fp(FpFormat::F64)),
            Some("Float128") => return Ok(Sort::Fp(FpFormat::F128)),
            _ => {}
        }
        if let Some(k) = self.list(id)
            && k.len() == 4
            && self.sym(k[0]) == Some("_")
            && self.sym(k[1]) == Some("FloatingPoint")
        {
            let (eb, sb) = (self.numeral(k[2])?, self.numeral(k[3])?);
            return FpFormat::new(eb, sb)
                .map(Sort::Fp)
                .map_err(|e| self.err(id, &e.to_string()));
        }
        if let Some(k) = self.list(id)
            && k.len() == 3
            && self.sym(k[0]) == Some("_")
            && self.sym(k[1]) == Some("BitVec")
        {
            let n = self.numeral(k[2])?;
            if n > 512 && n <= MAX_WIDE {
                return Ok(Sort::Wide(n));
            }
            return Ok(Sort::Bv(self.width(k[2], n)?));
        }
        if let Some(k) = self.list(id)
            && k.len() == 3
            && self.sym(k[0]) == Some("Array")
        {
            let index = self.sort(k[1], defined)?;
            let element = self.sort(k[2], defined)?;
            if index == Sort::Int && element == Sort::Int {
                return Ok(Sort::IntArray);
            }
            if matches!(index, Sort::Wide(_)) || matches!(element, Sort::Wide(_)) {
                let shape = WideShape::of(index, element)
                    .ok_or_else(|| self.err(id, "invalid wide array sort"))?;
                return Ok(Sort::WideArray(shape));
            }
            let cell = |at, sort| {
                CellSort::of(sort).ok_or_else(|| {
                    self.err(
                        at,
                        "expected a Boolean, bit-vector or declared sort, or a floating-point element",
                    )
                })
            };
            if let Sort::Array(row) = element {
                if !matches!(index, Sort::Bv(_) | Sort::Bool) {
                    return Err(self.err(k[1], "expected a Boolean or bit-vector outer index"));
                }
                return Ok(Sort::Rows(rows::Shape {
                    index: cell(k[1], index)?,
                    row,
                }));
            }
            let element = match element {
                Sort::Fp(f) => CellSort::Fp(f),
                _ => cell(k[2], element)?,
            };
            return Ok(Sort::Array(ArraySort {
                index: cell(k[1], index)?,
                element,
            }));
        }
        Err(self.err(
            id,
            "unsupported sort (Bool, (_ BitVec n), an Array of them, a FloatingPoint sort or \
             RoundingMode)",
        ))
    }
}

// ----- terms ---------------------------------------------------------------------------------

/// A term's value: a bit-vector, a Boolean as a 1-bit expression, a float as its encoding in its
/// format, or a rounding mode (constants only).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(super) enum Val {
    Bv(Expr),
    /// A value of an uninterpreted sort and its nominal sort identity.
    Free(Expr, u32),
    Bool(Expr),
    Fp(Expr, FpFormat),
    Rm(RoundingMode),
    /// A rounding mode that is not a constant: a 3-bit expression, 0 to 4 for the modes in
    /// [`MODES`]' order (a declared one is constrained to that range).
    RmVar(Expr),
    /// An array: a memory of [`Import::arrays`] at a version.
    Array(u32, crate::memory::Version, ArraySort),
    /// An array made from others (an [`Arr`] of the environment).
    Arr(u32, ArraySort),
    /// A native `QF_ABV` array node in the expression context (used in solver sessions).
    ArrNode(crate::ArrayExpr, ArraySort),
    /// An array of native arrays. The outer dimension is reduced to observed rows.
    Rows(u32, rows::Shape),
    /// A native array for each limb of a wide element, sharing an address space.
    WideArray(u32, WideShape),
    /// A bit-vector above 512 bits (a [`Wide`] of the environment): limbs.
    Wide(u32),
    /// An integer with a range: a signed bit-vector wide enough for it (see `int`).
    Int(Expr),
    /// A concrete rational in a floating-point term.
    Real(u32),
    /// A finite order key for comparisons of symbolic projections to Real.
    RealKey(Expr),
    /// A symbolic conversion, kept at source precision until its use.
    Projection(Expr, FpFormat),
    /// A symbolic arithmetic term in a numeric session.
    #[cfg(feature = "prove")]
    Arithmetic(u32),
    /// A tag in the numeric solver, with a separate nominal sort.
    #[cfg(feature = "prove")]
    Abstract(u32, u32),
    #[cfg(feature = "prove")]
    IntArray(u32),
}

/// An array that is not a declared one at a version.
#[derive(Copy, Clone)]
enum Arr {
    /// `(ite c a b)`.
    Ite(Expr, Val, Val),
    /// `((as const (Array I E)) v)`: the value at every index.
    Const(Expr),
    /// `(store a i v)` where `a` is not a declared array at a version.
    Store(Val, Expr, Expr),
}

impl Val {
    pub(super) fn array_sort(self) -> Option<ArraySort> {
        match self {
            Self::Array(_, _, sort) | Self::Arr(_, sort) | Self::ArrNode(_, sort) => Some(sort),
            _ => None,
        }
    }

    /// The expression of a value that has one (a rounding mode has none).
    pub(super) fn expr(self) -> Option<Expr> {
        match self {
            Val::Bv(e)
            | Val::Free(e, _)
            | Val::Bool(e)
            | Val::Fp(e, _)
            | Val::RmVar(e)
            | Val::Int(e) => Some(e),
            Val::Rm(_)
            | Val::Array(..)
            | Val::Arr(..)
            | Val::ArrNode(..)
            | Val::Rows(..)
            | Val::WideArray(..)
            | Val::Real(_)
            | Val::RealKey(_)
            | Val::Projection(..)
            | Val::Wide(_) => None,
            #[cfg(feature = "prove")]
            Val::Arithmetic(_) | Val::Abstract(..) | Val::IntArray(_) => None,
        }
    }
}

#[derive(Copy, Clone)]
enum BoundSort {
    Free(u32),
    Bool,
    Bv(Width),
    Fp(FpFormat),
    Rm,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub(super) enum Sort {
    Free(u32),
    Bool,
    Bv(Width),
    Fp(FpFormat),
    Rm,
    Array(ArraySort),
    Rows(rows::Shape),
    WideArray(WideShape),
    IntArray,
    /// A bit-vector above 512 bits, of this many.
    Wide(u32),
    /// The integers (read where a bit-vector bounds them).
    Int,
    /// Real variables are available in real and mixed arithmetic sessions.
    Real,
}

/// Index and element sorts retain their identities even when their
/// representations in the word solver have the same width.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct ArraySort {
    pub(super) index: CellSort,
    pub(super) element: CellSort,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum CellSort {
    Bool,
    Bv(Width),
    Free(u32),
    // Accepted as a payload. Indices and function keys need an
    // injective encoding, which raw NaN representations do not have.
    Fp(FpFormat),
}

impl CellSort {
    pub(super) fn of(sort: Sort) -> Option<Self> {
        match sort {
            Sort::Bool => Some(Self::Bool),
            Sort::Bv(w) => Some(Self::Bv(w)),
            Sort::Free(id) => Some(Self::Free(id)),
            _ => None,
        }
    }

    pub(super) fn sort(self) -> Sort {
        match self {
            Self::Bool => Sort::Bool,
            Self::Bv(w) => Sort::Bv(w),
            Self::Free(id) => Sort::Free(id),
            Self::Fp(f) => Sort::Fp(f),
        }
    }

    pub(super) fn width(self) -> Width {
        match self {
            Self::Bool => Width::W1,
            Self::Bv(w) => w,
            Self::Free(_) => Width::W64,
            Self::Fp(f) => f.width(),
        }
    }

    fn value(self, e: Expr) -> Val {
        match self {
            Self::Bool => Val::Bool(e),
            Self::Bv(_) => Val::Bv(e),
            Self::Free(id) => Val::Free(e, id),
            Self::Fp(f) => Val::Fp(e, f),
        }
    }
}

/// `let` bindings: each name's values, innermost last, and the names in binding order.
#[derive(Default)]
struct Scope<'s> {
    /// A binder has no value while visiting the closed labels of an
    /// unapplied function. Its name still hides any enclosing declaration.
    values: HashMap<&'s str, Vec<Option<Val>>>,
    order: Vec<&'s str>,
    /// A named term may introduce locals, but may not refer to an outer local.
    closed: Option<usize>,
}

impl<'s> Scope<'s> {
    fn len(&self) -> usize {
        self.order.len()
    }

    fn bind(&mut self, name: &'s str, v: Val) {
        self.push(name, Some(v));
    }

    fn push(&mut self, name: &'s str, v: Option<Val>) {
        self.values.entry(name).or_default().push(v);
        self.order.push(name);
    }

    /// Drops the bindings after the first `len`.
    fn truncate(&mut self, len: usize) {
        while self.order.len() > len {
            let name = self.order.pop().unwrap_or_default();
            if let Some(vs) = self.values.get_mut(name) {
                vs.pop();
                if vs.is_empty() {
                    self.values.remove(name);
                }
            }
        }
    }

    fn get(&self, name: &str) -> Option<Val> {
        self.values
            .get(name)
            .and_then(|vs| vs.last())
            .copied()
            .flatten()
    }
}

/// What a script has declared and defined so far: all that outlives a command, none of it
/// borrowed from the script's text (so a script may arrive in pieces).
pub(super) struct Env {
    #[cfg(feature = "prove")]
    pub(super) arithmetic: Option<Box<arithmetic::Theory>>,
    /// Declared and defined names, and whether a term has read each so far.
    pub(super) globals: HashMap<String, (Val, bool)>,
    /// Those names in the order they were bound: a scope's are the ones after its start.
    pub(super) journal: Vec<String>,
    /// Defined functions with parameters, and their names in definition order.
    funs: HashMap<String, Rc<Fun>>,
    fun_journal: Vec<String>,
    /// Inline definitions in model queries outlive the model that printed them.
    #[cfg(feature = "prove")]
    labels: QueryLabels,
    /// Declared functions with parameters (uninterpreted), their names in declaration order,
    /// and each application made so far: the symbol that stands for its result.
    pub(super) ufs: HashMap<String, Rc<Uf>>,
    pub(super) uf_journal: Vec<String>,
    pub(super) apps: Vec<App>,
    /// Arrays made from others, the equalities of arrays read so far (the Boolean that
    /// stands for each, and its sides), and every index an array was read or written at:
    /// an equality says its sides agree at each of them.
    arrs: Vec<Arr>,
    /// Memoized `(arr_id, index_node_id) -> elem_expr` for derived arrays (`Arr::Ite`/`Store`),
    /// avoiding exponential re-traversal of shared diamond `ite` chains.
    read_cache: HashMap<(u32, u32), Expr>,
    /// Memoized `(a_limbs, b_limbs) -> (q, r)` for wide schoolbook division so `(bvudiv a b)`
    /// and `(bvurem a b)` share one division circuit.
    pub(super) wide_div_cache: HashMap<(Vec<u32>, Vec<u32>), (Wide, Wide)>,
    /// Only declared arrays belong in a session's model, even when a
    /// definition or a named term refers to the same array node.
    pub(super) array_symbols: Vec<(String, crate::ArrayExpr, ArraySort)>,
    pub(super) rows: rows::Arrays,
    pub(super) wide_arrays: wide_arrays::Arrays,
    /// The bit-vectors above 512 bits made so far, and the declared ones by name.
    pub(super) wides: Vec<Wide>,
    pub(super) reals: Vec<crate::fp::exact::Rational>,
    pub(super) wide_symbols: Vec<(String, u32)>,
    array_eqs: Vec<(Expr, Val, Val)>,
    /// One semantic disequality witness per unordered pair of floating
    /// arrays and format. The same raw array may have several typed views.
    fp_pairs: HashSet<(crate::ArrayExpr, crate::ArrayExpr, FpFormat)>,
    fp_pair_journal: Vec<(crate::ArrayExpr, crate::ArrayExpr, FpFormat)>,
    indices: Vec<Expr>,
    index_set: HashSet<Expr>,
    /// Counter for symbols private to the import.
    next_private: u64,
    /// Unspecified FP encodings shared by every invocation of an operator.
    fp_choices: HashMap<(FpFormat, FpChoice), Expr>,
    /// Defined sorts (`define-sort` without parameters), and their names in order.
    sorts: HashMap<String, Sort>,
    pub(super) sort_journal: Vec<String>,
    /// Prefixes of numbered script symbols, including declarations after an array's first read.
    reserved_read_prefixes: HashSet<String>,
    /// Whether `(exit)` ran: the commands after it are not part of the script.
    pub(super) exited: bool,
    /// A solver session reads the script (see [`super::session`]): an assertion is never read
    /// as a definition, and a name declared again after its scope closed may change sort.
    session: bool,
    pub(super) out: Import,
}

#[cfg(feature = "prove")]
#[derive(Default)]
struct QueryLabels {
    bodies: HashMap<String, Rc<ParsedBody>>,
    names: Vec<String>,
    /// A shared subexpression needs expanding at most once per command.
    values: HashMap<String, Val>,
}

#[cfg(feature = "prove")]
impl Env {
    pub(super) fn begin_command(&mut self) {
        self.labels.values.clear();
    }

    /// Keep a successful query's labels, discarding temporary model terms.
    pub(super) fn finish_query(&mut self, mut mark: EnvMark) {
        mark.labels = self.labels.names.len();
        self.forget(&mark);
    }
}

impl Env {
    pub(super) fn new(session: bool) -> Self {
        Env {
            #[cfg(feature = "prove")]
            arithmetic: None,
            globals: HashMap::new(),
            journal: Vec::new(),
            funs: HashMap::new(),
            fun_journal: Vec::new(),
            #[cfg(feature = "prove")]
            labels: QueryLabels::default(),
            ufs: HashMap::new(),
            uf_journal: Vec::new(),
            apps: Vec::new(),
            arrs: Vec::new(),
            read_cache: HashMap::new(),
            wide_div_cache: HashMap::new(),
            array_symbols: Vec::new(),
            rows: rows::Arrays::default(),
            wide_arrays: wide_arrays::Arrays::default(),
            wides: Vec::new(),
            reals: Vec::new(),
            wide_symbols: Vec::new(),
            array_eqs: Vec::new(),
            fp_pairs: HashSet::new(),
            fp_pair_journal: Vec::new(),
            indices: Vec::new(),
            index_set: HashSet::new(),
            next_private: 0,
            fp_choices: HashMap::new(),
            sorts: HashMap::new(),
            sort_journal: Vec::new(),
            reserved_read_prefixes: HashSet::new(),
            exited: false,
            session,
            out: Import::default(),
        }
    }

    #[cfg(feature = "prove")]
    pub(super) fn has_declarations(&self) -> bool {
        !self.journal.is_empty()
            || !self.fun_journal.is_empty()
            || !self.uf_journal.is_empty()
            || !self.sort_journal.is_empty()
    }

    /// Reserves the read prefixes [`check`] found in a piece of the script.
    pub(super) fn reserve(&mut self, prefixes: HashSet<&str>) {
        (self.reserved_read_prefixes).extend(prefixes.into_iter().map(str::to_string));
    }

    /// Where the declarations stand: what a scope opening remembers.
    #[cfg_attr(not(feature = "prove"), allow(dead_code))]
    pub(super) fn mark(&self) -> EnvMark {
        EnvMark {
            #[cfg(feature = "prove")]
            arithmetic: self.arithmetic.as_ref().map(|t| t.mark()),
            globals: self.journal.len(),
            funs: self.fun_journal.len(),
            #[cfg(feature = "prove")]
            labels: self.labels.names.len(),
            ufs: self.uf_journal.len(),
            apps: self.apps.len(),
            arrs: self.arrs.len(),
            array_symbols: self.array_symbols.len(),
            rows: self.rows.mark(),
            wide_arrays: self.wide_arrays.mark(),
            wides: self.wides.len(),
            reals: self.reals.len(),
            wide_symbols: self.wide_symbols.len(),
            array_eqs: self.array_eqs.len(),
            fp_pairs: self.fp_pair_journal.len(),
            indices: self.indices.len(),
            sorts: self.sort_journal.len(),
            symbols: self.out.symbols.len(),
            definitions: self.out.definitions.len(),
            arrays: self.out.arrays.len(),
            memory_marks: self.out.arrays.iter().map(|(_, m)| m.mark()).collect(),
        }
    }

    /// Forgets what was declared and defined since `at`, and what it added to the import (a
    /// scope closing).
    #[cfg_attr(not(feature = "prove"), allow(dead_code))]
    pub(super) fn forget(&mut self, at: &EnvMark) {
        #[cfg(feature = "prove")]
        {
            self.labels.values.clear();
            for name in self.labels.names.drain(at.labels..) {
                self.labels.bodies.remove(&name);
            }
        }
        #[cfg(feature = "prove")]
        if let Some(mark) = at.arithmetic {
            self.arithmetic
                .as_mut()
                .expect("arithmetic logic")
                .forget(mark);
        } else {
            self.arithmetic = None;
        }
        for name in self.journal.drain(at.globals..) {
            self.globals.remove(&name);
        }
        for name in self.fun_journal.drain(at.funs..) {
            self.funs.remove(&name);
        }
        for name in self.uf_journal.drain(at.ufs..) {
            self.ufs.remove(&name);
        }
        for name in self.sort_journal.drain(at.sorts..) {
            self.sorts.remove(&name);
        }
        // An application made in the scope goes with the constraints that tied its result
        // to the others (assertions of the scope): made again, it is a new one.
        self.apps.truncate(at.apps);
        self.arrs.truncate(at.arrs);
        self.read_cache.clear();
        self.wide_div_cache.clear();
        self.array_symbols.truncate(at.array_symbols);
        self.rows.forget(&at.rows);
        self.wide_arrays.forget(at.wide_arrays);
        self.wides.truncate(at.wides);
        self.reals.truncate(at.reals);
        self.wide_symbols.truncate(at.wide_symbols);
        // So does an equality of arrays, and an index: what they said of each other was
        // asserted in the scope.
        self.array_eqs.truncate(at.array_eqs);
        for pair in self.fp_pair_journal.drain(at.fp_pairs..) {
            self.fp_pairs.remove(&pair);
        }
        for i in self.indices.drain(at.indices.min(self.indices.len())..) {
            self.index_set.remove(&i);
        }
        self.out.symbols.truncate(at.symbols);
        self.out.definitions.truncate(at.definitions);
        self.out.arrays.truncate(at.arrays);
        for ((_, mem), &m_mark) in self.out.arrays.iter_mut().zip(&at.memory_marks) {
            mem.restore(m_mark);
        }
    }
}

/// A state of an [`Env`]'s declarations ([`Env::mark`]); the default is the empty one.
#[derive(Clone, Default)]
#[cfg_attr(not(feature = "prove"), allow(dead_code))]
pub(super) struct EnvMark {
    #[cfg(feature = "prove")]
    arithmetic: Option<arithmetic::Mark>,
    globals: usize,
    funs: usize,
    #[cfg(feature = "prove")]
    labels: usize,
    ufs: usize,
    apps: usize,
    arrs: usize,
    array_symbols: usize,
    rows: rows::Mark,
    wide_arrays: (usize, usize, usize),
    wides: usize,
    reals: usize,
    wide_symbols: usize,
    array_eqs: usize,
    fp_pairs: usize,
    indices: usize,
    sorts: usize,
    symbols: usize,
    definitions: usize,
    arrays: usize,
    memory_marks: Vec<crate::memory::MemoryMark>,
}

/// An uninterpreted function: `declare-fun` with parameters.
pub(super) struct Uf {
    pub(super) params: Vec<Sort>,
    pub(super) result: Sort,
    /// In sessions, one private array stores the graph of a function on
    /// Booleans, bit-vectors and declared sorts whose tuple fits in one word.
    pub(super) table: Option<crate::ArrayExpr>,
}

/// The concatenation of fixed-width arguments is injective. Float encodings
/// need different treatment because SMT-LIB identifies all NaNs.
fn table_sort(params: &[Sort], result: Sort) -> Option<(Width, Width)> {
    let width = |s| CellSort::of(s).map(CellSort::width);
    let bits = params
        .iter()
        .try_fold(0u16, |n, &s| n.checked_add(width(s)?.bits()))?;
    Some((Width::new(bits).ok()?, width(result)?))
}

#[derive(Clone, Copy, Hash, PartialEq, Eq)]
enum FpChoice {
    MixedZero { min: bool, negative_first: bool },
    NanBits,
    RealNan,
    RealInf { negative: bool },
}

/// Identity used for congruence, including SMT-LIB's unspecified conversions.
#[derive(PartialEq, Eq)]
pub(super) enum AppFunction {
    Declared(String),
    FpToInt(FpFormat, FpOp),
}

/// An application of an uninterpreted function: the symbol that stands for its result.
pub(super) struct App {
    pub(super) function: AppFunction,
    pub(super) args: Vec<Val>,
    pub(super) result: Val,
}

/// The reading of one piece of a script (a command, or a function's body) into [`Env`].
pub(super) struct State<'a, 's> {
    pub(super) cx: &'a mut Context,
    pub(super) env: &'a mut Env,
    /// During get-value, numeric conditionals can use the current
    /// assignment without introducing a fresh variable or a new solve.
    #[cfg(feature = "prove")]
    pub(super) model: Option<&'a crate::solve::Solver>,
    #[cfg(feature = "prove")]
    pub(super) query_rows: Option<&'a std::cell::OnceCell<query_index::Rows>>,
    /// How many function bodies are being expanded, one in another.
    expanding: u32,
    /// Closed annotations have already introduced their names.
    replaying: bool,
    /// `let` bindings.
    scope: Scope<'s>,
    /// How many times the term being read is read: the product of the domains of the
    /// quantifiers around it that are expanded.
    readings: u64,
}

/// The most bits of bound variables a quantifier is expanded over (one reading of its body
/// for each value); quantifiers one in another, twice that in all.
const QUANTIFIED_BITS: u32 = 12;

/// A `define-fun` with parameters: its body is parsed once and reused at each application.
struct Fun {
    params: Vec<(String, Sort)>,
    result: Sort,
    body: ParsedBody,
}

/// The most function bodies expanded one in another (a body cannot name its own function, so
/// deeper is a script error or a very long chain of definitions).
const MAX_EXPANSION: u32 = 64;

impl<'a, 's> State<'a, 's> {
    pub(super) fn new(cx: &'a mut Context, env: &'a mut Env) -> Self {
        State {
            cx,
            env,
            #[cfg(feature = "prove")]
            model: None,
            #[cfg(feature = "prove")]
            query_rows: None,
            expanding: 0,
            replaying: false,
            scope: Scope::default(),
            readings: 1,
        }
    }

    pub(super) fn command(&mut self, sx: &Sx<'s>, id: u32) -> Result<(), Error> {
        let Some(k) = sx.list(id) else {
            return Err(sx.err(id, "expected a command"));
        };
        let Some((&head, args)) = k.split_first() else {
            return Err(sx.err(id, "empty command"));
        };
        match sx.sym(head) {
            Some(
                "set-logic" | "set-info" | "set-option" | "check-sat" | "get-model" | "get-value"
                | "echo",
            ) => Ok(()),
            Some("exit") if args.is_empty() => {
                self.env.exited = true;
                Ok(())
            }
            Some("declare-const") if args.len() == 2 => self.declare(sx, args[0], args[1]),
            Some("declare-fun") if args.len() == 3 => {
                let Some(params) = sx.list(args[1]) else {
                    return Err(sx.err(args[1], "expected a list of sorts"));
                };
                if params.is_empty() {
                    return self.declare(sx, args[0], args[2]);
                }
                #[cfg(feature = "prove")]
                if self
                    .env
                    .arithmetic
                    .as_ref()
                    .is_some_and(|t| !t.with_functions())
                {
                    return Err(Error::Unsupported(
                        "uninterpreted functions in arithmetic logic".into(),
                    ));
                }
                // A function is a table in a session when its arguments can
                // be packed without loss. Otherwise use pairwise congruence.
                let name = sx.name(args[0])?;
                if self.taken(name) {
                    return Err(sx.err(args[0], "already declared"));
                }
                let argument = |sort: Sort, at: u32| {
                    #[cfg(feature = "prove")]
                    if let Some(theory) = &self.env.arithmetic {
                        return if matches!(sort, Sort::Bool | Sort::Free(_))
                            || theory.numeric_sort(sort)
                            || (sort == Sort::IntArray && theory.has_arrays())
                        {
                            Ok(sort)
                        } else {
                            Err(sx.err(at, "unexpected function sort in arithmetic logic"))
                        };
                    }
                    match sort {
                        Sort::Bool | Sort::Bv(_) | Sort::Fp(_) | Sort::Free(_) => Ok(sort),
                        Sort::Rows(_) | Sort::Array(_) | Sort::Wide(_) | Sort::WideArray(_)
                            if self.env.session =>
                        {
                            Ok(sort)
                        }
                        _ => Err(Error::Unsupported(
                            sx.err(at, "unsupported function argument or result sort")
                                .to_string(),
                        )),
                    }
                };
                let mut sorts = Vec::with_capacity(params.len());
                for &p in params {
                    sorts.push(argument(self.sort(sx, p)?, p)?);
                }
                let result = argument(self.sort(sx, args[2])?, args[2])?;
                #[cfg(feature = "prove")]
                let use_table = self.env.session && self.env.arithmetic.is_none();
                #[cfg(not(feature = "prove"))]
                let use_table = self.env.session;
                let table = if use_table && let Some((index, elem)) = table_sort(&sorts, result) {
                    // A private key cannot collide even with a later user declaration.
                    let key = self.private_key();
                    Some(self.cx.array_symbol(key, index, elem)?)
                } else {
                    None
                };
                let uf = Uf {
                    params: sorts,
                    result,
                    table,
                };
                self.env.ufs.insert(name.to_string(), Rc::new(uf));
                self.env.uf_journal.push(name.to_string());
                Ok(())
            }
            Some("declare-sort") if (1..=2).contains(&args.len()) => {
                // An uninterpreted sort: all that matters of it is which of its values are
                // equal, and a formula without quantifiers never tells more values apart
                // than it has terms. 64-bit vectors have more than enough.
                let name = sx.name(args[0])?;
                if args.get(1).is_some_and(|&n| sx.numeral(n) != Ok(0)) {
                    return Err(Error::Unsupported("declare-sort with parameters".into()));
                }
                if self.env.sorts.contains_key(name) || sx.sort(args[0], &HashMap::new()).is_ok() {
                    return Err(sx.err(args[0], "already a sort"));
                }
                let id = self.env.sort_journal.len() as u32;
                self.env.sorts.insert(name.to_string(), Sort::Free(id));
                self.env.sort_journal.push(name.to_string());
                Ok(())
            }
            Some("define-sort") if args.len() == 3 => {
                let name = sx.name(args[0])?;
                if sx.list(args[1]).is_none_or(|p| !p.is_empty()) {
                    return Err(Error::Unsupported("define-sort with parameters".into()));
                }
                if self.env.sorts.contains_key(name) || sx.sort(args[0], &HashMap::new()).is_ok() {
                    return Err(sx.err(args[0], "already a sort"));
                }
                let sort = self.sort(sx, args[2])?;
                self.env.sorts.insert(name.to_string(), sort);
                self.env.sort_journal.push(name.to_string());
                Ok(())
            }
            Some("define-fun")
                if args.len() == 4 && sx.list(args[1]).is_some_and(|p| !p.is_empty()) =>
            {
                let name = sx.name(args[0])?;
                if self.taken(name) {
                    return Err(sx.err(args[0], "already declared"));
                }
                let mut params = Vec::new();
                for &p in sx.list(args[1]).unwrap_or_default() {
                    match sx.list(p) {
                        Some(&[n, sort]) => {
                            params.push((sx.name(n)?.to_string(), self.sort(sx, sort)?));
                        }
                        _ => return Err(sx.err(p, "expected (name sort)")),
                    }
                }
                if sx.text(args[3]).contains(":named") {
                    self.function_labels(sx, args[1], args[3])?;
                    if self.taken(name) {
                        return Err(sx.err(args[0], "already declared"));
                    }
                }
                let fun = Fun {
                    params,
                    result: self.sort(sx, args[2])?,
                    body: ParsedBody::parse(sx.text(args[3]).to_string())?,
                };
                self.env.funs.insert(name.to_string(), Rc::new(fun));
                self.env.fun_journal.push(name.to_string());
                Ok(())
            }
            Some(c @ ("define-fun" | "define-const"))
                if args.len() == if c == "define-fun" { 4 } else { 3 } =>
            {
                // `define-const name sort term` is `define-fun name () sort term`.
                let (sort_at, term_at) = if c == "define-fun" {
                    if sx.list(args[1]).is_none() {
                        return Err(sx.err(args[1], "expected a parameter list"));
                    }
                    (args[2], args[3])
                } else {
                    (args[1], args[2])
                };
                let args = [args[0], sort_at, sort_at, term_at];
                let name = sx.name(args[0])?;
                let sort = self.sort(sx, args[2])?;
                let v = self.term(sx, args[3])?;
                self.check_sort(sx, args[3], v, sort)?;
                #[cfg(feature = "prove")]
                let v = self.promote_parameter(v, sort)?;
                self.bind_global(sx, args[0], name, v)?;
                if let Some(e) = v.expr() {
                    self.env.out.definitions.push((name.to_string(), e));
                }
                Ok(())
            }
            Some("assert") if args.len() == 1 => {
                if !self.env.session && self.float_bits(sx, args[0])? {
                    return Ok(());
                }
                #[cfg(feature = "prove")]
                let mark = self.env.arithmetic.as_deref().map(arithmetic::Theory::mark);
                let e = self.assertion(sx, args[0], true)?;
                #[cfg(feature = "prove")]
                if let (Some(t), Some(m)) = (&mut self.env.arithmetic, mark) {
                    t.finish_assertion(m);
                }
                self.env.out.assertions.push(e);
                Ok(())
            }
            Some(c) => Err(Error::Unsupported(format!(
                "the command {c} (or its arity)"
            ))),
            None => Err(sx.err(head, "expected a command name")),
        }
    }

    /// An asserted term, or its negation's operand (`positive` false). A quantifier that
    /// only asks for a witness here (`exists` asserted, `forall` denied) binds its
    /// variables to new symbols, whatever their sorts' sizes — including through top-level
    /// `not`, `and` (positive), `or`/`=>` (negative), and `let` bindings.
    fn assertion(&mut self, sx: &Sx<'s>, id: u32, positive: bool) -> Result<Expr, Error> {
        if let Some(&[head, ref args @ ..]) = sx.list(id) {
            #[cfg(feature = "prove")]
            if let (Some(op @ ("<" | "<=" | ">" | ">=")), &[lhs, rhs]) = (sx.sym(head), args)
                && let Some(bound) = self.flat_bound(sx, op, lhs, rhs)
            {
                return bound;
            }
            match (sx.sym(head), args) {
                (Some("not"), &[t]) => {
                    let e = self.assertion(sx, t, !positive)?;
                    return self.cx.un(UnOp::Not, e);
                }
                (Some(op @ ("and" | "or")), args)
                    if (op == "and") == positive && !args.is_empty() =>
                {
                    let args = sx.operands(op, args, 1)?;
                    let bin = if positive { BinOp::And } else { BinOp::Or };
                    let mut acc = self.assertion(sx, args[0], positive)?;
                    for &a in &args[1..] {
                        let e = self.assertion(sx, a, positive)?;
                        acc = self.cx.bin(bin, acc, e)?;
                    }
                    return Ok(acc);
                }
                (Some("=>"), args) if !positive && args.len() >= 2 => {
                    // `(=> a b c)` = `a => (b => c)` = `!a | !b | c`; under negation, premises are
                    // positive and conclusion is negative.
                    // Read premises before the conclusion so it can refer
                    // to inline definitions introduced by a premise.
                    let mut premises = Vec::with_capacity(args.len() - 1);
                    for &a in &args[..args.len() - 1] {
                        premises.push(self.assertion(sx, a, true)?);
                    }
                    let mut acc = self.assertion(sx, *args.last().unwrap(), false)?;
                    for p in premises.into_iter().rev() {
                        let np = self.cx.un(UnOp::Not, p)?;
                        acc = self.cx.bin(BinOp::Or, np, acc)?;
                    }
                    return Ok(acc);
                }
                (Some("let"), _) => {
                    let outer = self.scope.len();
                    let r = self
                        .let_chain(sx, id)
                        .and_then(|body| self.assertion(sx, body, positive));
                    self.scope.truncate(outer);
                    return r;
                }
                (Some(q @ ("exists" | "forall")), &[bindings, body])
                    if (q == "exists") == positive =>
                {
                    let outer = self.scope.len();
                    let bound = self.bound(sx, bindings)?;
                    for (name, bsort) in bound {
                        let val = match bsort {
                            BoundSort::Free(id) => Val::Free(self.private_symbol(Width::W64)?, id),
                            BoundSort::Bool => Val::Bool(self.private_symbol(Width::W1)?),
                            BoundSort::Bv(w) => Val::Bv(self.private_symbol(w)?),
                            BoundSort::Fp(f) => Val::Fp(self.private_symbol(f.width())?, f),
                            BoundSort::Rm => {
                                let w3 = Width::new(3).unwrap_or(Width::W1);
                                let e = self.private_symbol(w3)?;
                                let five = self.cx.constant(&BitVec::wrapping_from_u64(w3, 5))?;
                                let in_range = self.cx.cmp(CmpOpExt::Ult, e, five)?;
                                self.env.out.assertions.push(in_range);
                                Val::RmVar(e)
                            }
                        };
                        self.scope.bind(name, val);
                    }
                    let r = self.assertion(sx, body, positive);
                    self.scope.truncate(outer);
                    return r;
                }
                _ => {}
            }
        }
        match self.term(sx, id)? {
            Val::Bool(e) => Ok(e),
            _ => Err(sx.err(id, "an assertion must be Boolean")),
        }
    }

    /// The variables a quantifier binds and their supported finite sorts.
    fn bound(&mut self, sx: &Sx<'s>, bindings: u32) -> Result<Vec<(&'s str, BoundSort)>, Error> {
        let Some(list) = sx.list(bindings) else {
            return Err(sx.err(bindings, "expected the bound variables"));
        };
        let mut out = Vec::with_capacity(list.len());
        for &b in list {
            let Some(&[name, sort]) = sx.list(b) else {
                return Err(sx.err(b, "expected (name sort)"));
            };
            let Some(name) = sx.sym(name) else {
                return Err(sx.err(name, "expected a name"));
            };
            let bsort = match self.sort(sx, sort)? {
                Sort::Free(id) => BoundSort::Free(id),
                Sort::Bool => BoundSort::Bool,
                Sort::Bv(w) => BoundSort::Bv(w),
                Sort::Fp(f) => BoundSort::Fp(f),
                Sort::Rm => BoundSort::Rm,
                Sort::Rows(_)
                | Sort::Array(..)
                | Sort::WideArray(_)
                | Sort::Wide(_)
                | Sort::Int
                | Sort::Real
                | Sort::IntArray => {
                    return Err(Error::Unsupported(
                        "a quantifier over arrays, integers, or bit-vectors above 512 bits".into(),
                    ));
                }
            };
            out.push((name, bsort));
        }
        Ok(out)
    }

    /// `(forall (…) t)` or `(exists (…) t)` anywhere in a term: `t` read once for every
    /// value of the variables, up to `2^QUANTIFIED_BITS` points (`RoundingMode` has 5 points).
    fn quantifier(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        forall: bool,
        args: &[u32],
    ) -> Result<Val, Error> {
        let &[bindings, body] = args else {
            return Err(sx.err(id, "expected the bound variables and a term"));
        };
        let bound = self.bound(sx, bindings)?;
        let limit = 1u64 << QUANTIFIED_BITS;
        let mut total = 1u64;
        for &(_, bsort) in &bound {
            let card = match bsort {
                BoundSort::Free(_) => {
                    return Err(Error::Unsupported(
                        "enumerating a quantified uninterpreted sort".into(),
                    ));
                }
                BoundSort::Bool => 2u64,
                BoundSort::Rm => 5u64,
                BoundSort::Bv(w) => 1u64.checked_shl(u32::from(w.bits())).unwrap_or(u64::MAX),
                BoundSort::Fp(f) => 1u64
                    .checked_shl(u32::from(f.width().bits()))
                    .unwrap_or(u64::MAX),
            };
            total = total.saturating_mul(card);
        }
        let prev_readings = self.readings;
        self.readings = self.readings.saturating_mul(total);
        if total > limit || self.readings > 1u64 << (2 * QUANTIFIED_BITS) {
            self.readings = prev_readings;
            return Err(Error::Unsupported(format!(
                "a quantifier over more than {QUANTIFIED_BITS} bits, other than an asserted \
                 exists or a denied forall"
            )));
        }
        let outer = self.scope.len();
        let mut acc = self.cx.bool(forall)?;
        for point in 0..total {
            let mut rem = point;
            for &(name, bsort) in &bound {
                let val = match bsort {
                    BoundSort::Free(_) => unreachable!("checked above"),
                    BoundSort::Rm => {
                        let idx = (rem % 5) as usize;
                        rem /= 5;
                        Val::Rm(RoundingMode::ALL[idx])
                    }
                    BoundSort::Bool => {
                        let bit = (rem & 1) != 0;
                        rem >>= 1;
                        Val::Bool(self.cx.bool(bit)?)
                    }
                    BoundSort::Bv(w) => {
                        let bits = u32::from(w.bits());
                        let v = self.cx.constant(&BitVec::wrapping_from_u64(w, rem))?;
                        rem >>= bits;
                        Val::Bv(v)
                    }
                    BoundSort::Fp(f) => {
                        let w = f.width();
                        let bits = u32::from(w.bits());
                        let v = self.cx.constant(&BitVec::wrapping_from_u64(w, rem))?;
                        rem >>= bits;
                        Val::Fp(v, f)
                    }
                };
                self.scope.bind(name, val);
            }
            let replaying = self.replaying;
            self.replaying |= point > 0;
            let r = self.term(sx, body);
            self.replaying = replaying;
            self.scope.truncate(outer);
            let Val::Bool(e) = r? else {
                self.readings = prev_readings;
                return Err(sx.err(body, "a quantified term must be Boolean"));
            };
            acc = self
                .cx
                .bin(if forall { BinOp::And } else { BinOp::Or }, acc, e)?;
        }
        self.readings = prev_readings;
        Ok(Val::Bool(acc))
    }

    fn bind_global(&mut self, sx: &Sx<'s>, id: u32, name: &str, v: Val) -> Result<(), Error> {
        if self.taken(name) {
            return Err(sx.err(id, "already declared"));
        }
        self.env.globals.insert(name.to_string(), (v, false));
        self.env.journal.push(name.to_string());
        Ok(())
    }

    /// Whether `name` is declared or defined (as a constant or a function).
    fn taken(&self, name: &str) -> bool {
        #[cfg(feature = "prove")]
        if self.env.labels.bodies.contains_key(name) {
            return true;
        }
        #[cfg(feature = "prove")]
        if self
            .env
            .arithmetic
            .as_ref()
            .is_some_and(|t| t.reserved_value(name))
        {
            return true;
        }
        self.env.globals.contains_key(name)
            || self.env.funs.contains_key(name)
            || self.env.ufs.contains_key(name)
    }

    /// The sort written at `id`, a defined one included.
    fn sort(&self, sx: &Sx<'s>, id: u32) -> Result<Sort, Error> {
        match sx.sort(id, &self.env.sorts)? {
            Sort::IntArray => {
                #[cfg(feature = "prove")]
                if self.env.arithmetic.as_ref().is_some_and(|t| t.has_arrays()) {
                    return Ok(Sort::IntArray);
                }
                Err(Error::Unsupported(
                    "integer arrays require a QF_ALIA or QF_AUFLIA session".into(),
                ))
            }
            // (An import lists each declared name with one expression.)
            Sort::Wide(_) | Sort::WideArray(_) if !self.env.session => {
                Err(sx.err(id, "bit-vector widths must be 1..=512"))
            }
            sort => Ok(sort),
        }
    }

    /// `(f a…)` is a read at the concatenated arguments when the function
    /// has a table. The array solver enforces congruence on demand. Plain
    /// imports and the remaining sorts use one symbol per distinct application
    /// and explicit congruence for pairs of applications.
    fn apply_uf(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        function: AppFunction,
        uf: &Uf,
        args: &[(u32, Val)],
    ) -> Result<Val, Error> {
        if uf.params.len() != args.len() {
            return Err(sx.err(id, "wrong number of operands"));
        }
        for (&sort, &(a, v)) in uf.params.iter().zip(args) {
            self.check_sort(sx, a, v, sort)?;
        }
        #[cfg(feature = "prove")]
        if self.env.arithmetic.is_some()
            && let AppFunction::Declared(name) = &function
        {
            return self.numeric_application(name, uf, args);
        }
        if let Some(table) = uf.table {
            let word =
                |&(at, v): &(u32, Val)| v.expr().ok_or_else(|| sx.err(at, "expected a scalar"));
            let mut index = word(&args[0])?;
            for arg in &args[1..] {
                index = self.cx.concat(index, word(arg)?)?;
            }
            let read = self.cx.array_select(table, index)?;
            return Ok(CellSort::of(uf.result)
                .expect("checked table sort")
                .value(read));
        }
        let vals: Vec<Val> = args.iter().map(|&(_, v)| v).collect();
        // A wide literal or expression can be assembled repeatedly.
        // Its journal position is local to each assembly, while equal
        // limb expressions identify exactly the same word.
        let identical = |(&a, &b): (&Val, &Val)| {
            a == b
                || match (a, b) {
                    (Val::Wide(i), Val::Wide(j)) => {
                        let x = &self.env.wides[i as usize];
                        let y = &self.env.wides[j as usize];
                        x.bits == y.bits && x.limbs == y.limbs
                    }
                    (Val::WideArray(i, s), Val::WideArray(j, t)) => {
                        let terms = &self.env.wide_arrays.terms;
                        s == t && terms[i as usize] == terms[j as usize]
                    }
                    _ => false,
                }
        };
        #[cfg(feature = "prove")]
        if self.model.is_some()
            && let Some(index) = self.query_rows
            && let AppFunction::Declared(name) = &function
        {
            let rows = index
                .get_or_init(|| query_index::Rows::build(self.cx, self.env))
                .candidates(self.cx, self.env, name, &vals);
            for &k in rows {
                let app = &self.env.apps[k];
                if app.args.len() == vals.len() && app.args.iter().zip(&vals).all(identical) {
                    return Ok(app.result);
                }
            }
            return self.query_result(&function, uf.result, &vals, rows.iter().copied());
        }
        if let Some(app) = self.env.apps.iter().find(|app| {
            app.function == function
                && app.args.len() == vals.len()
                && app.args.iter().zip(&vals).all(identical)
        }) {
            return Ok(app.result);
        }
        #[cfg(feature = "prove")]
        if self.model.is_some() {
            // Read the current interpretation, including the private function
            // for unspecified FP conversions. Adding a congruence constraint
            // here can trigger a new solve and invalidate earlier answers.
            return self.query_result(&function, uf.result, &vals, 0..self.env.apps.len());
        }
        let mut result = self.function_result(uf.result, false)?;
        for k in 0..self.env.apps.len() {
            if self.env.apps[k].function != function {
                continue;
            }
            let (other_args, other) = (&self.env.apps[k].args, self.env.apps[k].result);
            // Skip congruence whenever base `Facts` already prove some argument pair cannot match.
            let mut provably_disjoint = false;
            for (&x, &y) in vals.iter().zip(other_args) {
                if x == y {
                    continue;
                }
                match (x, y) {
                    (Val::Bv(a) | Val::Bool(a), Val::Bv(b) | Val::Bool(b)) => {
                        if let (Some(a), Some(b)) =
                            (self.cx.const_val(a.index()), self.cx.const_val(b.index()))
                        {
                            if a != b {
                                provably_disjoint = true;
                                break;
                            }
                            continue;
                        }
                        if let (Ok(fa), Ok(fb)) = (self.cx.facts(a), self.cx.facts(b))
                            && crate::facts::decide_cmp(crate::ops::CmpOp::Eq, &fa, &fb)
                                == Some(false)
                        {
                            provably_disjoint = true;
                            break;
                        }
                    }
                    (Val::Wide(i), Val::Wide(j)) => {
                        let a = &self.env.wides[i as usize];
                        let b = &self.env.wides[j as usize];
                        if a.limbs.iter().zip(&b.limbs).any(|(x, y)| {
                            x != y
                                && self
                                    .cx
                                    .const_val(x.index())
                                    .zip(self.cx.const_val(y.index()))
                                    .is_some_and(|(x, y)| x != y)
                        }) {
                            provably_disjoint = true;
                            break;
                        }
                    }
                    (Val::Fp(a, f), Val::Fp(b, _)) => {
                        if let (Ok(fa), Ok(fb)) = (self.cx.facts(a), self.cx.facts(b))
                            && crate::facts::decide_cmp(crate::ops::CmpOp::Eq, &fa, &fb)
                                == Some(false)
                            && !(crate::facts::fp_may_be(f, &fa).0
                                && crate::facts::fp_may_be(f, &fb).0)
                        {
                            provably_disjoint = true;
                            break;
                        }
                    }
                    _ => {}
                }
            }
            if provably_disjoint {
                continue;
            }
            let same = self.same_arguments(&vals, k)?;
            // A matching row already supplies the exact array. Selecting
            // it avoids an extensional equality (and its witness) per
            // output limb. Equal earlier rows agree by congruence, so
            // any match suffices. Without a match, the original private
            // array remains unconstrained as required by the semantics.
            if matches!(
                uf.result,
                Sort::Rows(_) | Sort::Array(_) | Sort::WideArray(_)
            ) {
                result = self.function_select(same, other, result)?;
                continue;
            }
            let equal = self.same_value(result, other)?;
            let differ = self.cx.un(UnOp::Not, same)?;
            let constraint = self.cx.bin(BinOp::Or, differ, equal)?;
            self.env.out.assertions.push(constraint);
        }
        self.env.apps.push(App {
            function,
            args: vals,
            result,
        });
        Ok(result)
    }

    #[cfg(feature = "prove")]
    fn query_result(
        &mut self,
        function: &AppFunction,
        result: Sort,
        vals: &[Val],
        rows: impl DoubleEndedIterator<Item = usize>,
    ) -> Result<Val, Error> {
        let mut answer = self.function_result(result, true)?;
        for k in rows.rev() {
            if &self.env.apps[k].function == function {
                let same = self.same_arguments(vals, k)?;
                let value = self.env.apps[k].result;
                answer = self.function_select(same, value, answer)?;
            }
        }
        Ok(answer)
    }

    // A ground application can return any value of its declared sort.
    // Allocate private symbols for its bits or array. A fresh query uses
    // the same shape with zeros to denote the printed default.
    fn function_result(&mut self, sort: Sort, zero: bool) -> Result<Val, Error> {
        let word = |this: &mut Self, w| {
            if zero {
                this.cx.zero(w)
            } else {
                this.private_symbol(w)
            }
        };
        match sort {
            Sort::Rows(shape) => {
                if zero {
                    let row = self.empty_row(shape.row)?;
                    self.constant_rows(shape, Val::ArrNode(row, shape.row))
                } else {
                    Ok(self.env.rows.symbol(shape, None))
                }
            }
            Sort::WideArray(shape) => self.private_wide_array(shape, zero),
            Sort::Array(shape) => {
                let (index, elem) = (shape.index.width(), shape.element.width());
                let array = if zero {
                    let default = self.cx.zero(elem)?;
                    self.cx.array_const(index, default)?
                } else {
                    self.cx.fresh_array_symbol(index, elem)?
                };
                Ok(Val::ArrNode(array, shape))
            }
            Sort::Wide(bits) => {
                let mut limbs = Vec::new();
                for low in (0..bits).step_by(wide::LIMB as usize) {
                    let width = Width::new((bits - low).min(wide::LIMB) as u16)?;
                    limbs.push(word(self, width)?);
                }
                self.wide_val(Wide { bits, limbs })
            }
            Sort::Fp(f) => Ok(Val::Fp(word(self, f.width())?, f)),
            _ => {
                let cell = CellSort::of(sort).expect("checked function sort");
                Ok(cell.value(word(self, cell.width())?))
            }
        }
    }

    fn function_select(&mut self, guard: Expr, yes: Val, no: Val) -> Result<Val, Error> {
        if let Some(value) = self.cx.as_const(guard)? {
            return Ok(if value.is_zero() { no } else { yes });
        }
        match (yes, no) {
            (Val::Rows(a, shape), Val::Rows(b, _)) => Ok(self.env.rows.ite(shape, guard, a, b)),
            (Val::WideArray(a, shape), Val::WideArray(b, _)) => {
                self.choose_wide_array(guard, a, b, shape)
            }
            (Val::ArrNode(a, shape), Val::ArrNode(b, _)) => {
                Ok(Val::ArrNode(self.cx.array_ite(guard, a, b)?, shape))
            }
            (Val::Wide(a), Val::Wide(b)) => {
                let a = self.env.wides[a as usize].clone();
                let b = self.env.wides[b as usize].clone();
                let value = self.wide_ite(guard, &a, &b)?;
                self.wide_val(value)
            }
            _ => {
                let x = yes.expr().expect("scalar function result");
                let y = no.expr().expect("scalar function result");
                let value = self.cx.select(guard, x, y)?;
                Ok(match yes {
                    Val::Bool(_) => Val::Bool(value),
                    Val::Fp(_, f) => Val::Fp(value, f),
                    Val::Free(_, id) => Val::Free(value, id),
                    _ => Val::Bv(value),
                })
            }
        }
    }

    // Two applications with equal arguments necessarily denote the
    // same array. Preserve that cheap sufficient condition explicitly
    // when comparing two results, so a disequality can contradict a
    // scalar assertion without first finding an extensional witness.
    fn with_array_congruence(&mut self, args: &[(u32, Val)], equal: Expr) -> Result<Expr, Error> {
        let [(_, a), (_, b)] = args else {
            return Ok(equal);
        };
        let apps = &self.env.apps;
        let Some(last) = apps.last() else {
            return Ok(equal);
        };
        let other = if last.result == *a {
            b
        } else if last.result == *b {
            a
        } else {
            return Ok(equal);
        };
        let Some(k) = apps
            .iter()
            .rposition(|app| app.result == *other && app.function == last.function)
        else {
            return Ok(equal);
        };
        let same = self.same_arguments(&last.args.clone(), k)?;
        self.cx.or(same, equal)
    }

    fn same_arguments(&mut self, vals: &[Val], k: usize) -> Result<Expr, Error> {
        let mut same = self.cx.bool(true)?;
        for (i, &x) in vals.iter().enumerate() {
            let eq = self.same_value(x, self.env.apps[k].args[i])?;
            same = self.cx.bin(BinOp::And, same, eq)?;
        }
        Ok(same)
    }

    /// Whether two values of one sort are equal, as SMT-LIB's `=` has it: a float's
    /// NaNs are one value.
    fn same_value(&mut self, x: Val, y: Val) -> Result<Expr, Error> {
        match (x, y) {
            (Val::Rows(a, shape), Val::Rows(b, _)) => self.equal_rows(shape, a, b),
            (Val::WideArray(a, _), Val::WideArray(b, _)) => self.equal_wide_arrays(a, b),
            (Val::ArrNode(..), Val::ArrNode(..)) => self.array_equal(x, y),
            (Val::Wide(a), Val::Wide(b)) => {
                let a = self.env.wides[a as usize].clone();
                let b = self.env.wides[b as usize].clone();
                self.wide_eq(&a, &b)
            }
            (Val::Fp(a, f), Val::Fp(b, _)) => {
                let bits = self.cx.cmp(CmpOpExt::Eq, a, b)?;
                let (na, nb) = (
                    self.cx.fp_test(f, FpTest::Nan, a)?,
                    self.cx.fp_test(f, FpTest::Nan, b)?,
                );
                let nans = self.cx.bin(BinOp::And, na, nb)?;
                self.cx.bin(BinOp::Or, bits, nans)
            }
            _ => match (x.expr(), y.expr()) {
                (Some(a), Some(b)) => self.cx.cmp(CmpOpExt::Eq, a, b),
                _ => Err(Error::Unsupported("equality of values without bits".into())),
            },
        }
    }

    /// The lexer never includes a vertical bar in a script symbol. Also skip keys already
    /// allocated by another import or by a caller sharing the context.
    fn private_key(&mut self) -> SymbolKey {
        loop {
            let n = self.env.next_private;
            self.env.next_private += 1;
            let key = SymbolKey::from(format!("smt|{n}").as_str());
            if self.cx.find_symbol(&key).is_none() && !self.cx.arr_symbols.index.contains_key(&key)
            {
                return key;
            }
        }
    }

    fn private_symbol(&mut self, w: Width) -> Result<Expr, Error> {
        let key = self.private_key();
        self.cx.symbol(key, w)
    }

    fn fp_choice(&mut self, f: FpFormat, choice: FpChoice, w: Width) -> Result<Expr, Error> {
        if let Some(&symbol) = self.env.fp_choices.get(&(f, choice)) {
            return Ok(symbol);
        }
        let symbol = self.private_symbol(w)?;
        self.env.fp_choices.insert((f, choice), symbol);
        Ok(symbol)
    }

    /// The context retains symbols after pop, so redeclarations at another sort need a new key.
    fn symbol_of(&mut self, name: &str, w: Width) -> Result<Expr, Error> {
        match self.cx.symbol(key_of(name), w) {
            Err(Error::SymbolWidthConflict { .. }) if self.env.session => self.private_symbol(w),
            r => r,
        }
    }

    fn array_symbol_of(
        &mut self,
        name: &str,
        index: Width,
        elem: Width,
    ) -> Result<crate::ArrayExpr, Error> {
        match self.cx.array_symbol(key_of(name), index, elem) {
            Err(Error::Unsupported(_)) if self.env.session => {
                let key = self.private_key();
                self.cx.array_symbol(key, index, elem)
            }
            r => r,
        }
    }

    /// `(f a…)` of a defined function: its body with the parameters bound, read in the
    /// function's own scope (the caller's `let`s are not visible in it).
    fn expand(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        op: &str,
        args: &[(u32, Val)],
    ) -> Result<Val, Error> {
        if let Some(uf) = self.env.ufs.get(op).cloned() {
            return self.apply_uf(sx, id, AppFunction::Declared(op.to_owned()), &uf, args);
        }
        let Some(fun) = self.env.funs.get(op).cloned() else {
            return Err(Error::Unsupported(format!("the operator {op}")));
        };
        if fun.params.len() != args.len() {
            return Err(sx.err(id, "wrong number of operands"));
        }
        for (&(_, sort), &(a, v)) in fun.params.iter().zip(args) {
            self.check_sort(sx, a, v, sort)?;
        }
        if self.expanding >= MAX_EXPANSION {
            return Err(sx.err(id, "function definitions nested too deeply"));
        }
        let body = fun.body.as_sx();
        let root = fun.body.root;
        // The body is its own pre-parsed form: read in a state of its own, the parameters its scope.
        let mut inner = State {
            cx: &mut *self.cx,
            env: &mut *self.env,
            #[cfg(feature = "prove")]
            model: self.model,
            #[cfg(feature = "prove")]
            query_rows: self.query_rows,
            expanding: self.expanding + 1,
            replaying: true,
            scope: Scope::default(),
            readings: self.readings,
        };
        for ((name, _sort), &(_, v)) in fun.params.iter().zip(args) {
            #[cfg(feature = "prove")]
            let v = inner.promote_parameter(v, *_sort)?;
            inner.scope.bind(name, v);
        }
        let v = inner.term(&body, root)?;
        inner.check_sort(&body, root, v, fun.result)?;
        #[cfg(feature = "prove")]
        let v = inner.promote_parameter(v, fun.result)?;
        Ok(v)
    }

    fn declare(&mut self, sx: &Sx<'s>, name_id: u32, sort_id: u32) -> Result<(), Error> {
        let name = sx.name(name_id)?;
        let sort = self.sort(sx, sort_id)?;
        #[cfg(feature = "prove")]
        if let Some(theory) = &self.env.arithmetic
            && sort != Sort::Bool
        {
            if sort == Sort::IntArray && theory.has_arrays() {
                if self.taken(name) {
                    return Err(sx.err(name_id, "already declared"));
                }
                let v = self
                    .env
                    .arithmetic
                    .as_mut()
                    .expect("arithmetic")
                    .array_variable(Some(name.to_string()))?;
                return self.bind_global(sx, name_id, name, v);
            }
            if !theory.numeric_sort(sort)
                && !(matches!(sort, Sort::Free(_)) && theory.with_functions())
            {
                return Err(Error::Unsupported(
                    "unexpected variable sort in arithmetic logic".into(),
                ));
            }
            if self.taken(name) {
                return Err(sx.err(name_id, "already declared"));
            }
            let v = self
                .env
                .arithmetic
                .as_mut()
                .expect("arithmetic logic")
                .variable(name, sort)?;
            let v = match (sort, v) {
                (Sort::Free(sort), Val::Arithmetic(i)) => Val::Abstract(i, sort),
                _ => v,
            };
            return self.bind_global(sx, name_id, name, v);
        }
        if let Sort::Rows(shape) = sort {
            if !self.env.session {
                return Err(Error::Unsupported(
                    "arrays of arrays require a solver session".into(),
                ));
            }
            let v = self.env.rows.symbol(shape, Some(name));
            return self.bind_global(sx, name_id, name, v);
        }
        if let Sort::WideArray(shape) = sort {
            let v = self.declare_wide_array(name, shape)?;
            return self.bind_global(sx, name_id, name, v);
        }
        if let Sort::Array(shape) = sort {
            let (i, e) = (shape.index.width(), shape.element.width());
            if self.env.session {
                let a = self.array_symbol_of(name, i, e)?;
                self.bind_global(sx, name_id, name, Val::ArrNode(a, shape))?;
                self.env.array_symbols.push((name.to_string(), a, shape));
                return Ok(());
            }
            // Read symbols must not capture any script name, even one declared later.
            // Keep the usual readable prefix unless its numbered reads could collide.
            let mut read_name = name.to_string();
            let mut suffix = 0;
            while self.env.reserved_read_prefixes.contains(read_name.as_str()) {
                read_name = format!("{name}.reads{suffix}");
                suffix += 1;
            }
            let m = crate::memory::Memory::new(&read_name, i, e, crate::memory::Endian::Little);
            let v = Val::Array(self.env.out.arrays.len() as u32, m.initial(), shape);
            self.env.out.arrays.push((name.to_string(), m));
            return self.bind_global(sx, name_id, name, v);
        }
        if sort == Sort::Real {
            return Err(Error::Unsupported(
                "Real variables require a real arithmetic logic".into(),
            ));
        }
        if sort == Sort::Int {
            // An integer of any size: no bit-vector bounds it.
            return Err(Error::Unsupported(
                sx.err(
                    sort_id,
                    "a variable of sort Int (integers are read where a bit-vector bounds them)",
                )
                .to_string(),
            ));
        }
        if let Sort::Wide(bits) = sort {
            // A symbol for each limb, low first.
            let mut limbs = Vec::new();
            for k in 0..bits.div_ceil(wide::LIMB) {
                let w = Width::new(wide::LIMB.min(bits - k * wide::LIMB) as u16)
                    .map_err(|e| sx.err(sort_id, &e.to_string()))?;
                limbs.push(self.private_symbol(w)?);
            }
            self.env.wides.push(Wide { limbs, bits });
            let at = self.env.wides.len() as u32 - 1;
            self.env.wide_symbols.push((name.to_string(), at));
            return self.bind_global(sx, name_id, name, Val::Wide(at));
        }
        let w = match sort {
            Sort::Bool => Width::W1,
            Sort::Bv(w) => w,
            Sort::Free(_) => Width::W64,
            Sort::Fp(f) => f.width(),
            Sort::Rm => {
                // A rounding mode is a 3-bit number below five (see `rounded`).
                let e = self.symbol_of(name, Width::new(3).unwrap_or(Width::W1))?;
                let five = self
                    .cx
                    .constant(&BitVec::wrapping_from_u64(self.cx.width(e)?, 5))?;
                let in_range = self.cx.cmp(CmpOpExt::Ult, e, five)?;
                self.env.out.assertions.push(in_range);
                self.bind_global(sx, name_id, name, Val::RmVar(e))?;
                self.env.out.symbols.push((name.to_string(), e));
                return Ok(());
            }
            Sort::Rows(_)
            | Sort::Array(..)
            | Sort::WideArray(_)
            | Sort::Wide(_)
            | Sort::Int
            | Sort::Real
            | Sort::IntArray => {
                unreachable!("declared above")
            }
        };
        let e = self.symbol_of(name, w)?;
        let v = match sort {
            Sort::Bool => Val::Bool(e),
            Sort::Free(id) => Val::Free(e, id),
            Sort::Fp(f) => Val::Fp(e, f),
            _ => Val::Bv(e),
        };
        self.bind_global(sx, name_id, name, v)?;
        self.env.out.symbols.push((name.to_string(), e));
        Ok(())
    }

    fn check_sort(&self, sx: &Sx<'s>, id: u32, v: Val, sort: Sort) -> Result<(), Error> {
        let ok = match (v, sort) {
            (Val::Bool(_), Sort::Bool) | (Val::Rm(_) | Val::RmVar(_), Sort::Rm) => true,
            (Val::Bv(e), Sort::Bv(w)) => self.cx.width(e)? == w,
            (Val::Free(_, a), Sort::Free(b)) => a == b,
            (Val::Fp(_, f), Sort::Fp(g)) => f == g,
            (Val::Wide(_), Sort::Wide(n)) => self.wide_bits(v) == n,
            (Val::WideArray(_, actual), Sort::WideArray(expected)) => actual == expected,
            (Val::Int(_), Sort::Int)
            | (Val::Real(_) | Val::RealKey(_) | Val::Projection(..), Sort::Real) => true,
            #[cfg(feature = "prove")]
            (Val::Abstract(_, a), Sort::Free(b)) => a == b,
            #[cfg(feature = "prove")]
            (Val::IntArray(_), Sort::IntArray) => true,
            #[cfg(feature = "prove")]
            (Val::Arithmetic(i), sort) => self
                .env
                .arithmetic
                .as_ref()
                .is_some_and(|t| t.accepts(i, sort)),
            (Val::Rows(_, s), Sort::Rows(t)) => s == t,
            (v, Sort::Array(shape)) => v.array_sort() == Some(shape),
            _ => false,
        };
        if ok {
            Ok(())
        } else {
            Err(sx.err(id, "the term does not have the declared sort"))
        }
    }

    fn cell(&mut self, sx: &Sx<'s>, (at, v): (u32, Val), sort: CellSort) -> Result<Expr, Error> {
        self.check_sort(sx, at, v, sort.sort())?;
        let bits = v.expr().ok_or_else(|| sx.err(at, "expected a scalar"))?;
        self.canonical_cell(bits, sort)
    }

    // Write only one representation per value. In particular every
    // constant array and store uses the same representation for NaN.
    fn canonical_cell(&mut self, bits: Expr, sort: CellSort) -> Result<Expr, Error> {
        let CellSort::Fp(f) = sort else {
            return Ok(bits);
        };
        let nan = self.cx.fp_test(f, FpTest::Nan, bits)?;
        let canonical = self.cx.constant(&f.nan())?;
        self.cx.select(nan, canonical, bits)
    }

    /// Read through constant, conditional and updated arrays without
    /// recursing over the store chain.
    fn read(&mut self, a: Val, i: Expr) -> Result<Expr, Error> {
        enum Step {
            Read(Val),
            Cache(u32),
            Write(Expr, Expr),
            Choose(Expr),
        }
        let mut todo = Vec::new();
        let mut values = Vec::new();
        let mut current = Step::Read(a);
        loop {
            let v = match current {
                Step::Read(Val::Array(m, at, shape)) => {
                    let mem = &mut self.env.out.arrays[m as usize].1;
                    let x = mem.load(self.cx, at, i, 1)?;
                    self.canonical_cell(x, shape.element)?
                }
                Step::Read(Val::Arr(k, _)) => {
                    if let Some(&cached) = self.env.read_cache.get(&(k, i.index())) {
                        cached
                    } else {
                        todo.push(Step::Cache(k));
                        match self.env.arrs[k as usize] {
                            Arr::Const(v) => v,
                            Arr::Ite(c, x, y) => {
                                todo.push(Step::Choose(c));
                                todo.push(Step::Read(y));
                                current = Step::Read(x);
                                continue;
                            }
                            Arr::Store(x, j, v) => {
                                let here = self.cx.cmp(CmpOpExt::Eq, i, j)?;
                                match self.cx.as_const(here)? {
                                    Some(b) if !b.is_zero() => v,
                                    hit => {
                                        if hit.is_none() {
                                            todo.push(Step::Write(here, v));
                                        }
                                        current = Step::Read(x);
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                }
                Step::Read(Val::ArrNode(arr, _)) => self.cx.array_select(arr, i)?,
                Step::Read(_) => return Err(Error::Unsupported("expected an array".into())),
                Step::Write(here, v) => {
                    self.cx
                        .select(here, v, values.pop().expect("prior element"))?
                }
                Step::Choose(c) => {
                    let y = values.pop().expect("second array");
                    self.cx.select(c, values.pop().expect("first array"), y)?
                }
                Step::Cache(k) => {
                    let v = values.pop().expect("computed element");
                    self.env.read_cache.insert((k, i.index()), v);
                    v
                }
            };
            let Some(next) = todo.pop() else { return Ok(v) };
            current = next;
            values.push(v);
        }
    }

    /// Notes an index an array is read or written at: every equality of arrays of that
    /// index sort read so far says its sides agree there.
    fn note_index(&mut self, i: Expr) -> Result<(), Error> {
        if !self.env.index_set.insert(i) {
            return Ok(());
        }
        self.env.indices.push(i);
        for k in 0..self.env.array_eqs.len() {
            let (e, a, b) = self.env.array_eqs[k];
            self.agree_at(e, a, b, i)?;
        }
        Ok(())
    }

    /// Asserts that `e` (an equality of the arrays `a` and `b`) implies they agree at `i`.
    fn agree_at(&mut self, e: Expr, a: Val, b: Val, i: Expr) -> Result<(), Error> {
        if a.array_sort().map(|s| s.index.width()) != Some(self.cx.width(i)?) {
            return Ok(());
        }
        let (x, y) = (self.read(a, i)?, self.read(b, i)?);
        let same = self.cx.cmp(CmpOpExt::Eq, x, y)?;
        let not = self.cx.un(UnOp::Not, e)?;
        let constraint = self.cx.bin(BinOp::Or, not, same)?;
        self.env.out.assertions.push(constraint);
        Ok(())
    }

    /// `(= a b)` for arrays, by extensionality: a Boolean that, when false, has an index
    /// where the two differ, and when true makes them agree at every index an array is read
    /// or written at, now or later.
    fn array_equal(&mut self, a: Val, b: Val) -> Result<Expr, Error> {
        if a == b {
            return self.cx.bool(true);
        }
        if let (Val::ArrNode(aa, shape), Val::ArrNode(bb, _)) = (a, b) {
            let CellSort::Fp(f) = shape.element else {
                return self.cx.array_eq(aa, bb);
            };
            // A new comparison in get-value must not introduce a witness
            // and change the selected model. Compare its actual arrays.
            #[cfg(feature = "prove")]
            if let Some(model) = self.model {
                let mut normalized = |arr| {
                    let mut value = model
                        .array_value(self.cx, arr)?
                        .ok_or_else(|| Error::Unsupported("no array model".into()))?;
                    for bits in
                        core::iter::once(&mut value.default).chain(value.entries.values_mut())
                    {
                        if f.test(FpTest::Nan, bits)? {
                            *bits = f.nan();
                        }
                    }
                    Ok::<_, Error>(value)
                };
                let equal = normalized(aa)?.extensional_eq(&normalized(bb)?);
                return self.cx.bool(equal);
            }

            // On a two- or four-cell table a direct comparison is cheaper
            // than a second index, a witness constraint and extensionality.
            let w = shape.index.width();
            if w.bits() <= 2 {
                let mut same = self.cx.bool(true)?;
                for k in 0..1_u64 << w.bits() {
                    let i = self.cx.constant(&BitVec::wrapping_from_u64(w, k))?;
                    let x = self.cx.array_select(aa, i)?;
                    let y = self.cx.array_select(bb, i)?;
                    let e = self.same_value(Val::Fp(x, f), Val::Fp(y, f))?;
                    same = self.cx.bin(BinOp::And, same, e)?;
                }
                return Ok(same);
            }
            // Equality of raw arrays implies semantic equality. Conversely,
            // a native disequality must have an index whose values differ
            // even after identifying all NaNs. Every float model has a
            // canonical representative, so these constraints lose no model.
            let equal = self.cx.array_eq(aa, bb)?;
            if self.env.fp_pairs.contains(&(bb, aa, f)) || !self.env.fp_pairs.insert((aa, bb, f)) {
                return Ok(equal);
            }
            self.env.fp_pair_journal.push((aa, bb, f));
            let index = self.private_symbol(shape.index.width())?;
            let x = self.cx.array_select(aa, index)?;
            let y = self.cx.array_select(bb, index)?;
            let same = self.same_value(Val::Fp(x, f), Val::Fp(y, f))?;
            let differ = self.cx.un(UnOp::Not, same)?;
            let check = self.cx.bin(BinOp::Or, equal, differ)?;
            self.env.out.assertions.push(check);
            return Ok(equal);
        }
        if let Some(&(e, ..)) =
            (self.env.array_eqs.iter()).find(|&&(_, x, y)| (x == a && y == b) || (x == b && y == a))
        {
            return Ok(e);
        }
        let Some(shape) = a.array_sort() else {
            return Err(Error::Unsupported("expected an array".into()));
        };
        let e = self.private_symbol(Width::W1)?;
        let witness = self.private_symbol(shape.index.width())?;
        self.note_index(witness)?;
        let (x, y) = (self.read(a, witness)?, self.read(b, witness)?);
        let differ = self.cx.cmp(CmpOpExt::Ne, x, y)?;
        let constraint = self.cx.bin(BinOp::Or, e, differ)?;
        self.env.out.assertions.push(constraint);
        self.env.array_eqs.push((e, a, b));
        for k in 0..self.env.indices.len() {
            let i = self.env.indices[k];
            self.agree_at(e, a, b, i)?;
        }
        Ok(e)
    }

    /// Scalar import represents an array by its observed cells. Outside
    /// that set every store is inactive, so all unobserved cells of each
    /// symbol can share one value. A constant array may force this value,
    /// even through a chain of equalities or a conditional. A witness for
    /// disequality may coincide with a write, so it cannot cover this case.
    fn complete_array_equalities(&mut self) -> Result<(), Error> {
        if self.env.array_eqs.is_empty() || self.env.arrs.is_empty() {
            return Ok(());
        }
        let mut widths = Vec::new();
        let mut seen = vec![false; self.env.arrs.len()];
        let mut todo: Vec<_> = self
            .env
            .array_eqs
            .iter()
            .flat_map(|&(_, a, b)| [a, b])
            .collect();
        while let Some(array) = todo.pop() {
            let Val::Arr(k, shape) = array else { continue };
            if core::mem::replace(&mut seen[k as usize], true) {
                continue;
            }
            match self.env.arrs[k as usize] {
                Arr::Const(_) => widths.push(shape.index.width()),
                Arr::Store(base, _, _) => todo.push(base),
                Arr::Ite(_, a, b) => todo.extend([a, b]),
            }
        }
        widths.sort_unstable();
        widths.dedup();
        for width in widths {
            let mut observed = Vec::new();
            for &i in &self.env.indices {
                if self.cx.width(i)? == width {
                    observed.push(i);
                }
            }
            if let Some(size) = 1usize.checked_shl(u32::from(width.bits()))
                && size <= observed.len()
            {
                // Coverage now depends on symbolic aliases. This costs
                // at most one extra index per already observed term.
                for k in 0..size {
                    let i = self.cx.constant_u64(width, k as u64)?;
                    self.note_index(i)?;
                }
            } else {
                // A fresh index is guaranteed to exist. Use the same one
                // for every equality of this width, including transitive
                // links between two otherwise unconstrained symbols.
                let extra = self.private_symbol(width)?;
                for i in observed {
                    let apart = self.cx.cmp(CmpOpExt::Ne, extra, i)?;
                    self.env.out.assertions.push(apart);
                }
                self.note_index(extra)?;
            }
        }
        Ok(())
    }

    /// Only the rounding operation depends on the mode. Read its operands
    /// once, so a symbolic mode neither repeats declarations in annotations
    /// nor shadows names in the caller's scope.
    fn rounded(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        mode: Val,
        mut apply: impl FnMut(&mut Self, RoundingMode) -> Result<Expr, Error>,
    ) -> Result<Expr, Error> {
        match mode {
            Val::Rm(m) => apply(self, m),
            Val::RmVar(e) => {
                if let Some(bits) = self.cx.as_const(e)?
                    && let Some(n) = bits.to_u64()
                    && let Some(&m) = MODES.get(n as usize)
                {
                    return apply(self, m);
                }
                let w = self.cx.width(e)?;
                // Keep round-to-nearest, ties-to-even on the shortest path.
                let last = MODES.len() - 1;
                let mut result = apply(self, MODES[last])?;
                for &m in MODES[..last].iter().rev() {
                    let number = self.mode_number(m, w)?;
                    let is = self.cx.cmp(CmpOpExt::Eq, e, number)?;
                    let value = apply(self, m)?;
                    result = self.cx.select(is, value, result)?;
                }
                Ok(result)
            }
            _ => Err(sx.err(id, "expected a rounding mode")),
        }
    }

    /// A rounding mode as the number a variable has for it.
    pub(super) fn mode_number(&mut self, m: RoundingMode, w: Width) -> Result<Expr, Error> {
        let k = MODES.iter().position(|&x| x == m).unwrap_or(0);
        self.cx.constant(&BitVec::wrapping_from_u64(w, k as u64))
    }

    /// Evaluate the original closed term in this command's interpretation.
    /// A label can appear in both later model queries and later assertions.
    /// Only the latter should introduce symbolic applications and witnesses.
    #[cfg(feature = "prove")]
    fn read_label(&mut self, name: &str, body: &ParsedBody) -> Result<Val, Error> {
        if let Some(&v) = self.env.labels.values.get(name) {
            return Ok(v);
        }
        let sx = body.as_sx();
        if self.expanding >= MAX_EXPANSION {
            return Err(sx.err(body.root, "inline definitions nested too deeply"));
        }
        let mut state = State::new(self.cx, self.env);
        state.expanding = self.expanding + 1;
        state.model = self.model;
        state.query_rows = self.query_rows;
        state.replaying = true;
        state.readings = self.readings;
        let v = state.term(&sx, body.root)?;
        self.env.labels.values.insert(name.to_owned(), v);
        Ok(v)
    }

    /// The value of a name a term reads, marking a global as read.
    fn lookup(&mut self, name: &str) -> Option<Val> {
        if let Some(v) = self.scope.get(name) {
            return Some(v);
        }
        let (v, read) = self.env.globals.get_mut(name)?;
        *read = true;
        Some(*v)
    }

    fn bv(&self, sx: &Sx<'s>, id: u32, v: Val) -> Result<Expr, Error> {
        match v {
            Val::Bv(e) => Ok(e),
            _ => Err(sx.err(id, "expected a bit-vector")),
        }
    }

    fn boolean(&self, sx: &Sx<'s>, id: u32, v: Val) -> Result<Expr, Error> {
        match v {
            Val::Bool(e) => Ok(e),
            _ => Err(sx.err(id, "expected a Boolean")),
        }
    }

    pub(super) fn term(&mut self, sx: &Sx<'s>, id: u32) -> Result<Val, Error> {
        if !matches!(sx.list(id), Some(&[head, ..]) if sx.sym(head) == Some("let")) {
            return self.term_in_scope(sx, id);
        }
        let outer = self.scope.len();
        let r = self
            .let_chain(sx, id)
            .and_then(|body| self.term_in_scope(sx, body));
        self.scope.truncate(outer);
        r
    }

    /// Binds the `let`s of the chain starting at `id`, one in another's body, in a loop: the
    /// last body.
    fn let_chain(&mut self, sx: &Sx<'s>, mut id: u32) -> Result<u32, Error> {
        while let Some(&[head, ref args @ ..]) = sx.list(id)
            && sx.sym(head) == Some("let")
        {
            let [binds, body] = *args else {
                return Err(sx.err(id, "let takes bindings and a body"));
            };
            let Some(bs) = sx.list(binds) else {
                return Err(sx.err(binds, "expected let bindings"));
            };
            // Parallel: every binding is evaluated in the outer scope.
            let mut new = Vec::with_capacity(bs.len());
            for &b in bs {
                match sx.list(b) {
                    Some(&[n, t]) => {
                        let name = sx.name(n)?;
                        let v = self.term(sx, t)?;
                        new.push((name, v));
                    }
                    _ => return Err(sx.err(b, "expected (name term)")),
                }
            }
            for (name, v) in new {
                self.scope.bind(name, v);
            }
            id = body;
        }
        Ok(id)
    }

    /// Stores and conditionals can alternate along a chain of updates.
    /// Both take three operands. Remember each operator until its own
    /// operands are ready, in the usual left-to-right binding order.
    fn nested(&mut self, sx: &Sx<'s>, id: u32) -> Result<Val, Error> {
        let mut tasks = vec![(id, None)];
        let mut values = Vec::new();
        while let Some((at, ready)) = tasks.pop() {
            if let Some(op) = ready {
                let base = values.len() - 3;
                let v = self.apply(sx, at, op, &values[base..])?;
                values.truncate(base);
                values.push((at, v));
            } else if let Some(&[head, ref args @ ..]) = sx.list(at)
                && let Some(op @ ("store" | "ite")) = sx.sym(head)
            {
                if args.len() != 3 {
                    return Err(sx.err(at, "wrong number of operands"));
                }
                tasks.push((at, Some(op)));
                tasks.extend(args.iter().rev().map(|&a| (a, None)));
            } else {
                values.push((at, self.term(sx, at)?));
            }
        }
        Ok(values[0].1)
    }

    /// A term that is not a `let`, in the current scope.
    fn term_in_scope(&mut self, sx: &Sx<'s>, id: u32) -> Result<Val, Error> {
        match sx.tok(id) {
            Tok::Lit(s) => self.literal(sx, id, s),
            Tok::Sym(s) => match s {
                "true" => Ok(Val::Bool(self.cx.bool(true)?)),
                "false" => Ok(Val::Bool(self.cx.bool(false)?)),
                _ => {
                    if let Some(first) = self.scope.closed
                        && self.scope.values.contains_key(s)
                        && !self.scope.order[first..].contains(&s)
                    {
                        return Err(sx.err(id, "a named term must be closed"));
                    }
                    if let Some(v) = self.lookup(s) {
                        return match v {
                            Val::RealKey(key) => self.read_projection(sx, id, key),
                            Val::Projection(e, f) => self.project_real(sx, id, e, f),
                            _ => Ok(v),
                        };
                    }
                    #[cfg(feature = "prove")]
                    if let Some(body) = self.env.labels.bodies.get(s).cloned() {
                        return self.read_label(s, &body);
                    }
                    #[cfg(feature = "prove")]
                    if s.starts_with('@')
                        && let Some(v) = self.abstract_real(s)
                    {
                        return v;
                    }
                    rounding_mode(s)
                        .map(Val::Rm)
                        .ok_or_else(|| sx.err(id, "undeclared symbol"))
                }
            },
            Tok::List(first, end) => {
                let k = &sx.kids[first as usize..end as usize];
                let Some((&head, args)) = k.split_first() else {
                    return Err(sx.err(id, "empty term"));
                };
                #[cfg(feature = "prove")]
                if sx.sym(head) == Some("as")
                    && let &[name, sort] = args
                    && let Some(name) = sx.sym(name)
                    && name.starts_with('@')
                    && self.model.is_some()
                    && self.sort(sx, sort)? == Sort::Real
                    && let Some(v) = self.abstract_real(name)
                {
                    return v;
                }
                // A rational literal can have a denominator much wider
                // than a word. Read it before lowering its children as
                // signed integers. Arithmetic sessions own their literals.
                if sx.sym(head) == Some("/")
                    && !self.env.funs.contains_key("/")
                    && !self.env.ufs.contains_key("/")
                {
                    #[cfg(feature = "prove")]
                    let word_session = self.env.arithmetic.is_none();
                    #[cfg(not(feature = "prove"))]
                    let word_session = true;
                    if word_session && let Some(r) = real_constants::constant(sx, id) {
                        return self.save_real(r);
                    }
                }
                if matches!(sx.sym(head), Some("store" | "ite"))
                    && args.iter().any(|&a| {
                        matches!(sx.list(a), Some(&[h, ..]) if matches!(sx.sym(h), Some("store" | "ite")))
                    })
                {
                    return self.nested(sx, id);
                }
                let flat;
                let args = if let Some(op @ ("and" | "or" | "+" | "*")) = sx.sym(head) {
                    if args.len() < 2 {
                        return Err(sx.err(id, "wrong number of operands"));
                    }
                    flat = sx.operands(op, args, 2)?;
                    flat.as_ref()
                } else {
                    args
                };
                if let Some(h) = sx.list(head) {
                    // A constant array: `((as const (Array I E)) v)`.
                    if let [a, c, sort] = *h
                        && sx.sym(a) == Some("as")
                        && sx.sym(c) == Some("const")
                    {
                        #[cfg(feature = "prove")]
                        if self.sort(sx, sort)? == Sort::IntArray {
                            let [v] = *args else {
                                return Err(sx.err(id, "one array element expected"));
                            };
                            let value = self.term(sx, v)?;
                            return self
                                .env
                                .arithmetic
                                .as_mut()
                                .ok_or_else(|| sx.err(id, "integer arrays require array logic"))?
                                .constant_array(value);
                        }
                        let shape = self.sort(sx, sort)?;
                        if let Sort::Rows(shape) = shape {
                            let [v] = *args else {
                                return Err(sx.err(id, "wrong number of operands"));
                            };
                            let value = self.term(sx, v)?;
                            return self.constant_rows(shape, value);
                        }
                        if let Sort::WideArray(shape) = shape {
                            let [v] = *args else {
                                return Err(sx.err(id, "wrong number of operands"));
                            };
                            let value = self.term(sx, v)?;
                            return self.constant_wide_array(sx, (v, value), shape);
                        }
                        let Sort::Array(shape) = shape else {
                            return Err(sx.err(sort, "expected an array sort"));
                        };
                        let [v] = *args else {
                            return Err(sx.err(id, "wrong number of operands"));
                        };
                        let value = self.term(sx, v)?;
                        let value = self.cell(sx, (v, value), shape.element)?;
                        // With select, store and equality, extra indices can all
                        // have the same default value. A constant array can
                        // instead force a finite upper bound on the index sort.
                        if matches!(shape.index, CellSort::Free(_)) {
                            return Err(Error::Unsupported(
                                "constant array with an uninterpreted index sort".into(),
                            ));
                        }
                        if self.env.session {
                            let arr = self.cx.array_const(shape.index.width(), value)?;
                            return Ok(Val::ArrNode(arr, shape));
                        }
                        self.env.arrs.push(Arr::Const(value));
                        return Ok(Val::Arr(self.env.arrs.len() as u32 - 1, shape));
                    }
                    // An indexed operator applied: `((_ extract i j) t)`.
                    return self.indexed(sx, id, h, args);
                }
                match sx.sym(head) {
                    Some("_") => self.indexed_constant(sx, id, args),
                    Some("!") => self.annotated(sx, id, args),
                    Some(q @ ("forall" | "exists")) => self.quantifier(sx, id, q == "forall", args),
                    Some(op) => {
                        let mut vals = Vec::with_capacity(args.len());
                        for &a in args {
                            vals.push((a, self.term(sx, a)?));
                        }
                        self.apply(sx, id, op, &vals)
                    }
                    None => Err(sx.err(head, "expected an operator")),
                }
            }
        }
    }

    /// Definitions with parameters are expanded lazily, but their closed
    /// labels are visible as soon as the definition is read. Visit these
    /// in source order without instantiating the rest of the function.
    fn function_labels(&mut self, sx: &Sx<'s>, params: u32, body: u32) -> Result<(), Error> {
        enum Visit {
            Term(u32),
            Binders(u32),
            Leave(usize),
        }
        let mut stack = vec![
            Visit::Leave(self.scope.len()),
            Visit::Term(body),
            Visit::Binders(params),
        ];
        while let Some(step) = stack.pop() {
            let at = match step {
                Visit::Term(at) => at,
                Visit::Leave(n) => {
                    self.scope.truncate(n);
                    continue;
                }
                Visit::Binders(group) => {
                    let bindings = sx
                        .list(group)
                        .ok_or_else(|| sx.err(group, "expected bindings"))?;
                    for &binding in bindings {
                        let Some(&[name, _]) = sx.list(binding) else {
                            return Err(sx.err(binding, "expected a binding"));
                        };
                        self.scope.push(sx.name(name)?, None);
                    }
                    continue;
                }
            };
            let Some((&head, args)) = sx.list(at).and_then(|k| k.split_first()) else {
                continue;
            };
            match (sx.sym(head), args) {
                (Some("!"), &[t, ref attrs @ ..]) => {
                    if attrs.iter().any(|&a| sx.sym(a) == Some(":named")) {
                        self.annotated(sx, at, args)?;
                    } else {
                        stack.push(Visit::Term(t));
                    }
                }
                (Some(op @ ("let" | "forall" | "exists")), &[group, inner]) => {
                    stack.push(Visit::Leave(self.scope.len()));
                    stack.push(Visit::Term(inner));
                    stack.push(Visit::Binders(group));
                    // Parallel let bindings refer to the outer scope.
                    if op == "let" {
                        for &b in sx.list(group).unwrap_or_default().iter().rev() {
                            if let Some(&[_, t]) = sx.list(b) {
                                stack.push(Visit::Term(t));
                            }
                        }
                    }
                }
                _ => stack.extend(args.iter().rev().copied().map(Visit::Term)),
            }
        }
        Ok(())
    }

    /// `(! t :named n …)`: `t`, and `n` a name for it from here on. Other attributes are
    /// read past.
    fn annotated(&mut self, sx: &Sx<'s>, id: u32, args: &[u32]) -> Result<Val, Error> {
        let Some((&t, attrs)) = args.split_first() else {
            return Err(sx.err(id, "an annotation needs a term"));
        };
        let closed = self.scope.closed;
        if attrs.iter().any(|&a| sx.sym(a) == Some(":named")) {
            self.scope.closed = Some(self.scope.len());
        }
        let value = self.term(sx, t);
        self.scope.closed = closed;
        let v = value?;
        // Nested annotations were already bound in postorder on the first read.
        if self.replaying {
            return Ok(v);
        }
        let mut k = 0;
        while k < attrs.len() {
            if sx.sym(attrs[k]) == Some(":named") {
                let Some(&n) = attrs.get(k + 1) else {
                    return Err(sx.err(id, ":named needs a name"));
                };
                let name = sx.name(n)?;
                #[cfg(feature = "prove")]
                if self.model.is_some() {
                    if self.taken(name) {
                        return Err(sx.err(n, "already declared"));
                    }
                    let body = ParsedBody::parse(sx.text(t).to_owned())?;
                    let labels = &mut self.env.labels;
                    labels.bodies.insert(name.to_owned(), Rc::new(body));
                    labels.names.push(name.to_owned());
                    labels.values.insert(name.to_owned(), v);
                    k += 2;
                    continue;
                }
                self.bind_global(sx, n, name, v)?;
                if let Some(e) = v.expr() {
                    self.env.out.definitions.push((name.to_string(), e));
                }
                k += 2;
            } else {
                // An attribute, and its value when the next element is not another keyword.
                let valued = (attrs.get(k + 1))
                    .is_some_and(|&a| !sx.sym(a).is_some_and(|s| s.starts_with(':')));
                k += 1 + usize::from(valued);
            }
        }
        Ok(v)
    }

    fn literal(&mut self, sx: &Sx<'s>, id: u32, s: &str) -> Result<Val, Error> {
        let (bits_per, digits) = if let Some(d) = s.strip_prefix("#b") {
            (1u32, d)
        } else if let Some(d) = s.strip_prefix("#x") {
            (4, d)
        } else {
            #[cfg(feature = "prove")]
            if let Some(theory) = &mut self.env.arithmetic {
                return theory.literal(s);
            }
            if s.contains('.')
                && let Some(r) = crate::fp::exact::Rational::decimal(s)
            {
                return self.save_real(r);
            }
            if !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit()) {
                return self.int_literal(sx, id, s);
            }
            return Err(sx.err(id, "not a literal this reader knows"));
        };
        let n = (digits.len() as u32).saturating_mul(bits_per);
        let wide = n > 512 && n <= MAX_WIDE;
        let w = if wide { Width::W1 } else { sx.width(id, n)? };
        let mut limbs = vec![0u64; (n as usize).div_ceil(64)];
        for (k, ch) in digits.bytes().rev().enumerate() {
            let d = (ch as char)
                .to_digit(1 << bits_per)
                .ok_or_else(|| sx.err(id, "bad digit"))?;
            let bit = k * bits_per as usize;
            limbs[bit / 64] |= u64::from(d) << (bit % 64);
        }
        if wide {
            let value = self.wide_constant(&limbs, n)?;
            return self.wide_val(value);
        }
        Ok(Val::Bv(
            self.cx.constant(&BitVec::wrapping_from_limbs(w, &limbs))?,
        ))
    }

    /// `(_ bvN n)`, or a float's special value `(_ +zero eb sb)` (`-zero`, `+oo`, `-oo`, `NaN`).
    fn indexed_constant(&mut self, sx: &Sx<'s>, id: u32, args: &[u32]) -> Result<Val, Error> {
        if let [v, eb, sb] = args {
            let f = self.format(sx, id, *eb, *sb)?;
            let value = match sx.sym(*v) {
                Some("+zero") => f.zero(false),
                Some("-zero") => f.zero(true),
                Some("+oo") => f.inf(false),
                Some("-oo") => f.inf(true),
                Some("NaN") => f.nan(),
                _ => return Err(sx.err(*v, "expected +zero, -zero, +oo, -oo or NaN")),
            };
            return Ok(Val::Fp(self.cx.constant(&value)?, f));
        }
        let [v, n] = args else {
            return Err(sx.err(id, "expected (_ bvN n)"));
        };
        let Some(dec) = sx.sym(*v).and_then(|s| s.strip_prefix("bv")) else {
            return Err(sx.err(*v, "expected bvN"));
        };
        if dec.is_empty() || !dec.bytes().all(|c| c.is_ascii_digit()) {
            return Err(sx.err(*v, "expected bvN"));
        }
        let nn = sx.numeral(*n)?;
        let wide = nn > 512 && nn <= MAX_WIDE;
        let w = if wide { Width::W1 } else { sx.width(*n, nn)? };
        let bits = if wide {
            nn as usize
        } else {
            usize::from(w.bits())
        };
        // Decimal into limbs, refusing a value that does not fit.
        let mut limbs = vec![0u64; bits.div_ceil(64) + 1];
        for d in dec.bytes() {
            let mut carry = u128::from(d - b'0');
            for l in &mut limbs {
                let x = u128::from(*l) * 10 + carry;
                *l = x as u64;
                carry = x >> 64;
            }
            if carry != 0 {
                return Err(sx.err(*v, "value does not fit the width"));
            }
        }
        let fits = limbs.iter().enumerate().all(|(k, &l)| {
            let lo = k * 64;
            if lo >= bits {
                l == 0
            } else if lo + 64 > bits {
                l >> (bits - lo) == 0
            } else {
                true
            }
        });
        if !fits {
            return Err(sx.err(*v, "value does not fit the width"));
        }
        if wide {
            let value = self.wide_constant(&limbs, nn)?;
            return self.wide_val(value);
        }
        Ok(Val::Bv(
            self.cx.constant(&BitVec::wrapping_from_limbs(w, &limbs))?,
        ))
    }

    /// `((_ op i …) t …)`.
    fn indexed(&mut self, sx: &Sx<'s>, id: u32, head: &[u32], args: &[u32]) -> Result<Val, Error> {
        let Some((&u, idx)) = head.split_first() else {
            return Err(sx.err(id, "expected an indexed operator"));
        };
        if sx.sym(u) != Some("_") || idx.is_empty() {
            return Err(sx.err(id, "expected an indexed operator"));
        }
        let op = sx.name(idx[0])?;
        // No indexed operator takes more than two indices.
        let mut buf = [0u32; 2];
        let Some(nums) = buf.get_mut(..idx.len() - 1) else {
            return Err(sx.err(id, "too many indices"));
        };
        for (n, &i) in nums.iter_mut().zip(&idx[1..]) {
            *n = sx.numeral(i)?;
        }
        let nums = &*nums;
        if matches!(op, "to_fp" | "to_fp_unsigned" | "fp.to_ubv" | "fp.to_sbv") {
            return self.indexed_float(sx, id, op, nums, args);
        }
        let [a] = args else {
            return Err(sx.err(id, "an indexed operator takes one operand"));
        };
        let v = self.term(sx, *a)?;
        // A wide operand, or a result that is wide.
        let grows = match (v, op, nums) {
            (Val::Wide(_), ..) => true,
            (Val::Bv(e), "zero_extend" | "sign_extend", &[k]) => {
                u32::from(self.cx.width(e)?.bits()).saturating_add(k) > 512
            }
            (Val::Bv(e), "repeat", &[k]) => {
                u32::from(self.cx.width(e)?.bits()).saturating_mul(k) > 512
            }
            _ => false,
        };
        if grows && let Some(x) = self.wide_of(v)? {
            return self.indexed_wide(sx, id, op, nums, x);
        }
        if let (Val::Int(i), "int2bv" | "int_to_bv", &[n]) = (v, op, nums) {
            return self.int_to_bv(i, n);
        }
        #[cfg(feature = "prove")]
        if let (Val::Arithmetic(i), "divisible", &[n]) = (v, op, nums) {
            return self.linear_divisible(i, n);
        }
        if let (Val::Int(i), "divisible", &[n]) = (v, op, nums) {
            return self.int_divisible(i, n);
        }
        let x = self.bv(sx, *a, v)?;
        let w = u32::from(self.cx.width(x)?.bits());
        let e = match (op, nums) {
            ("extract", &[hi, lo]) => {
                if lo > hi || hi >= w {
                    return Err(sx.err(id, "extract out of range"));
                }
                let len = sx.width(id, hi - lo + 1)?;
                self.cx.extract(x, lo as u16, len)?
            }
            ("zero_extend" | "sign_extend", &[k]) => {
                if k == 0 {
                    x
                } else {
                    let to = sx.width(id, w.saturating_add(k))?;
                    if op == "zero_extend" {
                        self.cx.zext(x, to)?
                    } else {
                        self.cx.sext(x, to)?
                    }
                }
            }
            ("repeat", &[k]) => {
                if k == 0 {
                    return Err(sx.err(id, "repeat 0"));
                }
                sx.width(id, w.saturating_mul(k))?;
                let mut acc = x;
                for _ in 1..k {
                    acc = self.cx.concat(acc, x)?;
                }
                acc
            }
            ("rotate_left" | "rotate_right", &[k]) => {
                let width = self.cx.width(x)?;
                let c = self.cx.constant_u64(width, u64::from(k % w))?;
                let op = if op == "rotate_left" {
                    BinOp::RotL
                } else {
                    BinOp::RotR
                };
                self.cx.bin(op, x, c)?
            }
            _ => return Err(Error::Unsupported(format!("the indexed operator {op}"))),
        };
        Ok(Val::Bv(e))
    }

    fn apply(&mut self, sx: &Sx<'s>, id: u32, op: &str, args: &[(u32, Val)]) -> Result<Val, Error> {
        let n = args.len();
        let arity = |ok: bool| {
            if ok {
                Ok(())
            } else {
                Err(sx.err(id, "wrong number of operands"))
            }
        };
        if (!self.env.funs.is_empty() || !self.env.ufs.is_empty())
            && args
                .iter()
                .any(|&(_, v)| matches!(v, Val::Wide(_) | Val::WideArray(..)))
            && (self.env.funs.contains_key(op) || self.env.ufs.contains_key(op))
        {
            return self.expand(sx, id, op, args);
        }
        if args.iter().any(|&(_, v)| matches!(v, Val::WideArray(..))) {
            return self.apply_wide_array(sx, id, op, args);
        }
        if op.starts_with("fp") && (op == "fp" || op.starts_with("fp.")) {
            if op == "fp.to_real" {
                return self.fp_real(sx, id, args);
            }
            return self.apply_float(sx, id, op, args);
        }
        #[cfg(feature = "prove")]
        if args
            .iter()
            .any(|&(_, v)| matches!(v, Val::Arithmetic(_) | Val::Abstract(..) | Val::IntArray(_)))
        {
            if self.env.funs.contains_key(op) || self.env.ufs.contains_key(op) {
                return self.expand(sx, id, op, args);
            }
            if args.iter().any(|&(_, v)| matches!(v, Val::IntArray(_))) {
                return self.array_operator(sx, id, op, args);
            }
            if let Some(sort) = args.iter().find_map(|&(_, v)| match v {
                Val::Abstract(_, s) => Some(s),
                _ => None,
            }) {
                return self.abstract_operator(sx, id, op, args, sort);
            }
            return self.apply_arithmetic(sx, id, op, args);
        }
        if args
            .iter()
            .any(|&(_, v)| matches!(v, Val::Real(_) | Val::RealKey(_) | Val::Projection(..)))
            || op == "/"
        {
            return self.real_operator(sx, id, op, args);
        }
        if self.int_case(op, args) {
            return self.apply_int(sx, id, op, args);
        }
        if self.wide_case(op, args)? {
            return self.apply_wide(sx, id, op, args);
        }
        if op == "select" || op == "store" {
            arity(n == if op == "select" { 2 } else { 3 })?;
            let array = args[0].1;
            if let Val::Rows(a, shape) = array {
                return self.rows_operator(sx, args, a, shape);
            }
            let Some(shape) = array.array_sort() else {
                return Err(sx.err(args[0].0, "expected an array"));
            };
            let i = self.cell(sx, args[1], shape.index)?;
            if !matches!(array, Val::ArrNode(..)) {
                self.note_index(i)?;
            }
            if op == "select" {
                return Ok(shape.element.value(self.read(array, i)?));
            }
            let v = self.cell(sx, args[2], shape.element)?;
            return Ok(match array {
                Val::ArrNode(arr, _) => Val::ArrNode(self.cx.array_store(arr, i, v)?, shape),
                Val::Array(m, at, _) => {
                    let mem = &mut self.env.out.arrays[m as usize].1;
                    Val::Array(m, mem.store(self.cx, at, i, v)?, shape)
                }
                _ => {
                    self.env.arrs.push(Arr::Store(array, i, v));
                    Val::Arr(self.env.arrs.len() as u32 - 1, shape)
                }
            });
        }
        // Operators over bit-vectors.
        let bin = match op {
            "bvadd" => Some((BinOp::Add, true)),
            "bvmul" => Some((BinOp::Mul, true)),
            "bvand" => Some((BinOp::And, true)),
            "bvor" => Some((BinOp::Or, true)),
            "bvxor" => Some((BinOp::Xor, true)),
            "bvsub" => Some((BinOp::Sub, false)),
            "bvudiv" => Some((BinOp::UDiv, false)),
            "bvurem" => Some((BinOp::URem, false)),
            "bvsdiv" => Some((BinOp::SDiv, false)),
            "bvsrem" => Some((BinOp::SRem, false)),
            "bvshl" => Some((BinOp::Shl, false)),
            "bvlshr" => Some((BinOp::LShr, false)),
            "bvashr" => Some((BinOp::AShr, false)),
            // z3's rotations by a term (as it prints them), by the count modulo the width.
            "ext_rotate_left" => Some((BinOp::RotL, false)),
            "ext_rotate_right" => Some((BinOp::RotR, false)),
            _ => None,
        };
        if let Some((b, left_assoc)) = bin {
            arity(n == 2 || (left_assoc && n > 2))?;
            let mut acc = self.bv(sx, args[0].0, args[0].1)?;
            for &(a, v) in &args[1..] {
                let x = self.bv(sx, a, v)?;
                acc = self.cx.bin(b, acc, x)?;
            }
            return Ok(Val::Bv(acc));
        }
        let cmp = match op {
            "bvult" => Some(CmpOpExt::Ult),
            "bvule" => Some(CmpOpExt::Ule),
            "bvugt" => Some(CmpOpExt::Ugt),
            "bvuge" => Some(CmpOpExt::Uge),
            "bvslt" => Some(CmpOpExt::Slt),
            "bvsle" => Some(CmpOpExt::Sle),
            "bvsgt" => Some(CmpOpExt::Sgt),
            "bvsge" => Some(CmpOpExt::Sge),
            _ => None,
        };
        if let Some(c) = cmp {
            arity(n == 2)?;
            let (a, b) = (
                self.bv(sx, args[0].0, args[0].1)?,
                self.bv(sx, args[1].0, args[1].1)?,
            );
            return Ok(Val::Bool(self.cx.cmp(c, a, b)?));
        }
        match op {
            "bvnot" | "bvneg" => {
                arity(n == 1)?;
                let a = self.bv(sx, args[0].0, args[0].1)?;
                let u = if op == "bvnot" { UnOp::Not } else { UnOp::Neg };
                Ok(Val::Bv(self.cx.un(u, a)?))
            }
            "bvnand" | "bvnor" | "bvxnor" => {
                arity(n == 2)?;
                let (a, b) = (
                    self.bv(sx, args[0].0, args[0].1)?,
                    self.bv(sx, args[1].0, args[1].1)?,
                );
                let inner = match op {
                    "bvnand" => BinOp::And,
                    "bvnor" => BinOp::Or,
                    _ => BinOp::Xor,
                };
                let t = self.cx.bin(inner, a, b)?;
                Ok(Val::Bv(self.cx.un(UnOp::Not, t)?))
            }
            "bvnego" => {
                arity(n == 1)?;
                let a = self.bv(sx, args[0].0, args[0].1)?;
                let w = self.cx.width(a)?;
                let smin = self.cx.constant(&BitVec::smin(w))?;
                Ok(Val::Bool(self.cx.cmp(CmpOpExt::Eq, a, smin)?))
            }
            "bvuaddo" | "bvsaddo" | "bvusubo" | "bvssubo" | "bvumulo" | "bvsmulo" | "bvsdivo" => {
                arity(n == 2)?;
                let (a, b) = (
                    self.bv(sx, args[0].0, args[0].1)?,
                    self.bv(sx, args[1].0, args[1].1)?,
                );
                Ok(Val::Bool(overflows(self.cx, op, a, b)?))
            }
            "bvcomp" => {
                arity(n == 2)?;
                let (a, b) = (
                    self.bv(sx, args[0].0, args[0].1)?,
                    self.bv(sx, args[1].0, args[1].1)?,
                );
                Ok(Val::Bv(self.cx.cmp(CmpOpExt::Eq, a, b)?))
            }
            "bvsmod" => {
                arity(n == 2)?;
                let (s, t) = (
                    self.bv(sx, args[0].0, args[0].1)?,
                    self.bv(sx, args[1].0, args[1].1)?,
                );
                Ok(Val::Bv(smod(self.cx, s, t)?))
            }
            "concat" => {
                arity(n >= 2)?;
                let mut acc = self.bv(sx, args[0].0, args[0].1)?;
                for &(a, v) in &args[1..] {
                    let x = self.bv(sx, a, v)?;
                    acc = self.cx.concat(acc, x)?;
                }
                Ok(Val::Bv(acc))
            }
            "not" => {
                arity(n == 1)?;
                let a = self.boolean(sx, args[0].0, args[0].1)?;
                Ok(Val::Bool(self.cx.un(UnOp::Not, a)?))
            }
            "and" | "or" | "xor" => {
                arity(n >= 2)?;
                let b = match op {
                    "and" => BinOp::And,
                    "or" => BinOp::Or,
                    _ => BinOp::Xor,
                };
                let mut acc = self.boolean(sx, args[0].0, args[0].1)?;
                for &(a, v) in &args[1..] {
                    let x = self.boolean(sx, a, v)?;
                    acc = self.cx.bin(b, acc, x)?;
                }
                Ok(Val::Bool(acc))
            }
            "=>" => {
                // Right-associative: `a => (b => c)`.
                arity(n >= 2)?;
                let mut acc = self.boolean(sx, args[n - 1].0, args[n - 1].1)?;
                for &(a, v) in args[..n - 1].iter().rev() {
                    let x = self.boolean(sx, a, v)?;
                    let nx = self.cx.un(UnOp::Not, x)?;
                    acc = self.cx.bin(BinOp::Or, nx, acc)?;
                }
                Ok(Val::Bool(acc))
            }
            "=" | "distinct" => {
                arity(n >= 2)?;
                let kind = |v: Val| match v {
                    Val::Bool(_) => 0,
                    Val::Bv(_) => 1,
                    Val::Fp(..) => 2,
                    Val::Rm(_) | Val::RmVar(_) => 3,
                    Val::Array(..) | Val::Arr(..) | Val::ArrNode(..) => 4,
                    Val::WideArray(..) => unreachable!("handled with wide arrays"),
                    Val::Wide(_) => 5,
                    Val::Int(_) => 6,
                    Val::Real(_) | Val::RealKey(_) | Val::Projection(..) => {
                        unreachable!("handled with the real constants")
                    }
                    Val::Free(..) => 7,
                    Val::Rows(..) => 8,
                    #[cfg(feature = "prove")]
                    Val::Arithmetic(_) | Val::Abstract(..) | Val::IntArray(_) => {
                        unreachable!("handled with the integer operators")
                    }
                };
                if args.iter().any(|&(_, v)| kind(v) != kind(args[0].1)) {
                    return Err(sx.err(id, "operands of different sorts"));
                }
                if let Val::Free(_, id) = args[0].1 {
                    for &(at, v) in &args[1..] {
                        self.check_sort(sx, at, v, Sort::Free(id))?;
                    }
                }
                if let Val::Rows(_, shape) = args[0].1 {
                    for &(at, v) in &args[1..] {
                        self.check_sort(sx, at, v, Sort::Rows(shape))?;
                    }
                    return self.comparisons(n, op == "distinct", |this, i, j| {
                        let same = this.same_value(args[i].1, args[j].1)?;
                        if op == "distinct" {
                            this.cx.un(UnOp::Not, same)
                        } else {
                            Ok(same)
                        }
                    });
                }
                if let Some(sort) = args[0].1.array_sort() {
                    for &(a, v) in &args[1..] {
                        if v.array_sort() != Some(sort) {
                            return Err(sx.err(a, "operands of different sorts"));
                        }
                    }
                    return self.comparisons(n, op == "distinct", |this, i, j| {
                        let e = this.array_equal(args[i].1, args[j].1)?;
                        let e = this.with_array_congruence(args, e)?;
                        if op == "distinct" {
                            this.cx.un(UnOp::Not, e)
                        } else {
                            Ok(e)
                        }
                    });
                }
                if let Val::Fp(_, f) = args[0].1 {
                    return self.float_equality(sx, id, op, f, args);
                }
                // Modes of which one is not a constant: by their numbers.
                let numbered: Vec<(u32, Val)>;
                let mut args = args;
                if kind(args[0].1) == 3 && args.iter().any(|&(_, v)| matches!(v, Val::RmVar(_))) {
                    let w = Width::new(3).unwrap_or(Width::W1);
                    let mut out = Vec::with_capacity(n);
                    for &(a, v) in args {
                        out.push((
                            a,
                            match v {
                                Val::Rm(m) => Val::RmVar(self.mode_number(m, w)?),
                                v => v,
                            },
                        ));
                    }
                    numbered = out;
                    args = &numbered;
                }
                if let Val::Rm(_) = args[0].1 {
                    let all_same = args.iter().all(|&(_, v)| v == args[0].1);
                    let distinct = (0..n).all(|i| (i + 1..n).all(|j| args[i].1 != args[j].1));
                    return Ok(Val::Bool(self.cx.bool(if op == "=" {
                        all_same
                    } else {
                        distinct
                    })?));
                }
                let value = |i: usize| {
                    args[i]
                        .1
                        .expr()
                        .ok_or_else(|| sx.err(id, "operands without a value"))
                };
                let distinct = op == "distinct";
                if distinct && n > 2 {
                    // Check *all* widths before folding a duplicate or a domain
                    // overflow. An ill-sorted tail must still be rejected.
                    let w = self.cx.width(value(0)?)?.bits();
                    let mut constants = true;
                    for i in 0..n {
                        let x = value(i)?;
                        let right = self.cx.width(x)?.bits();
                        if w != right {
                            return Err(crate::WidthError::Mismatch { left: w, right }.into());
                        }
                        constants &= self.cx.is_const(x.index());
                    }
                    if 1usize.checked_shl(w.into()).is_some_and(|size| n > size) {
                        return Ok(Val::Bool(self.cx.bool(false)?));
                    }
                    if constants {
                        let mut seen = HashSet::with_capacity(n);
                        for i in 0..n {
                            let k = self
                                .cx
                                .const_val(value(i)?.index())
                                .expect("checked constant");
                            if !seen.insert(k) {
                                return Ok(Val::Bool(self.cx.bool(false)?));
                            }
                        }
                        return Ok(Val::Bool(self.cx.bool(true)?));
                    }
                    let mut seen = crate::hash::IdSet::default();
                    for i in 0..n {
                        if !seen.insert(value(i)?.index()) {
                            return Ok(Val::Bool(self.cx.bool(false)?));
                        }
                    }
                }
                let c = if distinct { CmpOpExt::Ne } else { CmpOpExt::Eq };
                self.comparisons(n, distinct, |this, i, j| {
                    this.cx.cmp(c, value(i)?, value(j)?)
                })
            }
            "ite" => {
                arity(n == 3)?;
                let c = self.boolean(sx, args[0].0, args[0].1)?;
                let (t, f) = (args[1].1, args[2].1);
                match (t, f) {
                    (Val::Rows(a, x), Val::Rows(b, y)) if x == y => {
                        Ok(self.env.rows.ite(x, c, a, b))
                    }
                    (Val::Bv(a), Val::Bv(b)) => Ok(Val::Bv(self.cx.select(c, a, b)?)),
                    (Val::Free(a, x), Val::Free(b, y)) if x == y => {
                        Ok(Val::Free(self.cx.select(c, a, b)?, x))
                    }
                    (Val::Bool(a), Val::Bool(b)) => Ok(Val::Bool(self.cx.select(c, a, b)?)),
                    (Val::Fp(a, fa), Val::Fp(b, fb)) if fa == fb => {
                        Ok(Val::Fp(self.cx.select(c, a, b)?, fa))
                    }
                    (Val::Rm(a), Val::Rm(b)) if a == b => Ok(Val::Rm(a)),
                    (Val::Rm(_) | Val::RmVar(_), Val::Rm(_) | Val::RmVar(_)) => {
                        // A mode chosen by a condition: the number of the one chosen.
                        let w = Width::new(3).unwrap_or(Width::W1);
                        let mut number = |v: Val| match v {
                            Val::Rm(m) => self.mode_number(m, w),
                            Val::RmVar(e) => Ok(e),
                            _ => unreachable!("matched above"),
                        };
                        let (a, b) = (number(t)?, number(f)?);
                        Ok(Val::RmVar(self.cx.select(c, a, b)?))
                    }
                    (Val::Array(_, _, shape) | Val::Arr(_, shape) | Val::ArrNode(_, shape), _) => {
                        if Some(shape) != f.array_sort() {
                            return Err(sx.err(id, "ite arms of different sorts"));
                        }
                        if t == f {
                            return Ok(t);
                        }
                        if let (Val::ArrNode(ta, _), Val::ArrNode(fa, _)) = (t, f) {
                            return Ok(Val::ArrNode(self.cx.array_ite(c, ta, fa)?, shape));
                        }
                        if !self.env.session
                            && let (Val::Array(m1, v1, _), Val::Array(m2, v2, _)) = (t, f)
                            && m1 == m2
                        {
                            let merged = self.env.out.arrays[m1 as usize]
                                .1
                                .merge(self.cx, c, v1, v2)?;
                            return Ok(Val::Array(m1, merged, shape));
                        }
                        self.env.arrs.push(Arr::Ite(c, t, f));
                        Ok(Val::Arr(self.env.arrs.len() as u32 - 1, shape))
                    }
                    _ => Err(sx.err(id, "ite arms of different sorts")),
                }
            }
            _ => self.expand(sx, id, op, args),
        }
    }
}

// ----- floating point ------------------------------------------------------------------------

/// The float `±2^k` of a format, or `None` when it is beyond the largest finite value.
fn power_of_two(f: FpFormat, k: u32, negative: bool) -> Option<BitVec> {
    let bias = (1u32 << (f.eb() - 1)) - 1;
    if k > bias {
        return None;
    }
    let w = f.width();
    // The exponent field `k + bias` above a zero fraction of `sb - 1` bits, and the sign.
    let mut limbs = vec![0u64; usize::from(w.bits()).div_ceil(64)];
    let mut set = |bit: u32| limbs[(bit / 64) as usize] |= 1 << (bit % 64);
    (0..f.eb())
        .filter(|i| (k + bias) >> i & 1 == 1)
        .for_each(|i| set(f.sb() - 1 + i));
    if negative {
        set(u32::from(w.bits()) - 1);
    }
    Some(BitVec::wrapping_from_limbs(w, &limbs))
}

/// The rounding modes, in the order of the numbers a rounding-mode variable has for them.
pub(super) const MODES: [RoundingMode; 5] = [
    RoundingMode::Rne,
    RoundingMode::Rna,
    RoundingMode::Rtp,
    RoundingMode::Rtn,
    RoundingMode::Rtz,
];

/// A rounding mode by one of SMT-LIB's names for it.
fn rounding_mode(s: &str) -> Option<RoundingMode> {
    Some(match s {
        "RNE" | "roundNearestTiesToEven" => RoundingMode::Rne,
        "RNA" | "roundNearestTiesToAway" => RoundingMode::Rna,
        "RTP" | "roundTowardPositive" => RoundingMode::Rtp,
        "RTN" | "roundTowardNegative" => RoundingMode::Rtn,
        "RTZ" | "roundTowardZero" => RoundingMode::Rtz,
        _ => return None,
    })
}

/// Whether two forms are the same text (up to blanks and comments).
fn same(sx: &Sx<'_>, a: u32, b: u32) -> bool {
    let mut pending = vec![(a, b)];
    while let Some((a, b)) = pending.pop() {
        match (sx.tok(a), sx.tok(b)) {
            (Tok::Sym(x), Tok::Sym(y)) | (Tok::Lit(x), Tok::Lit(y)) if x == y => {}
            (Tok::List(..), Tok::List(..)) => {
                let (Some(ka), Some(kb)) = (sx.list(a), sx.list(b)) else {
                    return false;
                };
                if ka.len() != kb.len() {
                    return false;
                }
                pending.extend(ka.iter().copied().zip(kb.iter().copied()));
            }
            _ => return false,
        }
    }
    true
}

impl<'s> State<'_, 's> {
    fn format(&self, sx: &Sx<'s>, id: u32, eb: u32, sb: u32) -> Result<FpFormat, Error> {
        let (eb, sb) = (sx.numeral(eb)?, sx.numeral(sb)?);
        FpFormat::new(eb, sb).map_err(|e| sx.err(id, &e.to_string()))
    }

    fn float(&self, sx: &Sx<'s>, id: u32, v: Val) -> Result<(Expr, FpFormat), Error> {
        match v {
            Val::Fp(e, f) => Ok((e, f)),
            _ => Err(sx.err(id, "expected a float")),
        }
    }

    /// The floats of `args`, which must share one format.
    fn floats(&self, sx: &Sx<'s>, args: &[(u32, Val)]) -> Result<(Vec<Expr>, FpFormat), Error> {
        let mut out = Vec::with_capacity(args.len());
        let mut format = None;
        for &(a, v) in args {
            let (e, f) = self.float(sx, a, v)?;
            if format.is_some_and(|g| g != f) {
                return Err(sx.err(a, "floats of different formats"));
            }
            format = Some(f);
            out.push(e);
        }
        let f = format.ok_or_else(|| Error::Unsupported("no operands".into()))?;
        Ok((out, f))
    }

    /// `((_ to_fp eb sb) …)` (from bits, a float, a signed integer or a real constant),
    /// `((_ to_fp_unsigned eb sb) rm x)`, `((_ fp.to_ubv m) rm x)` and `((_ fp.to_sbv m) rm x)`.
    fn indexed_float(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        op: &str,
        nums: &[u32],
        args: &[u32],
    ) -> Result<Val, Error> {
        let fmt = |eb: u32, sb: u32| FpFormat::new(eb, sb).map_err(|e| sx.err(id, &e.to_string()));
        match (op, nums, args) {
            ("to_fp", &[eb, sb], &[x]) => {
                let f = fmt(eb, sb)?;
                let v = self.term(sx, x)?;
                let e = self.bv(sx, x, v)?;
                if self.cx.width(e)? != f.width() {
                    return Err(sx.err(x, "the bit-vector is not the format's width"));
                }
                Ok(Val::Fp(e, f))
            }
            ("to_fp" | "to_fp_unsigned", &[eb, sb], &[m, x]) => {
                let f = fmt(eb, sb)?;
                let mode = self.term(sx, m)?;
                if op == "to_fp"
                    && let Some(r) = real_constants::constant(sx, x)
                {
                    return self.round_real(sx, m, mode, f, r);
                }
                let v = self.term(sx, x)?;
                if op == "to_fp"
                    && let Some(r) = self.as_real(v)?
                {
                    return self.round_real(sx, m, mode, f, r);
                }
                let e = self.rounded(sx, m, mode, |state, rm| match (op, v) {
                    ("to_fp", Val::Fp(e, from)) => {
                        state.cx.fp(FpOp::Convert { to: f, rm }, from, &[e])
                    }
                    ("to_fp", Val::Bv(e)) => state.cx.fp(FpOp::FromSInt(rm), f, &[e]),
                    ("to_fp_unsigned", Val::Bv(e)) => state.cx.fp(FpOp::FromUInt(rm), f, &[e]),
                    _ => Err(sx.err(x, "expected a float, a bit-vector or a real")),
                })?;
                Ok(Val::Fp(e, f))
            }
            ("fp.to_ubv" | "fp.to_sbv", &[m], &[r, x]) => {
                let w = sx.width(id, m)?;
                let mode = self.term(sx, r)?;
                let v = self.term(sx, x)?;
                let (e, f) = self.float(sx, x, v)?;
                let result = self.rounded(sx, r, mode, |state, rm| {
                    let op = if op == "fp.to_sbv" {
                        FpOp::ToSInt(rm, w)
                    } else {
                        FpOp::ToUInt(rm, w)
                    };
                    let bits = state.cx.fp(op, f, &[e])?;
                    if !state.env.session {
                        return Ok(bits);
                    }
                    // SMT-LIB leaves the conversion of a NaN, an infinity or a value out of the
                    // target's range open: any value, functionally congruent across equal FP inputs.
                    let signed = matches!(op, FpOp::ToSInt(..));
                    let rounded = state.cx.fp(FpOp::RoundToIntegral(rm), f, &[e])?;
                    let n = u32::from(w.bits());
                    let mut ok = {
                        let nan = state.cx.fp_test(f, FpTest::Nan, e)?;
                        let inf = state.cx.fp_test(f, FpTest::Infinite, e)?;
                        let either = state.cx.bin(BinOp::Or, nan, inf)?;
                        state.cx.un(UnOp::Not, either)?
                    };
                    let low = if signed {
                        power_of_two(f, n - 1, true)
                    } else {
                        Some(f.zero(false))
                    };
                    let high_power = if signed { n - 1 } else { n };
                    // On tiny exponent ranges rounding a finite input to an integer can overflow
                    // the source format. Its mathematical magnitude is then exactly 2^(emax+1).
                    // This power is excluded by an equal upper bound, and included by an equal
                    // (negative) lower bound.
                    let high = power_of_two(f, high_power, false)
                        .or_else(|| (high_power == 1u32 << (f.eb() - 1)).then(|| f.inf(false)));
                    let bounds = [(low, FpCmpOp::Ge), (high, FpCmpOp::Lt)];
                    for (bound, cmp) in bounds {
                        // A bound beyond the format's largest finite value holds of every one.
                        let Some(bound) = bound else { continue };
                        let bound = state.cx.constant(&bound)?;
                        let within = state.cx.fp_cmp(f, cmp, rounded, bound)?;
                        ok = state.cx.bin(BinOp::And, ok, within)?;
                    }
                    if state.cx.as_const(ok)?.is_some_and(|b| !b.is_zero()) {
                        return Ok(bits);
                    }
                    let uf = Uf {
                        params: vec![Sort::Fp(f)],
                        result: Sort::Bv(w),
                        table: None,
                    };
                    let Val::Bv(any) = state.apply_uf(
                        sx,
                        id,
                        AppFunction::FpToInt(f, op),
                        &uf,
                        &[(id, Val::Fp(e, f))],
                    )?
                    else {
                        unreachable!("to_sbv/to_ubv unspecified UF always returns Bv")
                    };
                    state.cx.select(ok, bits, any)
                })?;
                Ok(Val::Bv(result))
            }
            _ => Err(sx.err(id, "wrong operands of a floating-point conversion")),
        }
    }

    /// The FloatingPoint theory's operators (and z3's `fp.to_ieee_bv`).
    fn apply_float(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        op: &str,
        args: &[(u32, Val)],
    ) -> Result<Val, Error> {
        let wrong = || sx.err(id, "wrong operands");
        if op == "fp" {
            let [(a0, v0), (a1, v1), (a2, v2)] = args else {
                return Err(wrong());
            };
            let (s, e, m) = (
                self.bv(sx, *a0, *v0)?,
                self.bv(sx, *a1, *v1)?,
                self.bv(sx, *a2, *v2)?,
            );
            let (ws, we, wm) = (
                self.cx.width(s)?.bits(),
                self.cx.width(e)?.bits(),
                self.cx.width(m)?.bits(),
            );
            if ws != 1 {
                return Err(sx.err(*a0, "the sign is 1 bit"));
            }
            let f = FpFormat::new(u32::from(we), u32::from(wm) + 1)
                .map_err(|er| sx.err(id, &er.to_string()))?;
            let se = self.cx.concat(s, e)?;
            return Ok(Val::Fp(self.cx.concat(se, m)?, f));
        }
        let rounding = matches!(
            op,
            "fp.add" | "fp.sub" | "fp.mul" | "fp.div" | "fp.fma" | "fp.sqrt" | "fp.roundToIntegral"
        );
        if rounding {
            let Some((&(r, v), rest)) = args.split_first() else {
                return Err(wrong());
            };
            let (xs, f) = self.floats(sx, rest)?;
            let e = self.rounded(sx, r, v, |state, rm| {
                let operation = match (op, xs.len()) {
                    ("fp.add", 2) => FpOp::Add(rm),
                    ("fp.sub", 2) => return state.cx.fp_sub(f, rm, xs[0], xs[1]),
                    ("fp.mul", 2) => FpOp::Mul(rm),
                    ("fp.div", 2) => FpOp::Div(rm),
                    ("fp.fma", 3) => FpOp::Fma(rm),
                    ("fp.sqrt", 1) => FpOp::Sqrt(rm),
                    ("fp.roundToIntegral", 1) => FpOp::RoundToIntegral(rm),
                    _ => return Err(wrong()),
                };
                state.cx.fp(operation, f, &xs)
            })?;
            return Ok(Val::Fp(e, f));
        }
        let (xs, f) = self.floats(sx, args)?;
        let n = xs.len();
        match (op, n) {
            ("fp.abs", 1) => Ok(Val::Fp(self.cx.fp_abs(f, xs[0])?, f)),
            ("fp.neg", 1) => Ok(Val::Fp(self.cx.fp_neg(f, xs[0])?, f)),
            ("fp.rem", 2) => Ok(Val::Fp(self.cx.fp(FpOp::Rem, f, &xs)?, f)),
            // SMT-LIB leaves the zero of min(+0, −0) open: bitwright's −0 < +0 is one choice.
            ("fp.min" | "fp.max", 2) => {
                let o = if op == "fp.min" { FpOp::Min } else { FpOp::Max };
                let r = self.cx.fp(o, f, &xs)?;
                if !self.env.session {
                    return Ok(Val::Fp(r, f));
                }
                // A solver must leave it open: of zeros of different signs either may be
                // the result, one choice for each order of the signs (the operation is a
                // function), which two symbols per operation and format stand for.
                let zeros = {
                    let (a, b) = (
                        self.cx.fp_test(f, FpTest::Zero, xs[0])?,
                        self.cx.fp_test(f, FpTest::Zero, xs[1])?,
                    );
                    self.cx.bin(BinOp::And, a, b)?
                };
                let (na, nb) = (
                    self.cx.fp_test(f, FpTest::Negative, xs[0])?,
                    self.cx.fp_test(f, FpTest::Negative, xs[1])?,
                );
                let differ = self.cx.bin(BinOp::Xor, na, nb)?;
                let mixed = self.cx.bin(BinOp::And, zeros, differ)?;
                let mut choice = |negative_first| {
                    let choice = FpChoice::MixedZero {
                        min: op == "fp.min",
                        negative_first,
                    };
                    self.fp_choice(f, choice, Width::W1)
                };
                let (neg_first, pos_first) = (choice(true)?, choice(false)?);
                let negative = self.cx.select(na, neg_first, pos_first)?;
                let (minus, plus) = (
                    self.cx.constant(&f.zero(true))?,
                    self.cx.constant(&f.zero(false))?,
                );
                let zero = self.cx.select(negative, minus, plus)?;
                Ok(Val::Fp(self.cx.select(mixed, zero, r)?, f))
            }
            ("fp.leq" | "fp.lt" | "fp.geq" | "fp.gt" | "fp.eq", 2..) => {
                // Chainable: every adjacent pair.
                let c = match op {
                    "fp.leq" => FpCmpOp::Le,
                    "fp.lt" => FpCmpOp::Lt,
                    "fp.geq" => FpCmpOp::Ge,
                    "fp.gt" => FpCmpOp::Gt,
                    _ => FpCmpOp::Eq,
                };
                let mut acc: Option<Expr> = None;
                for pair in xs.windows(2) {
                    let t = fp_relations::compare(self.cx, f, c, pair[0], pair[1])?;
                    acc = Some(match acc {
                        Some(a) => self.cx.bin(BinOp::And, a, t)?,
                        None => t,
                    });
                }
                acc.map(Val::Bool).ok_or_else(wrong)
            }
            (
                "fp.isNormal" | "fp.isSubnormal" | "fp.isZero" | "fp.isInfinite" | "fp.isNaN"
                | "fp.isNegative" | "fp.isPositive",
                1,
            ) => {
                let t = match op {
                    "fp.isNormal" => FpTest::Normal,
                    "fp.isSubnormal" => FpTest::Subnormal,
                    "fp.isZero" => FpTest::Zero,
                    "fp.isInfinite" => FpTest::Infinite,
                    "fp.isNaN" => FpTest::Nan,
                    "fp.isNegative" => FpTest::Negative,
                    _ => FpTest::Positive,
                };
                Ok(Val::Bool(self.cx.fp_test(f, t, xs[0])?))
            }
            ("fp.to_ieee_bv", 1) => {
                let nan = self.cx.fp_test(f, FpTest::Nan, xs[0])?;
                let canonical = self.cx.constant(&f.nan())?;
                if self.env.session {
                    // In a solver session, `fp.to_ieee_bv` on NaN may choose any NaN bit-pattern,
                    // functionally congruent across all NaNs (all NaNs are equal in FloatingPoint).
                    let nan_bv = self.fp_choice(f, FpChoice::NanBits, f.width())?;
                    let valid_nan = self.cx.fp_test(f, FpTest::Nan, nan_bv)?;
                    let chosen_nan = self.cx.select(valid_nan, nan_bv, canonical)?;
                    Ok(Val::Bv(self.cx.select(nan, chosen_nan, xs[0])?))
                } else {
                    // Outside a session, every NaN reads as the canonical one.
                    Ok(Val::Bv(self.cx.select(nan, canonical, xs[0])?))
                }
            }
            _ => Err(Error::Unsupported(format!(
                "the floating-point operator {op} with {n} operand(s)"
            ))),
        }
    }

    /// Equality chains adjacent terms. Distinctness compares every pair.
    /// Stream the comparisons into a balanced conjunction, keeping only
    /// one partial tree per level even for a large all-different constraint.
    fn comparisons(
        &mut self,
        n: usize,
        distinct: bool,
        mut pair: impl FnMut(&mut Self, usize, usize) -> Result<Expr, Error>,
    ) -> Result<Val, Error> {
        debug_assert!(n >= 2);
        if n == 2 {
            return Ok(Val::Bool(pair(self, 0, 1)?));
        }
        let mut levels: Vec<Option<Expr>> = Vec::new();
        for i in 0..n - 1 {
            let end = if distinct { n } else { i + 2 };
            for j in i + 1..end {
                let mut term = pair(self, i, j)?;
                let mut level = 0;
                while level < levels.len()
                    && let Some(left) = levels[level].take()
                {
                    term = self.cx.bin(BinOp::And, left, term)?;
                    level += 1;
                }
                if level == levels.len() {
                    levels.push(None);
                }
                levels[level] = Some(term);
            }
        }
        let mut terms = levels.into_iter().flatten();
        let first = terms.next().expect("at least one comparison");
        Ok(Val::Bool(
            terms.try_fold(first, |a, b| self.cx.bin(BinOp::And, b, a))?,
        ))
    }

    /// SMT-LIB's `=` and `distinct` on floats: equal values, all NaNs being one value.
    fn float_equality(
        &mut self,
        sx: &Sx<'s>,
        id: u32,
        op: &str,
        f: FpFormat,
        args: &[(u32, Val)],
    ) -> Result<Val, Error> {
        let (xs, g) = self.floats(sx, args)?;
        if g != f {
            return Err(sx.err(id, "floats of different formats"));
        }
        let nan = xs
            .iter()
            .map(|&x| self.cx.fp_test(f, FpTest::Nan, x))
            .collect::<Result<Vec<_>, _>>()?;
        self.comparisons(xs.len(), op == "distinct", |this, i, j| {
            let same_bits = this.cx.cmp(CmpOpExt::Eq, xs[i], xs[j])?;
            let both_nan = this.cx.bin(BinOp::And, nan[i], nan[j])?;
            let equal = this.cx.bin(BinOp::Or, same_bits, both_nan)?;
            if op == "=" {
                Ok(equal)
            } else {
                this.cx.un(UnOp::Not, equal)
            }
        })
    }

    /// The exporter's naming of a float result's bits,
    /// `(ite (fp.isNaN T) (= c NAN) (= ((_ to_fp eb sb) c) T))` with `c` a declared bit-vector
    /// constant no term has read yet, `T` and `NAN` included: read as the definition of `c` (the
    /// bits of `T`, a NaN as
    /// `NAN`), so an exported script reads back to its expressions. Returns whether it was one.
    fn float_bits(&mut self, sx: &Sx<'s>, id: u32) -> Result<bool, Error> {
        let Some(&[ite, cond, then, els]) = sx.list(id) else {
            return Ok(false);
        };
        let (Some(&[isnan, t1]), Some(&[eq1, c1, nan]), Some(&[eq2, conv, t2])) =
            (sx.list(cond), sx.list(then), sx.list(els))
        else {
            return Ok(false);
        };
        if sx.sym(ite) != Some("ite")
            || sx.sym(isnan) != Some("fp.isNaN")
            || sx.sym(eq1) != Some("=")
            || sx.sym(eq2) != Some("=")
            || !same(sx, t1, t2)
        {
            return Ok(false);
        }
        let Some(name) = sx.sym(c1) else {
            return Ok(false);
        };
        let Some(&[head, c2]) = sx.list(conv) else {
            return Ok(false);
        };
        let Some(&[u, to_fp, _, _]) = sx.list(head) else {
            return Ok(false);
        };
        if sx.sym(u) != Some("_") || sx.sym(to_fp) != Some("to_fp") || sx.sym(c2) != Some(name) {
            return Ok(false);
        }
        let Some(&(Val::Bv(symbol), read)) = self.env.globals.get(name) else {
            return Ok(false);
        };
        if read || self.scope.get(name).is_some() {
            return Ok(false);
        }
        let Val::Fp(e, f) = self.term(sx, t1)? else {
            return Ok(false);
        };
        let nan_v = self.term(sx, nan)?;
        let Val::Bv(nan_e) = nan_v else {
            return Ok(false);
        };
        if self.cx.width(symbol)? != f.width() || self.cx.width(nan_e)? != f.width() {
            return Ok(false);
        }
        // `T` or `NAN` may themselves read `c`: then the assertion constrains `c` and does not
        // define it, and reading it as a definition would drop the constraint.
        if self.env.globals.get(name).is_none_or(|&(_, read)| read) {
            return Ok(false);
        }
        // A floating-point operation's NaN is already the canonical one.
        let canonical = self.cx.as_const(nan_e)? == Some(f.nan())
            && (self.cx.as_const(e)?.is_some()
                || matches!(self.cx.view(e)?, crate::View::Fp { .. }));
        let bits = if canonical {
            e
        } else {
            let t = self.cx.fp_test(f, FpTest::Nan, e)?;
            self.cx.select(t, nan_e, e)?
        };
        (self.env.globals).insert(name.to_string(), (Val::Bv(bits), false));
        self.env.out.symbols.retain(|(n, _)| n != name);
        Ok(true)
    }
}

/// SMT-LIB's overflow predicates of two operands: whether the exact result of the operation
/// is outside the range of the width, unsigned (`u`) or two's complement (`s`).
fn overflows(cx: &mut Context, op: &str, a: Expr, b: Expr) -> Result<Expr, Error> {
    cx.bv_overflow(op, a, b)
}

/// SMT-LIB's `bvsmod`: the remainder taking the divisor's sign.
fn smod(cx: &mut Context, s: Expr, t: Expr) -> Result<Expr, Error> {
    cx.bv_smod(s, t)
}

/// The symbol key for an SMT-LIB name: `#k` and `$k` are integer and fresh keys.
pub(super) fn key_of(name: &str) -> SymbolKey {
    let num = |s: &str| {
        (!s.is_empty()
            && s.bytes().all(|c| c.is_ascii_digit())
            && (s == "0" || !s.starts_with('0')))
        .then(|| s.parse::<u64>().ok())
        .flatten()
    };
    if let Some(k) = name.strip_prefix('#').and_then(num) {
        SymbolKey::U64(k)
    } else if let Some(k) = name.strip_prefix('$').and_then(num) {
        SymbolKey::Fresh(k)
    } else {
        SymbolKey::from(name)
    }
}
