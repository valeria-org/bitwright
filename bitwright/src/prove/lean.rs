//! Unsatisfiable sets of predicates as Lean 4 theorems, for Lean to prove again.

use core::fmt::Write;

use crate::SymbolKey;
use crate::error::Error;
use crate::expr::{Context, Expr, View};
use crate::ops::{BinOp, CmpOp, UnOp};

/// The most nodes (as a tree) a theorem's statement may have: shared subterms are written
/// out, and a statement Lean cannot read in reasonable time is no certificate.
const MAX_TREE: u32 = 20_000;

/// The claim that the 1-bit `predicates` do not hold together, as a Lean 4 theorem over
/// `BitVec` with the proof `by bv_decide`: a file `lean` checks on its own, with nothing of
/// bitwright in what it trusts. `comment` is written above the theorem (how the claim was
/// reached, say).
///
/// The statement is the predicates as given, each a bit-vector term equal to `1#1`, so it
/// can be read against what was asked; whether Lean's proof by bit-blasting succeeds is for
/// Lean to say, and for arithmetic at 64 bits it often does not: a word-level proof is not
/// something `bv_decide` finds again. An error names what Lean's `BitVec` has no counterpart
/// for (bit counts, byte swaps, the high half of a product, rotations by a variable,
/// floating point, extension operations) or says the statement is too large.
/// Rotations by a constant are written with `BitVec.rotateLeft` and `rotateRight`.
///
/// ```
/// use bitwright::{Context, ParseOptions, Width};
///
/// let mut cx = Context::new();
/// let o = ParseOptions::width(Width::W8);
/// let (a, b) = (cx.parse("x * 3 == 9", &o)?, cx.parse("x >u 3", &o)?);
/// let lean = bitwright::prove::lean_theorem(&mut cx, "no_other_root", &[a, b], "")?;
/// assert_eq!(
///     lean,
///     "import Std.Tactic.BVDecide\n\n\
///      theorem no_other_root (x : BitVec 8) :\n    \
///      ¬ ((BitVec.ofBool ((x * 3#8) == 9#8)) = 1#1 ∧\n      \
///      (BitVec.ofBool (BitVec.ult 3#8 x)) = 1#1) := by\n  bv_decide\n"
/// );
/// # Ok::<(), bitwright::Error>(())
/// ```
pub fn lean_theorem(
    cx: &mut Context,
    name: &str,
    predicates: &[Expr],
    comment: &str,
) -> Result<String, Error> {
    let unsupported = |what: &str| Error::Unsupported(format!("no Lean theorem: {what}"));
    if predicates.is_empty() {
        return Err(unsupported("nothing to state"));
    }
    for &p in predicates {
        if cx.width(p)?.bits() != 1 {
            return Err(unsupported("a predicate is not 1 bit"));
        }
    }
    if !matches!(cx.dag_size(predicates, MAX_TREE)?, crate::Bounded::Exact(_)) {
        return Err(unsupported("the statement is too large to write out"));
    }
    if predicates.iter().any(|e| cx.has_arrays(e.index())) {
        // Keep the new variables local to this theorem, including when a
        // script asks for the proof again or goes on to declare more symbols.
        let mut local = cx.fork();
        let flat = scalar_reads(&mut local, predicates)?;
        let comment = format!(
            "{comment}\nArray reads are fresh variables with equal results at equal indices."
        );
        return lean_theorem(&mut local, name, &flat, &comment);
    }
    let names = symbol_names(cx, predicates)?;
    let mut out = String::from("import Std.Tactic.BVDecide\n\n");
    for line in comment.lines() {
        let _ = writeln!(out, "-- {line}");
    }
    let thm_name = crate::rules::lean::ident(name);
    let _ = write!(out, "theorem {thm_name}");
    for (_, ident, w, _) in &names {
        let _ = write!(out, " ({ident} : BitVec {w})");
    }
    write_declared_hypotheses(&mut out, &names);
    let (lets, rendered) = render_roots(cx, predicates, &names)?;
    out.push_str(" :\n    ");
    for (var, rhs) in &lets {
        let _ = write!(out, "let {var} := {rhs}\n    ");
    }
    out.push_str("¬ (");
    for (k, t) in rendered.iter().enumerate() {
        if k > 0 {
            out.push_str(" ∧\n      ");
        }
        let _ = write!(out, "{t} = 1#1");
    }
    out.push_str(") := by\n  bv_decide\n");
    Ok(out)
}

/// A finite set of reads of a plain array can have exactly the values
/// respecting pairwise congruence. Substitute simultaneously in the indices
/// too, since an index can itself contain a read.
fn scalar_reads(cx: &mut Context, predicates: &[Expr]) -> Result<Vec<Expr>, Error> {
    use crate::expr::OpCode;
    let mut groups: crate::hash::IdMap<u32, Vec<usize>> = Default::default();
    let mut roots = predicates.to_vec();
    let mut replacements = Vec::new();
    let mut pairs = Vec::new();
    let ids = cx.ids(predicates)?;
    for id in cx.post_order_ids(&ids) {
        let n = cx.node(id);
        match n.op {
            OpCode::ArrSelect => {
                let row = groups.entry(n.a).or_default();
                if pairs.len() + row.len() > MAX_TREE as usize {
                    return Err(Error::Unsupported(
                        "no Lean theorem: too many pairs of reads".into(),
                    ));
                }
                let i = replacements.len();
                pairs.extend(row.iter().map(|&j| (j, i)));
                row.push(i);
                roots.push(cx.handle(n.b));
                let fresh = cx.fresh_symbol(cx.width_of(id))?;
                replacements.push((cx.handle(id), fresh));
            }
            OpCode::ArrConst | OpCode::ArrStore | OpCode::ArrIte | OpCode::ArrEq => {
                return Err(Error::Unsupported(
                    "no Lean theorem: only reads of plain array symbols are supported".into(),
                ));
            }
            _ => {}
        }
    }
    let mut flat = cx.substitute(&roots, &replacements)?;
    let indices = flat.split_off(predicates.len());
    for (i, j) in pairs {
        let different = cx.cmp(CmpOp::Ne, indices[i], indices[j])?;
        let same = cx.eq(replacements[i].1, replacements[j].1)?;
        flat.push(cx.bin(BinOp::Or, different, same)?);
    }
    Ok(flat)
}

/// `a = b` for every value of the symbols, as a Lean 4 theorem (without the import line)
/// with the proof `by bv_decide`.
pub(crate) fn lean_equation(
    cx: &mut Context,
    name: &str,
    a: Expr,
    b: Expr,
) -> Result<String, Error> {
    let unsupported = |what: &str| Error::Unsupported(format!("no Lean theorem: {what}"));
    if !matches!(cx.dag_size(&[a, b], MAX_TREE)?, crate::Bounded::Exact(_)) {
        return Err(unsupported("the statement is too large to write out"));
    }
    let names = symbol_names(cx, &[a, b])?;
    let thm_name = crate::rules::lean::ident(name);
    let mut out = format!("theorem {thm_name}");
    for (_, ident, w, _) in &names {
        let _ = write!(out, " ({ident} : BitVec {w})");
    }
    write_declared_hypotheses(&mut out, &names);
    let (lets, rendered) = render_roots(cx, &[a, b], &names)?;
    out.push_str(" :\n    ");
    for (var, rhs) in &lets {
        let _ = write!(out, "let {var} := {rhs}\n    ");
    }
    let _ = write!(
        out,
        "{} = {} := by\n  bv_decide\n",
        rendered[0], rendered[1]
    );
    Ok(out)
}

type NamedSym = (SymbolKey, String, u16, Option<crate::KnownBits>);

/// Writes `(h_known_k : (x &&& mask#w) = ones#w)` hypotheses for symbols with declared bits,
/// each named apart from the symbols (a symbol `h_known_0` would be shadowed by its binder).
fn write_declared_hypotheses(out: &mut String, names: &[NamedSym]) {
    let mut idx = 0usize;
    for (_, ident, _, known) in names {
        let Some(kb) = known else {
            continue;
        };
        let mask = bv_decimal(&kb.known());
        let ones = bv_decimal(&kb.known_one());
        let mut h = format!("h_known_{idx}");
        while names.iter().any(|(_, n, _, _)| *n == h) {
            h.push('\'');
        }
        let _ = write!(out, " ({h} : ({ident} &&& {mask}) = {ones})");
        idx += 1;
    }
}

/// `v` as a Lean decimal `BitVec` literal `{n}#{w}`.
fn bv_decimal(v: &crate::BitVec) -> String {
    let w = v.width().bits();
    let mut digits = vec![0u8];
    for limb in v.limbs().iter().rev() {
        for bit in (0..64).rev() {
            let mut carry = (limb >> bit & 1) as u8;
            for d in digits.iter_mut() {
                let x = *d * 2 + carry;
                *d = x % 10;
                carry = x / 10;
            }
            if carry > 0 {
                digits.push(carry);
            }
        }
    }
    let s: String = digits.iter().rev().map(|d| char::from(b'0' + d)).collect();
    format!("{s}#{w}")
}

/// The symbols of `es`, each with a Lean identifier that is its alone, its width, and any
/// declared known bits.
fn symbol_names(cx: &mut Context, es: &[Expr]) -> Result<Vec<NamedSym>, Error> {
    let mut names: Vec<NamedSym> = Vec::new();
    for id in cx.symbols_in(es)? {
        let (Some(key), Some(w)) = (cx.symbol_key(id).cloned(), cx.symbol_width(id)) else {
            continue;
        };
        let known = cx
            .find_symbol(&key)
            .and_then(|s| cx.declared_known(s).ok().flatten());
        let mut ident: String = match &key {
            SymbolKey::Str(s) => (s.chars())
                .map(|c| {
                    if c.is_ascii_alphanumeric() || c == '_' {
                        c
                    } else {
                        '_'
                    }
                })
                .collect(),
            SymbolKey::U64(k) => format!("v{k}"),
            SymbolKey::Fresh(k) => format!("fresh{k}"),
        };
        if !ident.starts_with(|c: char| c.is_ascii_alphabetic()) {
            ident.insert(0, 'v');
        }
        while names.iter().any(|(_, n, _, _)| *n == ident)
            || crate::rules::lean::KEYWORDS.contains(&ident.as_str())
        {
            ident.push('\'');
        }
        names.push((key, ident, w.bits(), known));
    }
    Ok(names)
}

type RenderedRoots = (Vec<(String, String)>, Vec<String>);

/// Renders `roots` as Lean 4 terms, introducing `let` bindings for shared non-leaf DAG nodes
/// and operands duplicated by bit-level expansions so DAG size stays linear.
fn render_roots(
    cx: &mut Context,
    roots: &[Expr],
    names: &[NamedSym],
) -> Result<RenderedRoots, Error> {
    let order = cx.post_order(roots)?;
    let mut uses: crate::hash::IdMap<u32, u32> = Default::default();
    let mut force_let: crate::hash::IdMap<u32, ()> = Default::default();
    for &r in roots {
        *uses.entry(r.index()).or_default() += 1;
    }
    for &e in &order {
        let id = e.index();
        let nd = cx.node(id);
        let duplicates_arg = matches!(
            nd.op,
            crate::expr::OpCode::Popcnt
                | crate::expr::OpCode::Clz
                | crate::expr::OpCode::Ctz
                | crate::expr::OpCode::Bswap
                | crate::expr::OpCode::BitRev
                | crate::expr::OpCode::RotL
                | crate::expr::OpCode::RotR
        );
        for c in nd.children() {
            *uses.entry(c).or_default() += 1;
            if duplicates_arg
                && !matches!(
                    cx.node(c).op,
                    crate::expr::OpCode::Const | crate::expr::OpCode::Sym
                )
            {
                force_let.insert(c, ());
            }
        }
    }
    let mut let_names: crate::hash::IdMap<u32, String> = Default::default();
    let mut lets: Vec<(String, String)> = Vec::new();
    let mut next_let = 0usize;
    let pick_let = |k: &mut usize| -> String {
        let mut candidate = format!("t{}", *k);
        *k += 1;
        while names.iter().any(|(_, n, _, _)| *n == candidate) {
            candidate.push('\'');
        }
        candidate
    };
    for &e in &order {
        let id = e.index();
        let is_leaf = matches!(
            cx.node(id).op,
            crate::expr::OpCode::Const | crate::expr::OpCode::Sym
        );
        if is_leaf {
            continue;
        }
        let u = uses.get(&id).copied().unwrap_or(0);
        if u > 1 || force_let.contains_key(&id) {
            let rhs = term_with(cx, e, names, &let_names, false)?;
            let var = pick_let(&mut next_let);
            lets.push((var.clone(), rhs));
            let_names.insert(id, var);
        }
    }
    let mut rendered = Vec::with_capacity(roots.len());
    for &r in roots {
        rendered.push(term_with(cx, r, names, &let_names, true)?);
    }
    Ok((lets, rendered))
}

/// `e` as a Lean term of type `BitVec w`, fully parenthesized where it is not atomic.
fn term_with(
    cx: &mut Context,
    e: Expr,
    names: &[NamedSym],
    let_names: &crate::hash::IdMap<u32, String>,
    allow_let_ref: bool,
) -> Result<String, Error> {
    if allow_let_ref && let Some(v) = let_names.get(&e.index()) {
        return Ok(v.clone());
    }
    let unsupported = |what: &str| Error::Unsupported(format!("no Lean theorem: {what}"));
    let w = cx.width(e)?.bits();
    Ok(match cx.view(e)? {
        View::Const(v) => bv_decimal(&v),
        View::Sym(id) => {
            let key = cx
                .symbol_key(id)
                .ok_or_else(|| unsupported("a symbol without a key"))?;
            (names.iter().find(|(k, _, _, _)| k == key))
                .map(|(_, n, _, _)| n.clone())
                .ok_or_else(|| unsupported("a symbol not listed"))?
        }
        View::Un(op, a) => {
            let x = term_with(cx, a, names, let_names, true)?;
            match op {
                UnOp::Not => format!("(~~~{x})"),
                UnOp::Neg => format!("(-{x})"),
                UnOp::Popcnt => {
                    if w == 1 {
                        x
                    } else {
                        let mut acc =
                            format!("(BitVec.zeroExtend {w} (BitVec.extractLsb' 0 1 {x}))");
                        for i in 1..w {
                            acc = format!(
                                "({acc} + (BitVec.zeroExtend {w} (BitVec.extractLsb' {i} 1 {x})))"
                            );
                        }
                        acc
                    }
                }
                UnOp::Clz => {
                    let mut acc = format!("{w}#{w}");
                    for i in (0..w).rev() {
                        let bit = w - 1 - i;
                        acc = format!(
                            "(if (BitVec.extractLsb' {bit} 1 {x}) = 1#1 then {i}#{w} else {acc})"
                        );
                    }
                    acc
                }
                UnOp::Ctz => {
                    let mut acc = format!("{w}#{w}");
                    for i in (0..w).rev() {
                        acc = format!(
                            "(if (BitVec.extractLsb' {i} 1 {x}) = 1#1 then {i}#{w} else {acc})"
                        );
                    }
                    acc
                }
                UnOp::Bswap => {
                    let bytes = w / 8;
                    if bytes <= 1 {
                        x
                    } else {
                        let mut acc = format!("(BitVec.extractLsb' 0 8 {x})");
                        for b in 1..bytes {
                            let lo = b * 8;
                            acc = format!("({acc} ++ (BitVec.extractLsb' {lo} 8 {x}))");
                        }
                        acc
                    }
                }
                UnOp::BitRev => {
                    if w == 1 {
                        x
                    } else {
                        let mut acc = format!("(BitVec.extractLsb' 0 1 {x})");
                        for i in 1..w {
                            acc = format!("({acc} ++ (BitVec.extractLsb' {i} 1 {x}))");
                        }
                        acc
                    }
                }
            }
        }
        View::Bin(op @ (BinOp::RotL | BinOp::RotR), a, b) => {
            let x = term_with(cx, a, names, let_names, true)?;
            if let Some(v) = cx.as_const(b)? {
                let m = u128::from(w);
                let mut rem = 0u128;
                for &limb in v.limbs().iter().rev() {
                    rem = ((rem << 64) | u128::from(limb)) % m;
                }
                let f = if op == BinOp::RotL {
                    "rotateLeft"
                } else {
                    "rotateRight"
                };
                format!("(BitVec.{f} {x} {rem})")
            } else if w == 1 {
                x
            } else {
                let y = term_with(cx, b, names, let_names, true)?;
                let (s1, s2) = if op == BinOp::RotL {
                    ("<<<", ">>>")
                } else {
                    (">>>", "<<<")
                };
                format!(
                    "(({x} {s1} ({y} % {w}#{w})) ||| ({x} {s2} (({w}#{w} - ({y} % {w}#{w})) % {w}#{w})))"
                )
            }
        }
        View::Bin(op, a, b) => {
            let x = term_with(cx, a, names, let_names, true)?;
            let y = term_with(cx, b, names, let_names, true)?;
            match op {
                BinOp::Add => format!("({x} + {y})"),
                BinOp::Sub => format!("({x} - {y})"),
                BinOp::Mul => format!("({x} * {y})"),
                BinOp::UMulHi => {
                    let w2 = u32::from(w) * 2;
                    format!(
                        "(BitVec.extractLsb' {w} {w} ((BitVec.zeroExtend {w2} {x}) * (BitVec.zeroExtend {w2} {y})))"
                    )
                }
                BinOp::SMulHi => {
                    let w2 = u32::from(w) * 2;
                    format!(
                        "(BitVec.extractLsb' {w} {w} ((BitVec.signExtend {w2} {x}) * (BitVec.signExtend {w2} {y})))"
                    )
                }
                BinOp::And => format!("({x} &&& {y})"),
                BinOp::Or => format!("({x} ||| {y})"),
                BinOp::Xor => format!("({x} ^^^ {y})"),
                // SMT-LIB's division: by zero, all ones and the dividend.
                BinOp::UDiv => format!("(BitVec.smtUDiv {x} {y})"),
                BinOp::URem => format!("({x} % {y})"),
                BinOp::SDiv => format!("(BitVec.smtSDiv {x} {y})"),
                BinOp::SRem => format!("(BitVec.srem {x} {y})"),
                BinOp::Shl => format!("({x} <<< {y})"),
                BinOp::LShr => format!("({x} >>> {y})"),
                BinOp::AShr => format!("(BitVec.sshiftRight' {x} {y})"),
                _ => {
                    return Err(unsupported("a bit deposit or extract"));
                }
            }
        }
        View::Cmp(op, a, b) => {
            let x = term_with(cx, a, names, let_names, true)?;
            let y = term_with(cx, b, names, let_names, true)?;
            let p = match op {
                CmpOp::Eq => format!("{x} == {y}"),
                CmpOp::Ne => format!("{x} != {y}"),
                CmpOp::Ult => format!("BitVec.ult {x} {y}"),
                CmpOp::Ule => format!("BitVec.ule {x} {y}"),
                CmpOp::Slt => format!("BitVec.slt {x} {y}"),
                CmpOp::Sle => format!("BitVec.sle {x} {y}"),
            };
            format!("(BitVec.ofBool ({p}))")
        }
        View::Zext(a) => format!(
            "(BitVec.zeroExtend {w} {})",
            term_with(cx, a, names, let_names, true)?
        ),
        View::Sext(a) => format!(
            "(BitVec.signExtend {w} {})",
            term_with(cx, a, names, let_names, true)?
        ),
        View::Extract { lo, src } => format!(
            "(BitVec.extractLsb' {lo} {w} {})",
            term_with(cx, src, names, let_names, true)?
        ),
        View::Concat { hi, lo } => {
            let x = term_with(cx, hi, names, let_names, true)?;
            let y = term_with(cx, lo, names, let_names, true)?;
            format!("({x} ++ {y})")
        }
        View::Select { cond, then, els } => {
            let c = term_with(cx, cond, names, let_names, true)?;
            let t = term_with(cx, then, names, let_names, true)?;
            let f = term_with(cx, els, names, let_names, true)?;
            format!("(if {c} = 1#1 then {t} else {f})")
        }
        View::Ext { op, output, args } => {
            let reg = cx
                .registry
                .clone()
                .ok_or_else(|| unsupported("an extension operation"))?;
            let ext_op = reg
                .op_at(op.raw())
                .ok_or_else(|| unsupported("an extension operation"))?;
            if let Some(expanded) = ext_op.expand(cx, args.as_slice()) {
                let outs = expanded?;
                let out_e = *outs
                    .get(usize::from(output))
                    .ok_or_else(|| unsupported("an extension operation"))?;
                term_with(cx, out_e, names, let_names, true)?
            } else {
                return Err(unsupported("an unexpanded extension operation"));
            }
        }
        _ => return Err(unsupported("floating point")),
    })
}
