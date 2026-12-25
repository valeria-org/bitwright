//! Which results of a question are read as floats and which by their bits, and the forms kept
//! for the former.
//!
//! A float is a bit-vector to the rest of the prover: a negation flips a bit, a test compares
//! a word with a constant, and the equality of two results is that of their encodings. Read
//! that way each would need the encoding of its operand. So the walk over a question first
//! goes from its root down ([`Reads::plan`]), noting for each node who reads what of it.

use super::super::Blaster;
use super::super::aig::{FALSE, L};
use super::super::blast::{self, Bits};
use super::form::{C, F, Un};
use super::{Out, apply, order, orders};
use crate::error::Error;
use crate::expr::{Context, OpCode};
use crate::fp::{FpFormat, FpOp};
use crate::hash::{IdMap, IdSet};
use crate::{BinOp, BitVec, CmpOp};

/// The forms of floats made so far, for as long as the graph they are in: beside the bits of a
/// node that has them, instead of them for a result no one read the bits of.
#[derive(Debug, Default)]
pub(crate) struct Forms {
    /// By the node and the exponent bits of the format it was read in.
    forms: IdMap<(u32, u32), Un>,
    /// The operations whose results are among them.
    results: IdMap<u32, FpFormat>,
}

impl Forms {
    /// Whether operation `i` needs no work: its bits, if they are read, follow from its form.
    pub(in crate::prove) fn has_result(&self, i: u32) -> bool {
        self.results.contains_key(&i)
    }

    /// Forgets the nodes from `cutoff` on.
    pub(in crate::prove) fn forget_since(&mut self, cutoff: u32) {
        self.forms.retain(|&(i, _), _| i < cutoff);
        self.results.retain(|&i, _| i < cutoff);
    }

    pub(in crate::prove) fn clear(&mut self) {
        self.forms.clear();
        self.results.clear();
    }
}

/// A predicate over floats written as one over their bits.
#[derive(Debug)]
enum Test {
    /// `from ≤ |x| < to` in the order of the encodings, where `to` is at most that of the
    /// first NaN.
    Magnitude { x: u32, from: BitVec, to: BitVec },
    /// `x` is not negative and `|x| < to`.
    Positive { x: u32, to: BitVec },
    /// `x` is not negative or `|x| < to`, the sign being that of the encoding.
    Reaches { x: u32, to: BitVec },
    /// `x` and `y` have the same encoding; the NaN of `x` is the canonical one.
    Same { x: u32, y: u32 },
}

/// A node that is a float in no more than its form, as far as anyone has read it.
#[derive(Copy, Clone, Debug)]
struct Float {
    format: FpFormat,
    /// Its only NaN is the canonical one.
    canonical: bool,
}

/// Who reads what of the nodes of a walk.
#[derive(Debug, Default)]
pub(crate) struct Reads {
    floats: IdMap<u32, Float>,
    /// The nodes whose bits are read.
    bits: IdSet<u32>,
    /// The nodes whose forms are.
    forms: IdSet<u32>,
    /// The predicates to read as tests, and whether they are negated.
    tests: IdMap<u32, (FpFormat, Test, bool)>,
    /// Results of earlier walks whose bits are read for the first time.
    late: Vec<u32>,
}

impl Reads {
    /// The reads of the nodes `order` under `root`, operands first; none without a float.
    pub(in crate::prove) fn plan(b: &Blaster<'_>, order: &[u32], root: u32) -> Option<Reads> {
        if b.cx.meta[root as usize].ops & OpCode::FP_OPS_MASK == 0 {
            return None;
        }
        let mut reads = Reads::default();
        for &i in order {
            if let Some(float) = reads.float_at(b, i) {
                reads.floats.insert(i, float);
            }
        }
        reads.bits.insert(root);
        for &i in order.iter().rev() {
            let as_float = reads.forms.contains(&i);
            let as_bits = reads.bits.contains(&i);
            if !as_float && !as_bits {
                continue;
            }
            let n = b.cx.node(i);
            if let Some(d) = b.cx.fp_desc(i) {
                let from_int = matches!(d.op, FpOp::FromSInt(_) | FpOp::FromUInt(_));
                // Encodings that are there already are in order as they are.
                let ordered = orders(d.op)
                    && !as_float
                    && (n.children()).all(|c| reads.float(b, c).is_none());
                for c in n.children() {
                    if from_int || ordered {
                        reads.read_bits(b, c);
                    } else {
                        reads.read_float(b, c, d.format);
                    }
                }
                continue;
            }
            if n.width == 1
                && let Some((format, test, negated)) = reads.test(b, i)
            {
                match test {
                    Test::Magnitude { x, .. }
                    | Test::Positive { x, .. }
                    | Test::Reaches { x, .. } => reads.read_float(b, x, format),
                    Test::Same { x, y } => {
                        reads.read_float(b, x, format);
                        reads.read_float(b, y, format);
                    }
                }
                reads.tests.insert(i, (format, test, negated));
                continue;
            }
            if as_float {
                let format = reads.floats[&i].format;
                match n.op {
                    OpCode::Select => {
                        reads.read_bits(b, n.a);
                        reads.read_float(b, n.b, format);
                        reads.read_float(b, n.c, format);
                    }
                    _ => {
                        let (x, _) = masked(b.cx, i).expect("a float made of one");
                        reads.read_float(b, x, format);
                    }
                }
            }
            if as_bits {
                for c in n.children() {
                    reads.read_bits(b, c);
                }
            }
        }
        Some(reads)
    }

    /// The float that node `c` is, unless its bits are there to be read.
    fn float(&self, b: &Blaster<'_>, c: u32) -> Option<Float> {
        self.floats.get(&c).copied().or_else(|| {
            let format = *b.floats.results.get(&c)?;
            (!b.bits.contains_key(&c)).then_some(Float {
                format,
                canonical: true,
            })
        })
    }

    /// The same of a node on the way up, whose operands have been asked.
    fn float_at(&self, b: &Blaster<'_>, i: u32) -> Option<Float> {
        let n = b.cx.node(i);
        if n.op.is_fp() {
            return Some(Float {
                format: b.cx.fp_desc(i)?.result()?,
                canonical: true,
            });
        }
        match n.op {
            OpCode::Xor | OpCode::And => {
                let (x, mask) = masked(b.cx, i)?;
                let float = self.float(b, x)?;
                let negates = n.op == OpCode::Xor && mask == BitVec::smin(mask.width());
                let strips = n.op == OpCode::And && mask == BitVec::smax(mask.width());
                (negates || strips).then_some(Float {
                    // (A negation makes another NaN.)
                    canonical: strips && float.canonical,
                    ..float
                })
            }
            OpCode::Select => {
                let arms = [self.float(b, n.b), self.float(b, n.c)];
                let float = arms[0].or(arms[1])?;
                let canonical = |arm: Option<Float>| {
                    arm.is_some_and(|x| x.format == float.format && x.canonical)
                };
                Some(Float {
                    canonical: arms.into_iter().all(canonical),
                    ..float
                })
            }
            _ => None,
        }
    }

    fn read_bits(&mut self, b: &Blaster<'_>, c: u32) {
        if self.bits.insert(c) && b.floats.has_result(c) && !b.bits.contains_key(&c) {
            self.late.push(c);
        }
    }

    fn read_float(&mut self, b: &Blaster<'_>, c: u32, format: FpFormat) {
        match self.float(b, c) {
            Some(float) if float.format == format => {
                self.forms.insert(c);
            }
            // Its form is made of its bits when it is needed.
            _ => self.read_bits(b, c),
        }
    }

    /// What the one-bit node `i` says of a float, and whether it says the opposite.
    fn test(&self, b: &Blaster<'_>, i: u32) -> Option<(FpFormat, Test, bool)> {
        let cx = &*b.cx;
        let n = cx.node(i);
        if !matches!(n.op, OpCode::Eq | OpCode::Ne | OpCode::Ult | OpCode::Ule) {
            return None;
        }
        let ((x, k), right) = match (cx.const_val(n.a), cx.const_val(n.b)) {
            (None, Some(k)) => ((n.a, k), false),
            (Some(k), None) => ((n.b, k), true),
            (None, None) if matches!(n.op, OpCode::Eq | OpCode::Ne) => {
                let (fa, fb) = (self.float(b, n.a), self.float(b, n.b));
                let ((x, float), (y, other)) = match (fa, fb) {
                    (Some(a), other) if a.canonical => ((n.a, a), (n.b, other)),
                    (other, Some(b)) if b.canonical => ((n.b, b), (n.a, other)),
                    _ => return None,
                };
                let alike = other.is_none_or(|y| y.format == float.format && y.canonical);
                let same = Test::Same { x, y };
                return alike.then_some((float.format, same, n.op == OpCode::Ne));
            }
            _ => return None,
        };
        // The word is in from..to, or outside of it.
        let after = |k: &BitVec| (!k.is_ones()).then(|| add(k, &BitVec::one(k.width())));
        let (from, to, negated) = match (n.op, right) {
            (OpCode::Eq, _) => (k, after(&k)?, false),
            (OpCode::Ne, _) => (k, after(&k)?, true),
            (OpCode::Ult, false) => (BitVec::zero(k.width()), k, false),
            (OpCode::Ult, true) => (BitVec::zero(k.width()), after(&k)?, true),
            (_, false) => (BitVec::zero(k.width()), after(&k)?, false),
            (_, true) => (BitVec::zero(k.width()), k, true),
        };
        if let Some(float) = self.float(b, x) {
            let top = first_nan(float.format);
            let test = if !from.is_zero() {
                // (A NaN's pattern is one of many, and a zero has two.)
                let y = if right { n.a } else { n.b };
                Test::Same { x, y }
            } else if at_most(&to, &top) {
                Test::Positive { x, to }
            } else {
                let sign = BitVec::smin(to.width());
                let to = BitVec::bin_unchecked(BinOp::Sub, &to, &sign);
                if to.msb() || !at_most(&to, &top) {
                    return None;
                }
                Test::Reaches { x, to }
            };
            let canonical = float.canonical || matches!(test, Test::Positive { .. });
            return canonical.then_some((float.format, test, negated));
        }
        // A magnitude, which may be a shorter word, or one plus an offset.
        let (mut word, mut from, mut to) = (x, from, to);
        let m = cx.node(word);
        if m.op == OpCode::Add
            && let Some(offset) = cx.const_val(m.b)
        {
            word = m.a;
            from = BitVec::bin_unchecked(BinOp::Sub, &from, &offset);
            to = BitVec::bin_unchecked(BinOp::Sub, &to, &offset);
        }
        let m = cx.node(word);
        if m.op == OpCode::Zext {
            word = m.a;
        }
        let m = cx.node(word);
        let x = match m.op {
            OpCode::And => {
                let (x, mask) = masked(cx, word)?;
                (mask == BitVec::smax(mask.width())).then_some(x)?
            }
            OpCode::Extract if m.b == 0 && m.width + 1 == cx.node(m.a).width => m.a,
            _ => return None,
        };
        let float = self.float(b, x)?;
        let w = float.format.width();
        let from = from.zext(w).ok()?;
        let to = to.zext(w).ok()?;
        let inside = BitVec::cmp_unchecked(CmpOp::Ult, &from, &to);
        let test = Test::Magnitude { x, from, to };
        (inside && at_most(&to, &first_nan(float.format))).then_some((float.format, test, negated))
    }
}

fn add(a: &BitVec, b: &BitVec) -> BitVec {
    BitVec::bin_unchecked(BinOp::Add, a, b)
}

fn at_most(a: &BitVec, b: &BitVec) -> bool {
    !BitVec::cmp_unchecked(CmpOp::Ult, b, a)
}

/// The lowest encoding of a NaN.
fn first_nan(f: FpFormat) -> BitVec {
    add(&f.inf(false), &BitVec::one(f.width()))
}

/// The other operand of a node with a constant one, and the constant.
fn masked(cx: &Context, i: u32) -> Option<(u32, BitVec)> {
    let n = cx.node(i);
    (cx.const_val(n.b).map(|k| (n.a, k))).or_else(|| cx.const_val(n.a).map(|k| (n.b, k)))
}

impl Blaster<'_> {
    /// Builds what of node `i` is read as a float, and its bits where it is a test of floats.
    /// Whether anything is left to do for the others.
    pub(in crate::prove) fn read_floats(&mut self, reads: &Reads, i: u32) -> Result<bool, Error> {
        if reads.forms.contains(&i) {
            self.make_form(i, reads.floats[&i].format)?;
        }
        if !reads.bits.contains(&i) {
            return Ok(false);
        }
        let Some((format, test, negated)) = reads.tests.get(&i) else {
            return Ok(true);
        };
        let (x, y) = match test {
            Test::Magnitude { x, .. } | Test::Positive { x, .. } | Test::Reaches { x, .. } => {
                (*x, None)
            }
            Test::Same { x, y } => (*x, Some(*y)),
        };
        for k in [Some(x), y].into_iter().flatten() {
            self.make_form(k, *format)?;
        }
        let f = F::of(*format);
        let (mut c, forms, bits) = self.circuits();
        let form = |k: u32| &forms[&(k, format.eb())];
        let x = form(x);
        let holds = match test {
            Test::Magnitude { from, to, .. } => {
                let below = c.magnitude_below(&f, x, to);
                let short = c.magnitude_below(&f, x, from);
                c.and(below, short ^ 1)
            }
            Test::Positive { to, .. } => {
                let below = c.magnitude_below(&f, x, to);
                c.and(below, x.sign ^ 1)
            }
            Test::Reaches { to, .. } => {
                let below = c.magnitude_below(&f, x, to);
                let positive = c.and(x.sign, x.nan ^ 1) ^ 1;
                c.or(below, positive)
            }
            Test::Same { y, .. } => {
                let (_, same) = c.compare(x, form(*y));
                let alike = c.g.xnor(x.sign, form(*y).sign);
                let numbers = [same, alike, x.nan ^ 1, form(*y).nan ^ 1];
                let numbers = c.g.and_all(&numbers);
                // Both canonical, or the encoding of the one is there to ask.
                let nan = match bits.get(y) {
                    Some(bits) => blast::eq(c.g, bits, &C::nan(&f)),
                    None => form(*y).nan,
                };
                let nans = c.and(x.nan, nan);
                c.or(numbers, nans)
            }
        };
        self.check_size()?;
        self.bits.insert(i, vec![holds ^ L::from(*negated)]);
        Ok(false)
    }

    /// The encodings of the results of earlier walks whose bits this one reads.
    pub(in crate::prove) fn encode_late(&mut self, reads: &Reads) -> Result<(), Error> {
        for &i in &reads.late {
            let bits = self.encode_result(i)?;
            self.bits.insert(i, bits);
        }
        Ok(())
    }

    /// The encoding of the result `i`, whose form is there.
    pub(in crate::prove) fn encode_result(&mut self, i: u32) -> Result<Bits, Error> {
        let format = self.floats.results[&i];
        let (mut c, forms, _) = self.circuits();
        let bits = c.pack(&F::of(format), &forms[&(i, format.eb())]);
        self.check_size()?;
        Ok(bits)
    }

    /// Literals that say what node `i` is, if there are any: its bits, or its form.
    pub(in crate::prove) fn literals(&self, i: u32) -> Option<Bits> {
        self.bits.get(&i).cloned().or_else(|| {
            let format = self.floats.results.get(&i)?;
            let x = &self.floats.forms[&(i, format.eb())];
            let flags = [x.sign, x.nan, x.inf, x.zero];
            Some([&flags[..], &x.exp.bits, &x.frac].concat())
        })
    }

    /// The bits of floating-point node `i`, whose operands have their bits or their forms.
    pub(in crate::prove) fn float_node(&mut self, i: u32) -> Result<Bits, Error> {
        let unknown = || Error::Unsupported("an operation the prover does not know".into());
        let d = self.cx.fp_desc(i).ok_or_else(unknown)?;
        let n = self.cx.node(i);
        if orders(d.op) && self.bits.contains_key(&n.a) && self.bits.contains_key(&n.b) {
            let may = [self.may_be(n.a, d.format), self.may_be(n.b, d.format)];
            let mut c = C {
                g: &mut self.g,
                records: None,
            };
            let operands = (&self.bits[&n.a][..], &self.bits[&n.b][..]);
            let bits = order(&mut c, d, operands, may.map(|m| m.0), may.map(|m| m.2));
            self.check_size()?;
            return Ok(bits);
        }
        let Some(format) = d.result() else {
            let Out::Word(bits) = self.operation(i)? else {
                unreachable!("a float of a comparison or an integer")
            };
            return Ok(bits);
        };
        self.make_form(i, format)?;
        self.encode_result(i)
    }

    /// What the operation `i` computes of its operands' forms.
    fn operation(&mut self, i: u32) -> Result<Out, Error> {
        let unknown = || Error::Unsupported("an operation the prover does not know".into());
        let d = self.cx.fp_desc(i).ok_or_else(unknown)?;
        let n = self.cx.node(i);
        let from_int = matches!(d.op, FpOp::FromSInt(_) | FpOp::FromUInt(_));
        if !from_int {
            for k in n.children() {
                self.make_form(k, d.format)?;
            }
        }
        let (mut c, forms, bits) = self.circuits();
        let out = if from_int {
            apply(&mut c, d, &[], &bits[&n.a])
        } else {
            let operands: Vec<&Un> = (n.children())
                .map(|k| &forms[&(k, d.format.eb())])
                .collect();
            apply(&mut c, d, &operands, &[])
        };
        self.check_size()?;
        Ok(out)
    }

    /// Makes the form of node `i` as a float of `format`: of an operation's operands, of the
    /// float a node changes, or else of its bits.
    fn make_form(&mut self, i: u32, format: FpFormat) -> Result<(), Error> {
        let key = (i, format.eb());
        if self.floats.forms.contains_key(&key) {
            return Ok(());
        }
        let n = self.cx.node(i);
        let may = self.may_be(i, format);
        let form = if let Some(bits) = self.bits.get(&i) {
            let mut c = C {
                g: &mut self.g,
                records: None,
            };
            c.unpack(&F::of(format), bits, may)
        } else if n.op.is_fp() {
            let Out::Float(_, form) = self.operation(i)? else {
                unreachable!("a word read as a float")
            };
            self.floats.results.insert(i, format);
            form.known(&F::of(format), may)
        } else if n.op == OpCode::Select {
            self.make_form(n.b, format)?;
            self.make_form(n.c, format)?;
            let test = self.bits[&n.a][0];
            let (mut c, forms, _) = self.circuits();
            c.select(test, &forms[&(n.b, key.1)], &forms[&(n.c, key.1)])
        } else {
            let (x, _) = masked(self.cx, i).expect("a float made of one");
            self.make_form(x, format)?;
            let mut form = self.floats.forms[&(x, key.1)].clone();
            form.sign = if n.op == OpCode::Xor {
                form.sign ^ 1
            } else {
                FALSE
            };
            form
        };
        self.check_size()?;
        self.floats.forms.insert(key, form);
        Ok(())
    }

    /// Whether node `i` can be a NaN, an infinity and a zero, from facts that hold for every
    /// question of the circuit.
    fn may_be(&self, i: u32, format: FpFormat) -> (bool, bool, bool) {
        match self.cx.cached_fp(i) {
            Some((f, floats)) if self.hardwire_declared && f == format => {
                crate::facts::fp::may_be_floats(f, &floats)
            }
            _ => (true, true, true),
        }
    }

    /// Circuits over the graph, and the forms and bits there are.
    #[allow(clippy::type_complexity)]
    fn circuits(&mut self) -> (C<'_>, &IdMap<(u32, u32), Un>, &IdMap<u32, Bits>) {
        let c = C {
            g: &mut self.g,
            records: self.records.as_mut(),
        };
        (c, &self.floats.forms, &self.bits)
    }

    fn check_size(&mut self) -> Result<(), Error> {
        if self.g.refused_gate() {
            self.too_large = true;
            return Err(Error::Unsupported("the circuit is too large".into()));
        }
        Ok(())
    }
}
