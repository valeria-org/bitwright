//! What a wide product or division is told while its output bits are still unknown.
//!
//! The search proposes operand and output values; [`refine`] answers with literals that are 1
//! for *every* pair of operands and that the proposal makes 0. The cheapest facts about a
//! product `x·y` come in two mirrored families. Its low bits are determined by the low bits of
//! the factors, its magnitude by their magnitudes: where the lowest set bits are and where the
//! highest ones are cost a few gates a bit; the exact product of the low `n` bits, or of the
//! top `n` bits rounded outward, costs about `n²`. A proposal only the middle bits get wrong is
//! excluded with a region of operand values around it, and the complete circuit comes last.
//!
//! A division is the same subject: with `b ≠ 0`, `out·b = a - rem` without overflow. So the
//! families above state it too, over the factors `out` and `b` and the product `a - rem`.
//!
//! Abstracting wide arithmetic and refining it with valid facts follows Niemetz, Preiner and
//! Zohar, "Scalable Bit-Blasting with Abstractions" (CAV 2024). Of their Table 2, the
//! trailing-zero fact of a product, the powers of two and the special divisors are used here;
//! the magnitude, prefix and region facts replace the rest and the single-point value facts.
//!
//! Each fact is a circuit built by one function. Over the question's literals it is the fact;
//! over the proposal's constants it folds to whether the proposal satisfies it. So whatever is
//! returned really excludes the proposal, whatever the reason it was tried.

use super::super::aig::{Aig, FALSE, L, TRUE};
use super::super::blast::{self, Bits};
use crate::facts::known::{KnownBits, bv_and, bv_or, bv_shl, bv_xor, low_mask, trailing_zeros};
use crate::{BinOp, BitVec, Facts, Width};

#[cfg(test)]
mod tests;

/// The gates of an exact circuit that is not worth avoiding: it is given at the first wrong
/// proposal. A search visits a circuit of this size about as fast as the facts replacing it.
const SMALL_CIRCUIT: usize = 1500;

/// The low bits of a product made exact first; each further step doubles them.
const FIRST_PREFIX: usize = 8;

/// The share of an operation's exact circuit which a low or high exact prefix may cost, as a
/// divisor: a longer prefix would be paid for again by the circuit that follows it.
const PREFIX_SHARE: usize = 4;

/// Facts about regions of operand values given to one operation before its exact circuit. Each
/// excludes one neighbourhood, so a search that needs many of them needs the circuit.
const REGION_FACTS: u32 = 8;

/// Proposals answered with facts before the exact circuit, whatever the facts are. (They end
/// sooner once they have cost as many gates as that circuit: having them then never costs more
/// than twice what the better choice would have.)
const ROUNDS: u32 = 48;

/// Signed digits of a factor simple enough that a product by it is stated outright.
const SPARSE_DIGITS: usize = 2;

/// What a record's outputs are of its operands, all of one width `w` (`1..=512`).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub(in crate::prove) enum Kind {
    /// `out = a * b mod 2^w`.
    Product,
    /// `out` is the unsigned quotient and `rem` the remainder; by zero, all ones and `a`.
    Division,
}

/// Operand and output bits. Any of them may be constant (zero extensions, literals).
#[derive(Copy, Clone, Debug)]
pub(in crate::prove) struct Op<'a> {
    pub kind: Kind,
    pub a: &'a [L],
    pub b: &'a [L],
    pub out: &'a [L],
    /// Empty for a product.
    pub rem: &'a [L],
}

/// The candidate's values of those bits.
#[derive(Copy, Clone, Debug)]
pub(in crate::prove) struct Values {
    pub a: BitVec,
    pub b: BitVec,
    pub out: BitVec,
    /// Ignored for a product.
    pub rem: BitVec,
}

/// What an operation was told so far.
#[derive(Clone, Debug, Default)]
pub(in crate::prove) struct Told {
    /// Wrong proposals answered.
    rounds: u32,
    /// Facts about regions of operand values among the answers.
    regions: u32,
    /// The product's low bits that are exact.
    prefix: usize,
    /// The gates of the facts so far.
    gates: usize,
}

/// The answer to one proposal.
#[derive(Clone, Debug)]
pub(in crate::prove) enum Step {
    /// The candidate is right.
    Consistent,
    /// Literals that are 1 for every pair of operands; the candidate makes at least one of
    /// them 0.
    Facts(Vec<L>),
    /// As `Facts`, and nothing is left unsaid: the outputs are now exactly the operation's.
    Exact(Vec<L>),
}

/// Output bits that are constant whatever the operands are, given their constant bits (a
/// product of zero-extended factors has zero top bits): of `out`, and of `rem` for a division.
pub(in crate::prove) fn fixed(
    kind: Kind,
    a: &[L],
    b: &[L],
) -> (Vec<Option<bool>>, Vec<Option<bool>>) {
    let (Some(x), Some(y)) = (known(a), known(b)) else {
        return (vec![None; a.len()], Vec::new());
    };
    let bits = |op| -> Vec<Option<bool>> {
        let known = Facts::apply_bin(op, &x, &y)
            .map(|f| f.known())
            .unwrap_or_else(|_| KnownBits::unknown(x.width()));
        (0..x.width().bits()).map(|i| known.bit(i)).collect()
    };
    match kind {
        Kind::Product => (bits(BinOp::Mul), Vec::new()),
        Kind::Division => (bits(BinOp::UDiv), bits(BinOp::URem)),
    }
}

/// What the constant bits of a word say of its value.
fn known(bits: &[L]) -> Option<Facts> {
    let width = Width::new(u16::try_from(bits.len()).ok()?).ok()?;
    let mut limbs = [[0u64; 8]; 2];
    for (i, &bit) in bits.iter().enumerate() {
        if bit <= TRUE {
            limbs[usize::from(bit == TRUE)][i / 64] |= 1 << (i % 64);
        }
    }
    let [zero, one] = limbs.map(|l| BitVec::wrapping_from_limbs(width, &l));
    Some(Facts::from_known(KnownBits::new(zero, one)?))
}

/// Facts that are true for all operands and that `v`, unless it is right, breaks. An operation
/// is exact after at most [`ROUNDS`]` + 1` wrong candidates.
pub(in crate::prove) fn refine(g: &mut Aig, op: &Op<'_>, v: &Values, told: &mut Told) -> Step {
    let (a, b, out) = (blast::konst(&v.a), blast::konst(&v.b), blast::konst(&v.out));
    let rem = match op.kind {
        Kind::Product => Vec::new(),
        Kind::Division => blast::konst(&v.rem),
    };
    let proposed = Op {
        kind: op.kind,
        a: &a,
        b: &b,
        out: &out,
        rem: &rem,
    };
    if right(op.kind, v) {
        return Step::Consistent;
    }
    let mut next = told.clone();
    let before = g.len();
    next.rounds += 1;
    let cost = circuit(op);
    let facts = if next.rounds > ROUNDS || cost <= SMALL_CIRCUIT || next.gates > cost {
        Vec::new()
    } else {
        choose(op, &proposed, v, &mut next)
    };
    let mut lits = Vec::new();
    for fact in &facts {
        fact.state(g, op, &mut lits);
    }
    let step = if facts.is_empty() {
        exact(g, op, &mut lits);
        Step::Exact(lits)
    } else {
        Step::Facts(lits)
    };
    if !g.refused_gate() {
        next.gates += g.len() - before;
        *told = next;
    }
    step
}

/// Whether the outputs are the operation's.
fn right(kind: Kind, v: &Values) -> bool {
    let is = |op, out: &BitVec| BitVec::bin_unchecked(op, &v.a, &v.b) == *out;
    match kind {
        Kind::Product => is(BinOp::Mul, &v.out),
        Kind::Division => is(BinOp::UDiv, &v.out) && is(BinOp::URem, &v.rem),
    }
}

/// The facts for one wrong proposal, cheapest first; none when it takes the exact circuit.
fn choose(op: &Op<'_>, proposed: &Op<'_>, v: &Values, told: &mut Told) -> Vec<Fact> {
    let mut scratch = Aig::new();
    let mut broken = |fact: &Fact| fact.excludes(&mut scratch, proposed);
    let point = Point::of(op.kind, v);
    let mut facts = Vec::new();
    if op.kind == Kind::Division {
        facts.extend([Fact::ZeroDivisor, Fact::Remainder, Fact::Below]);
        if power_of_two(&v.b) {
            facts.push(Fact::PowerDivisor(point.y_low));
        }
        facts.retain(&mut broken);
        if !facts.is_empty() {
            return facts;
        }
    }
    facts.push(Fact::Zeros);
    facts.push(Fact::LowestSet(point.x_low + point.y_low));
    facts.push(Fact::Clear(point.x_low + point.y_low));
    facts.push(Fact::ShortFactors(point.x_len + point.y_len));
    facts.push(Fact::ShortProduct(length(&point.p)));
    for swapped in [false, true] {
        let len = if swapped { point.x_len } else { point.y_len };
        if len > 0 {
            facts.push(Fact::Shifted {
                swapped,
                by: len - 1,
                upper: false,
            });
        }
        facts.push(Fact::Shifted {
            swapped,
            by: len,
            upper: true,
        });
    }
    let wrong = point.lowest_wrong();
    for (swapped, value) in [(false, &point.y), (true, &point.x)] {
        if let Some(low) = wrong
            && let Some(bits) = sparse(value, low + 1)
        {
            facts.push(Fact::Multiple {
                swapped,
                value: *value,
                bits,
            });
        }
    }
    facts.retain(&mut broken);
    if !facts.is_empty() {
        return facts;
    }
    if let Some(low) = wrong {
        let mut bits = FIRST_PREFIX.max(told.prefix);
        while bits <= low {
            bits *= 2;
        }
        if PREFIX_SHARE * triangle(bits) <= circuit(op) {
            told.prefix = bits;
            return vec![Fact::Low(bits)];
        }
    }
    if told.regions < REGION_FACTS {
        facts.extend(point.corner());
        facts.extend(wrong.map(|low| point.residues(low)));
        facts.retain(&mut broken);
        told.regions += u32::from(!facts.is_empty());
    }
    facts
}

/// About the gates of a product's `n` low bits.
fn triangle(n: usize) -> usize {
    GATES_PER_PARTIAL_PRODUCT * n * n / 2
}

/// The gates of a partial product and the full adder that sums it.
const GATES_PER_PARTIAL_PRODUCT: usize = 9;

/// About the gates of the exact circuit, from the bits that are not constant.
fn circuit(op: &Op<'_>) -> usize {
    let w = op.a.len();
    let (x, y) = match op.kind {
        Kind::Product => (op.a, op.b),
        Kind::Division => (op.out, op.b),
    };
    let constant = |bits: &[L]| bits.iter().all(|&l| l <= TRUE);
    let (x, y) = if constant(x) { (y, x) } else { (x, y) };
    // Rows: the digits of a constant factor, or a factor's bits that may be set.
    let rows: Vec<usize> = if constant(y) {
        digits(y).map(|(i, _)| i).collect()
    } else {
        (0..w).filter(|&i| y[i] != FALSE).collect()
    };
    // (`below[n]`: the bits of the other factor under `n` that may be set.)
    let mut below = vec![0usize; w + 1];
    for (i, &l) in x.iter().enumerate() {
        below[i + 1] = below[i] + usize::from(l != FALSE);
    }
    let products: usize = rows.iter().map(|&i| below[w - i]).sum();
    GATES_PER_PARTIAL_PRODUCT * products
}

/// The nonadjacent signed digits of a constant word modulo `2^w`: positions, and whether each
/// is negative. No representation has fewer digits.
fn digits(word: &[L]) -> impl Iterator<Item = (usize, bool)> + '_ {
    let mut carry = false;
    word.iter().enumerate().filter_map(move |(i, &bit)| {
        match u8::from(bit == TRUE) + u8::from(carry) {
            0 => {
                carry = false;
                None
            }
            2 => {
                carry = true;
                None
            }
            _ => {
                carry = word.get(i + 1) == Some(&TRUE);
                Some((i, carry))
            }
        }
    })
}

/// The most low bits of `v`, at least `least`, that have at most [`SPARSE_DIGITS`] digits.
fn sparse(v: &BitVec, least: usize) -> Option<usize> {
    let w = usize::from(v.width().bits());
    let word = blast::konst(v);
    let few = |n: usize| digits(&word[..n]).count() <= SPARSE_DIGITS;
    if !few(least) {
        return None;
    }
    // (Digits below a cut do not depend on the bits above it but for the one next to it.)
    let mut bits = least;
    while bits < w && few(bits + 1) {
        bits += 1;
    }
    Some(bits)
}

/// The bits up to and including the highest set one.
fn length(v: &BitVec) -> usize {
    usize::from(v.width().bits()) - crate::facts::known::leading_zeros(v) as usize
}

fn power_of_two(v: &BitVec) -> bool {
    length(v) == trailing_zeros(v) as usize + 1
}

/// A proposal, seen as a product: `p` should be `x·y`.
struct Point {
    kind: Kind,
    x: BitVec,
    y: BitVec,
    p: BitVec,
    /// `x·y` modulo `2^w`, and whether it is more than that.
    product: BitVec,
    overflow: bool,
    x_len: usize,
    y_len: usize,
    /// The zeros below the lowest set bit (`w` for zero).
    x_low: usize,
    y_low: usize,
}

impl Point {
    fn of(kind: Kind, v: &Values) -> Point {
        let (x, y, p) = match kind {
            Kind::Product => (v.a, v.b, v.out),
            Kind::Division => (v.out, v.b, BitVec::bin_unchecked(BinOp::Sub, &v.a, &v.rem)),
        };
        Point {
            kind,
            x,
            y,
            p,
            product: BitVec::bin_unchecked(BinOp::Mul, &x, &y),
            overflow: overflows(&x, &y),
            x_len: length(&x),
            y_len: length(&y),
            x_low: trailing_zeros(&x) as usize,
            y_low: trailing_zeros(&y) as usize,
        }
    }

    /// The lowest bit of `p` that is not the product's.
    fn lowest_wrong(&self) -> Option<usize> {
        let differ = bv_xor(&self.p, &self.product);
        (!differ.is_zero()).then(|| trailing_zeros(&differ) as usize)
    }

    /// The least corner of operand values that excludes the proposal: with both factors at
    /// least (at most) as large as the corner's, the product is too. The corner starts at the
    /// proposal and is moved away from it, a bit of either factor at a time, while its product
    /// still contradicts `p`.
    fn corner(&self) -> Option<Fact> {
        let w = self.x.width();
        let bits = usize::from(w.bits());
        let less = |a: &BitVec, b: &BitVec| BitVec::cmp_unchecked(crate::CmpOp::Ult, a, b);
        let upper = !self.overflow && less(&self.product, &self.p);
        if !upper && !self.overflow && self.kind == Kind::Product && self.x_len + self.y_len > bits
        {
            return None;
        }
        let excludes = |x: &BitVec, y: &BitVec| {
            let product = BitVec::bin_unchecked(BinOp::Mul, x, y);
            if upper {
                !overflows(x, y) && less(&product, &self.p)
            } else {
                overflows(x, y) || less(&self.p, &product)
            }
        };
        if !excludes(&self.x, &self.y) {
            return None;
        }
        let (mut x, mut y) = (self.x, self.y);
        let (mut x_open, mut y_open) = (true, true);
        for i in 0..bits as u32 {
            let away = |v: &BitVec| {
                let low = low_mask(w, i + 1);
                if upper {
                    bv_or(v, &low)
                } else {
                    bv_and(v, &crate::facts::known::bv_not(&low))
                }
            };
            if x_open {
                let wider = away(&x);
                x_open = excludes(&wider, &y);
                if x_open {
                    x = wider;
                }
            }
            if y_open {
                let wider = away(&y);
                y_open = excludes(&x, &wider);
                if y_open {
                    y = wider;
                }
            }
        }
        Some(Fact::Corner { x, y, upper })
    }

    /// The largest class of operands, by their low bits, whose products agree with this one's
    /// up to the wrong bit. With `x = x₀ + 2^i·s` and `y = y₀ + 2^j·t`, the product differs
    /// from `x₀·y₀` by `2^i·s·y₀ + 2^j·t·x₀ + 2^(i+j)·s·t`: the zeros below one factor's
    /// lowest set bit are bits of the other that need no premise.
    fn residues(&self, wrong: usize) -> Fact {
        let bits = wrong + 1;
        let mut i = bits.saturating_sub(self.y_low);
        let j = bits.saturating_sub(self.x_low);
        i = i.max(bits - j.min(bits));
        Fact::Residues {
            x: self.x,
            i,
            y: self.y,
            j,
            bits,
        }
    }
}

/// Whether `x·y` needs more bits than the factors have.
fn overflows(x: &BitVec, y: &BitVec) -> bool {
    !BitVec::bin_unchecked(BinOp::UMulHi, x, y).is_zero()
}

/// A statement about an operation that holds for all operands.
///
/// Those about a product read `x·y = p`: the factors and the output of a product, or the
/// quotient, the divisor and `a - rem` of a division by a nonzero divisor.
#[derive(Clone, Debug)]
enum Fact {
    /// Division by zero gives all ones and the dividend.
    ZeroDivisor,
    /// The remainder is below a nonzero divisor, and never above the dividend.
    Remainder,
    /// A dividend below the divisor is the remainder, and the quotient is zero; a zero
    /// quotient leaves the dividend.
    Below,
    /// Division by `2^k` is a shift.
    PowerDivisor(usize),
    /// The product has at least as many trailing zeros as either factor.
    Zeros,
    /// If bits `0..=k` of the product are zero, the factors' lowest set bits lie at positions
    /// that sum to more than `k`.
    LowestSet(usize),
    /// If the low `k` bits of the product are not all zero, the factors' lowest set bits lie
    /// at positions that sum to less than `k`.
    Clear(usize),
    /// Factors of lengths that sum to at most `m` have a product below `2^m`.
    ShortFactors(usize),
    /// If a product that does not overflow is below `2^m`, the factors' highest set bits lie
    /// at positions that sum to less than `m`.
    ShortProduct(usize),
    /// A factor of at least `2^by` (or, `upper`, below it) against the shifted product.
    Shifted {
        swapped: bool,
        by: usize,
        upper: bool,
    },
    /// With the low `bits` bits of `y` those of `value`, the product's are the multiple's.
    Multiple {
        swapped: bool,
        value: BitVec,
        bits: usize,
    },
    /// The low bits of the product are exact.
    Low(usize),
    /// Factors no smaller (`upper`: no larger) than these have a product that is not either.
    Corner { x: BitVec, y: BitVec, upper: bool },
    /// Factors with these `i` and `j` low bits agree on the product's low `bits` bits.
    Residues {
        x: BitVec,
        i: usize,
        y: BitVec,
        j: usize,
        bits: usize,
    },
}

/// A product as the facts read it: `x·y = p (mod 2^w)` whenever `given`.
struct Product<'a> {
    x: &'a [L],
    y: &'a [L],
    p: Bits,
    given: L,
    /// Whether the product is below `2^w` whenever `given`.
    whole: bool,
}

impl<'a> Product<'a> {
    fn of(g: &mut Aig, op: &Op<'a>) -> Product<'a> {
        match op.kind {
            Kind::Product => Product {
                x: op.a,
                y: op.b,
                p: op.out.to_vec(),
                given: TRUE,
                whole: false,
            },
            Kind::Division => Product {
                x: op.out,
                y: op.b,
                p: blast::sub(g, op.a, op.rem),
                given: g.or_all(op.b),
                whole: true,
            },
        }
    }

    /// Implies that the product does not overflow: true whenever it is `given` and the
    /// highest set bits of the factors lie at positions that sum to at most `w - 2`.
    fn no_overflow(&self, g: &mut Aig) -> L {
        if self.whole {
            return self.given;
        }
        let (x, y) = (reaches(g, self.x), reaches(g, self.y));
        let w = self.x.len();
        (0..w).fold(self.given, |all, i| {
            let both = g.and(x[i], y[w - 1 - i]);
            g.and(all, both ^ 1)
        })
    }
}

/// `r[i]` is whether `x ≥ 2^i`, for `i` in `0..=w`.
fn reaches(g: &mut Aig, x: &[L]) -> Bits {
    let mut r = vec![FALSE; x.len() + 1];
    for i in (0..x.len()).rev() {
        r[i] = g.or(r[i + 1], x[i]);
    }
    r
}

/// `r[i]` is whether `x` is not a multiple of `2^i`, for `i` in `0..=w`.
fn stirs(g: &mut Aig, x: &[L]) -> Bits {
    let mut r = vec![FALSE; x.len() + 1];
    for (i, &bit) in x.iter().enumerate() {
        r[i + 1] = g.or(r[i], bit);
    }
    r
}

fn implies(g: &mut Aig, premise: L, conclusion: L) -> L {
    g.and(premise, conclusion ^ 1) ^ 1
}

/// `a < b`, without the difference [`blast::ult`] builds on the way.
fn less(g: &mut Aig, a: &[L], b: &[L]) -> L {
    a.iter()
        .zip(b)
        .fold(FALSE, |lt, (&x, &y)| g.maj(x ^ 1, y, lt))
}

/// `x`, shifted right by `by` places.
fn shifted(x: &[L], by: usize) -> Bits {
    let mut out = x[by.min(x.len())..].to_vec();
    out.resize(x.len(), FALSE);
    out
}

/// The low `bits` bits of `x` are those of `v`.
fn low_is(g: &mut Aig, x: &[L], v: &BitVec, bits: usize) -> L {
    blast::eq(g, &x[..bits], &blast::konst(v)[..bits])
}

impl Fact {
    /// Whether the proposal, given as an operation over constants, contradicts this.
    fn excludes(&self, scratch: &mut Aig, proposed: &Op<'_>) -> bool {
        let mut lits = Vec::new();
        self.state(scratch, proposed, &mut lits);
        lits.contains(&FALSE)
    }

    /// The literals that say this of `op`. Each is 1 for all operands.
    fn state(&self, g: &mut Aig, op: &Op<'_>, out: &mut Vec<L>) {
        let w = op.a.len();
        match *self {
            Fact::ZeroDivisor => {
                let nonzero = g.or_all(op.b);
                for i in 0..w {
                    out.push(g.or(nonzero, op.out[i]));
                    let same = g.xnor(op.rem[i], op.a[i]);
                    out.push(g.or(nonzero, same));
                }
                return;
            }
            Fact::Remainder => {
                let nonzero = g.or_all(op.b);
                let below = less(g, op.rem, op.b);
                out.push(implies(g, nonzero, below));
                out.push(less(g, op.a, op.rem) ^ 1);
                return;
            }
            Fact::Below => {
                let below = less(g, op.a, op.b);
                let nothing = g.or_all(op.out) ^ 1;
                out.push(implies(g, below, nothing));
                for (&r, &a) in op.rem.iter().zip(op.a) {
                    let same = g.xnor(r, a);
                    out.push(implies(g, nothing, same));
                }
                return;
            }
            Fact::PowerDivisor(k) => {
                let power = blast::konst(&bv_shl(&BitVec::one(width(w)), k as u32));
                let is = blast::eq(g, op.b, &power);
                let quotient = shifted(op.a, k);
                for i in 0..w {
                    let same = g.xnor(op.out[i], quotient[i]);
                    out.push(implies(g, is, same));
                    let low = if i < k { op.a[i] } else { FALSE };
                    let same = g.xnor(op.rem[i], low);
                    out.push(implies(g, is, same));
                }
                return;
            }
            _ => {}
        }
        let product = Product::of(g, op);
        self.state_of_product(g, op, &product, out);
    }

    fn state_of_product(&self, g: &mut Aig, op: &Op<'_>, of: &Product<'_>, out: &mut Vec<L>) {
        let (x, y, p) = (of.x, of.y, of.p.as_slice());
        let w = p.len();
        let start = out.len();
        match *self {
            Fact::ZeroDivisor | Fact::Remainder | Fact::Below | Fact::PowerDivisor(_) => {}
            // (Table 2 of Niemetz et al., product 3.)
            Fact::Zeros => {
                let (x, y) = (stirs(g, x), stirs(g, y));
                for i in 0..w {
                    out.push(implies(g, p[i], x[i + 1]));
                    out.push(implies(g, p[i], y[i + 1]));
                }
            }
            Fact::LowestSet(k) if k < w => {
                let (x, y, p) = (stirs(g, x), stirs(g, y), stirs(g, p)[k + 1]);
                for i in 0..=k {
                    let both = g.and(x[i + 1], y[k - i + 1]);
                    out.push(implies(g, both, p));
                }
            }
            Fact::Clear(k) => {
                let k = k.min(w);
                let (x, y, p) = (stirs(g, x), stirs(g, y), stirs(g, p)[k]);
                for i in 0..=k {
                    let either = g.or(x[i], y[k - i]);
                    out.push(implies(g, p, either));
                }
            }
            Fact::ShortFactors(m) if m < w => {
                let (x, y, p) = (reaches(g, x), reaches(g, y), reaches(g, p)[m]);
                for i in 0..=m {
                    let either = g.or(x[i], y[m - i]);
                    out.push(implies(g, p, either));
                }
            }
            Fact::ShortProduct(m) => {
                let sure = of.no_overflow(g);
                let (x, y, p) = (reaches(g, x), reaches(g, y), reaches(g, p)[m]);
                let small = g.and(sure, p ^ 1);
                for i in 0..=m {
                    let both = g.and(x[i], y[m - i]);
                    out.push(implies(g, small, both ^ 1));
                }
                return;
            }
            Fact::Shifted { swapped, by, upper } => {
                out.push(shifted_bound(g, op, of, swapped, by, upper));
            }
            Fact::Multiple {
                swapped,
                ref value,
                bits,
            } => {
                let (x, y) = if swapped { (y, x) } else { (x, y) };
                let is = low_is(g, y, value, bits);
                let multiple = blast::mul_carry_save(g, &x[..bits], &blast::konst(value)[..bits]);
                for (&p, &m) in p.iter().zip(&multiple) {
                    let same = g.xnor(p, m);
                    out.push(implies(g, is, same));
                }
            }
            Fact::Low(bits) => {
                let bits = bits.min(w);
                let low = blast::mul_carry_save(g, &x[..bits], &y[..bits]);
                out.extend(p.iter().zip(&low).map(|(&p, &l)| g.xnor(p, l)));
            }
            Fact::Corner {
                x: ref cx,
                y: ref cy,
                upper,
            } => {
                let (kx, ky) = (blast::konst(cx), blast::konst(cy));
                let bound = blast::konst(&BitVec::bin_unchecked(BinOp::Mul, cx, cy));
                let over = overflows(cx, cy);
                if upper {
                    if !over {
                        let beyond = [less(g, &kx, x), less(g, &ky, y)];
                        let beyond = g.or_all(&beyond);
                        let above = less(g, &bound, p);
                        out.push(implies(g, above, beyond));
                    }
                } else {
                    let sure = of.no_overflow(g);
                    let short = [less(g, x, &kx), less(g, y, &ky)];
                    let short = g.or_all(&short);
                    let below = if over { TRUE } else { less(g, p, &bound) };
                    let claim = implies(g, below, short);
                    out.push(implies(g, sure, claim));
                    return;
                }
            }
            Fact::Residues {
                x: ref cx,
                i,
                y: ref cy,
                j,
                bits,
            } => {
                let alike = [low_is(g, x, cx, i), low_is(g, y, cy, j)];
                let alike = g.and_all(&alike);
                let bound = blast::konst(&BitVec::bin_unchecked(BinOp::Mul, cx, cy));
                for (&p, &c) in p.iter().zip(&bound[..bits]) {
                    out.push(implies(g, alike, p ^ c ^ 1));
                }
            }
            Fact::LowestSet(_) | Fact::ShortFactors(_) => {}
        }
        for l in &mut out[start..] {
            *l = implies(g, of.given, *l);
        }
    }
}

/// With `y ≥ 2^by`, `x·y ≥ x·2^by`; with `y < 2^by` and `x` not zero, `x·y < x·2^by`. Shifting
/// the product down compares it with `x` itself. For a division the dividend can stand for the
/// product: `x·y ≤ a`, and `a` is below both `(out + 1)·b` and `(b + 1)·out + b`.
fn shifted_bound(
    g: &mut Aig,
    op: &Op<'_>,
    of: &Product<'_>,
    swapped: bool,
    by: usize,
    upper: bool,
) -> L {
    let (x, y) = if swapped { (of.y, of.x) } else { (of.x, of.y) };
    let reached = reaches(g, y)[by];
    let whole = match op.kind {
        Kind::Product => shifted(&of.p, by),
        Kind::Division => shifted(op.a, by),
    };
    if !upper {
        let sure = of.no_overflow(g);
        let premise = g.and(reached, sure);
        let below = less(g, &whole, x);
        return implies(g, premise, below ^ 1);
    }
    let bound = match (op.kind, swapped) {
        // `a < (out + 1)·2^by`: the shifted dividend is at most the quotient.
        (Kind::Division, false) => less(g, x, &whole) ^ 1,
        // `a < (out + 1)·b ≤ 2^by·b`.
        (Kind::Division, true) => less(g, &whole, x),
        (Kind::Product, _) => {
            let nothing = g.or_all(x) ^ 1;
            let below = less(g, &whole, x);
            g.or(nothing, below)
        }
    };
    g.or(reached, bound)
}

fn width(w: usize) -> Width {
    Width::new(w as u16).expect("an operand has 1 to 512 bits")
}

/// The operation itself.
fn exact(g: &mut Aig, op: &Op<'_>, out: &mut Vec<L>) {
    match op.kind {
        Kind::Product => {
            let product = blast::mul_carry_save(g, op.a, op.b);
            out.extend(op.out.iter().zip(&product).map(|(&o, &p)| g.xnor(o, p)));
        }
        Kind::Division => divided(g, op, out),
    }
}

/// A division as what defines it: `out·b + rem = a` without overflow, and `rem < b`. With half
/// of a multiplier it has a third of the gates of the circuit that finds the quotient.
fn divided(g: &mut Aig, op: &Op<'_>, out: &mut Vec<L>) {
    let w = op.a.len();
    Fact::ZeroDivisor.state(g, op, out);
    Fact::Remainder.state(g, op, out);
    let of = Product::of(g, op);
    let start = out.len();
    // The highest set bits of the factors lie at positions that sum to less than `w`, so the
    // product is below `2^(w + 1)`: one more bit tells whether it fits.
    let (x, y) = (reaches(g, of.x), reaches(g, of.y));
    for i in 1..w {
        out.push(g.and(x[i], y[w - i]) ^ 1);
    }
    let longer = |x: &[L]| {
        let mut x = x.to_vec();
        x.push(FALSE);
        x
    };
    let product = blast::mul_carry_save(g, &longer(of.x), &longer(of.y));
    out.extend(of.p.iter().zip(&product).map(|(&p, &m)| g.xnor(p, m)));
    out.push(product[w] ^ 1);
    for l in &mut out[start..] {
        *l = implies(g, of.given, *l);
    }
}
