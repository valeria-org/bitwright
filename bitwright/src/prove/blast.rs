//! Bit-blasting: every bit-vector operator as a circuit over the bits of its operands, with
//! bitwright's total semantics (SMT-LIB's): division by zero, shifts past the width, rotations
//! by any count. Bits are little-endian.

use super::aig::{Aig, FALSE, L, TRUE};
use crate::BitVec;

/// A bit-vector: its bits, least significant first.
pub type Bits = Vec<L>;

/// The constant `v`.
pub fn konst(v: &BitVec) -> Bits {
    (0..v.width().bits())
        .map(|i| if v.bit(i) == Some(true) { TRUE } else { FALSE })
        .collect()
}

/// A constant of `w` bits from a `u64` (truncated).
pub fn small(w: usize, v: u64) -> Bits {
    (0..w)
        .map(|i| {
            if i < 64 && (v >> i) & 1 == 1 {
                TRUE
            } else {
                FALSE
            }
        })
        .collect()
}

pub fn not(g: &mut Aig, a: &[L]) -> Bits {
    let _ = g;
    a.iter().map(|&x| x ^ 1).collect()
}

pub fn and(g: &mut Aig, a: &[L], b: &[L]) -> Bits {
    a.iter().zip(b).map(|(&x, &y)| g.and(x, y)).collect()
}

pub fn or(g: &mut Aig, a: &[L], b: &[L]) -> Bits {
    a.iter().zip(b).map(|(&x, &y)| g.or(x, y)).collect()
}

pub fn xor(g: &mut Aig, a: &[L], b: &[L]) -> Bits {
    xor_bits(g, a, b, false)
}

pub(super) fn xor_cancel_input(g: &mut Aig, a: &[L], b: &[L]) -> Bits {
    xor_bits(g, a, b, true)
}

fn xor_bits(g: &mut Aig, a: &[L], b: &[L], cancel_input: bool) -> Bits {
    a.iter()
        .zip(b)
        .enumerate()
        .map(|(i, (&x, &y))| {
            // Low-bit parity cones are small; wider bits cancel one shared input by
            // rebuilding only its XOR path, retaining the surrounding arithmetic branches.
            if let Some(selected) = g.xor_selected(x, y) {
                selected
            } else if i < 2 {
                g.xor_simplified(x, y)
            } else if cancel_input {
                g.xor_cancel_input(x, y)
            } else {
                g.xor(x, y)
            }
        })
        .collect()
}

pub fn mux(g: &mut Aig, c: L, t: &[L], e: &[L]) -> Bits {
    t.iter().zip(e).map(|(&x, &y)| g.mux(c, x, y)).collect()
}

/// `a + b + cin`, and the carry out.
pub fn add_carry(g: &mut Aig, a: &[L], b: &[L], cin: L) -> (Bits, L) {
    let mut c = cin;
    let mut out = Vec::with_capacity(a.len());
    for (&x, &y) in a.iter().zip(b) {
        let s = g.xor(x, y);
        out.push(g.xor(s, c));
        c = g.maj(x, y, c);
    }
    (out, c)
}

pub fn add(g: &mut Aig, a: &[L], b: &[L]) -> Bits {
    add_wrapping(g, a, b, FALSE)
}

pub fn sub(g: &mut Aig, a: &[L], b: &[L]) -> Bits {
    let nb = not(g, b);
    add_wrapping(g, a, &nb, TRUE)
}

/// Multi-operand modular sum `Σ terms + cin_bits (mod 2^w)` lowered through a logarithmic-depth
/// 3:2 carry-save (Wallace) compressor tree followed by one carry-propagating [`add`].
///
/// Empty, single-term, and two-term (`cin_bits == 0`) inputs delegate directly to [`add`] so
/// ordinary binary additions remain bit-for-bit identical.
pub fn sum_csa(g: &mut Aig, terms: &[Bits], cin_bits: usize) -> Bits {
    sum_csa_with(g, terms, cin_bits, false)
}

pub(super) fn sum_csa_compact(g: &mut Aig, terms: &[Bits], cin_bits: usize) -> Bits {
    sum_csa_with(g, terms, cin_bits, true)
}

fn sum_csa_with(g: &mut Aig, terms: &[Bits], cin_bits: usize, compact: bool) -> Bits {
    let Some(first_term) = terms.first() else {
        return Vec::new();
    };
    let w = first_term.len();
    if w == 0 {
        return Vec::new();
    }
    if cin_bits == 0 {
        return match terms.len() {
            1 => terms[0].clone(),
            2 if compact => add_compact(g, &terms[0], &terms[1]),
            2 => add(g, &terms[0], &terms[1]),
            _ => sum_csa_columns(g, terms, 0, w, compact),
        };
    }
    if terms.len() == 2 && cin_bits == 1 {
        return if compact {
            add_wrapping_compact(g, &terms[0], &terms[1], TRUE)
        } else {
            add_wrapping(g, &terms[0], &terms[1], TRUE)
        };
    }
    if terms.len() == 1 {
        let c = small(w, cin_bits as u64);
        return if compact {
            add_compact(g, &terms[0], &c)
        } else {
            add(g, &terms[0], &c)
        };
    }
    sum_csa_columns(g, terms, cin_bits, w, compact)
}

fn sum_csa_columns(g: &mut Aig, terms: &[Bits], cin_bits: usize, w: usize, compact: bool) -> Bits {
    let mut cols: Vec<Vec<L>> = vec![Vec::new(); w];
    for term in terms {
        debug_assert_eq!(term.len(), w);
        for (col, &bit) in term.iter().enumerate() {
            if bit != FALSE {
                cols[col].push(bit);
            }
        }
    }
    if cin_bits > 0 {
        // Decompose `cin_bits` into binary column carry-ins (`cin_bits == 1` places one `TRUE`
        // in `cols[0]`; larger counts avoid redundant constant-folding passes in column 0).
        for (col, queue) in cols.iter_mut().enumerate() {
            if col >= usize::BITS as usize {
                break;
            }
            if (cin_bits >> col) & 1 == 1 {
                queue.push(TRUE);
            }
        }
    }
    let mut head = vec![0usize; w];
    let mut ends = vec![0usize; w];
    let mut did_three_pass = false;
    loop {
        let mut max_rem = 0usize;
        for col in 0..w {
            let end = cols[col].len();
            ends[col] = end;
            max_rem = max_rem.max(end - head[col]);
        }
        if max_rem < 3 || (max_rem == 3 && did_three_pass) {
            break;
        }
        if max_rem == 3 {
            did_three_pass = true;
        }
        for col in 0..w {
            let end = ends[col];
            while end - head[col] >= 3 {
                let h = head[col];
                let (x, y, z) = (cols[col][h], cols[col][h + 1], cols[col][h + 2]);
                head[col] = h + 3;
                if col + 1 == w {
                    let xy = g.xor_phase(x, y);
                    let s = g.xor_phase(xy, z);
                    if s != FALSE {
                        cols[col].push(s);
                    }
                } else {
                    let xy = g.xor(x, y);
                    let s = g.xor(xy, z);
                    if s != FALSE {
                        cols[col].push(s);
                    }
                    let c = if compact {
                        maj_with_xor(g, x, y, z, xy)
                    } else {
                        g.maj(x, y, z)
                    };
                    if c != FALSE {
                        cols[col + 1].push(c);
                    }
                }
            }
        }
    }
    // Single left-to-right cleanup pass for any column bumped from 2 to 3 by an incoming carry.
    for col in 0..w {
        while cols[col].len() - head[col] >= 3 {
            let h = head[col];
            let (x, y, z) = (cols[col][h], cols[col][h + 1], cols[col][h + 2]);
            head[col] = h + 3;
            if col + 1 == w {
                let xy = g.xor_phase(x, y);
                let s = g.xor_phase(xy, z);
                if s != FALSE {
                    cols[col].push(s);
                }
            } else {
                let xy = g.xor(x, y);
                let s = g.xor(xy, z);
                if s != FALSE {
                    cols[col].push(s);
                }
                let c = if compact {
                    maj_with_xor(g, x, y, z, xy)
                } else {
                    g.maj(x, y, z)
                };
                if c != FALSE {
                    cols[col + 1].push(c);
                }
            }
        }
    }
    let mut row0 = vec![FALSE; w];
    let mut row1 = vec![FALSE; w];
    for col in 0..w {
        let h = head[col];
        if let Some(&l0) = cols[col].get(h) {
            row0[col] = l0;
        }
        if let Some(&l1) = cols[col].get(h + 1) {
            row1[col] = l1;
        }
    }
    if compact {
        add_compact(g, &row0, &row1)
    } else {
        add(g, &row0, &row1)
    }
}

fn add_wrapping(g: &mut Aig, a: &[L], b: &[L], cin: L) -> Bits {
    let mut carry = cin;
    let mut out = Vec::with_capacity(a.len());
    for (i, (&x, &y)) in a.iter().zip(b).enumerate() {
        if i + 1 == a.len() {
            // This column's outgoing carry is discarded modulo 2^W. Other columns
            // retain ordinary XOR shapes for carry encoding.
            let sum = g.xor_phase(x, y);
            out.push(g.xor_phase(sum, carry));
        } else {
            let sum = g.xor(x, y);
            out.push(g.xor(sum, carry));
            carry = g.maj(x, y, carry);
        }
    }
    out
}

#[inline]
fn maj_with_xor(g: &mut Aig, x: L, y: L, c: L, xy_xor: L) -> L {
    if x <= TRUE
        || y <= TRUE
        || c <= TRUE
        || (x >> 1) == (y >> 1)
        || (x >> 1) == (c >> 1)
        || (y >> 1) == (c >> 1)
    {
        g.maj(x, y, c)
    } else {
        let xy = g.and(x, y);
        let cs = g.and(c, xy_xor);
        g.or(xy, cs)
    }
}

pub(super) fn add_compact(g: &mut Aig, a: &[L], b: &[L]) -> Bits {
    add_wrapping_compact(g, a, b, FALSE)
}

pub(super) fn sub_compact(g: &mut Aig, a: &[L], b: &[L]) -> Bits {
    let nb = not(g, b);
    add_wrapping_compact(g, a, &nb, TRUE)
}

pub(super) fn add_wrapping_compact(g: &mut Aig, a: &[L], b: &[L], cin: L) -> Bits {
    let mut carry = cin;
    let mut out = Vec::with_capacity(a.len());
    for (i, (&x, &y)) in a.iter().zip(b).enumerate() {
        if i + 1 == a.len() {
            let sum = g.xor_phase(x, y);
            out.push(g.xor_phase(sum, carry));
        } else {
            let sum = g.xor(x, y);
            out.push(g.xor(sum, carry));
            carry = maj_with_xor(g, x, y, carry, sum);
        }
    }
    out
}

pub fn neg(g: &mut Aig, a: &[L]) -> Bits {
    let z = vec![FALSE; a.len()];
    sub(g, &z, a)
}

/// `a <u b`: the borrow out of `a − b`.
pub fn ult(g: &mut Aig, a: &[L], b: &[L]) -> L {
    let nb = not(g, b);
    let (_, carry) = add_carry(g, a, &nb, TRUE);
    carry ^ 1
}

pub fn ule(g: &mut Aig, a: &[L], b: &[L]) -> L {
    ult(g, b, a) ^ 1
}

/// `a <s b`: unsigned with the sign bits flipped.
pub fn slt(g: &mut Aig, a: &[L], b: &[L]) -> L {
    let mut a2 = a.to_vec();
    let mut b2 = b.to_vec();
    if let (Some(x), Some(y)) = (a2.last_mut(), b2.last_mut()) {
        *x ^= 1;
        *y ^= 1;
    }
    ult(g, &a2, &b2)
}

pub fn sle(g: &mut Aig, a: &[L], b: &[L]) -> L {
    slt(g, b, a) ^ 1
}

pub fn eq(g: &mut Aig, a: &[L], b: &[L]) -> L {
    eq_bits(g, a, b, false)
}

pub(super) fn eq_factored(g: &mut Aig, a: &[L], b: &[L]) -> L {
    eq_bits(g, a, b, true)
}

fn eq_bits(g: &mut Aig, a: &[L], b: &[L], factor_joins: bool) -> L {
    let bits: Vec<L> = a
        .iter()
        .zip(b)
        .map(|(&x, &y)| {
            if factor_joins && y == TRUE {
                g.factor_positive_or(x, 2)
            } else if factor_joins && x == TRUE {
                g.factor_positive_or(y, 2)
            } else {
                g.xnor(x, y)
            }
        })
        .collect();
    g.and_all(&bits)
}

/// The product modulo `2^w`. Constant multipliers use shift/add rows, recoding
/// signed digits and sharing recurring pairs on dense words. Eligible 64-bit odd
/// constants may first split into cheaper modular factors with a source correction.
pub fn mul(g: &mut Aig, a: &[L], b: &[L]) -> Bits {
    if let Some((bit, data)) = binary_factor(a, b) {
        return data.iter().map(|&value| g.and(bit, value)).collect();
    }
    if b.iter().all(|&bit| bit <= TRUE) {
        return mul_constant(g, a, b);
    }
    if a.iter().all(|&bit| bit <= TRUE) {
        return mul_constant(g, b, a);
    }
    mul_wallace(g, a, b)
}

/// A word whose only possibly nonzero bit is bit zero is exactly a Boolean multiplier.
/// Its product is a bitwise conditional copy, with no carries or signed-digit rows.
pub(super) fn binary_factor<'a>(a: &'a [L], b: &'a [L]) -> Option<(L, &'a [L])> {
    if !a.is_empty() && a[1..].iter().all(|&bit| bit == FALSE) {
        Some((a[0], b))
    } else if !b.is_empty() && b[1..].iter().all(|&bit| bit == FALSE) {
        Some((b[0], a))
    } else {
        None
    }
}

fn mul_constant(g: &mut Aig, a: &[L], constant: &[L]) -> Bits {
    if factorable_data(a)
        && let Some((small, other, correction)) = constant_factors(constant)
    {
        let first = self::small(a.len(), small);
        let second = self::small(a.len(), other);
        let intermediate = mul_constant_unfactored(g, a, &first);
        let product = mul_constant_unfactored(g, &intermediate, &second);
        return correct_product(g, product, a, correction);
    }
    mul_constant_unfactored(g, a, constant)
}

// Estimate active carry columns before any data-dependent row sharing.
fn constant_work(value: u64, width: usize) -> usize {
    if value == 0 {
        return 0;
    }
    if width == 64 {
        // Nonadjacent signed digits from parallel bit operations. Truncating the
        // addition discards exactly the carry which vanishes modulo 2^64.
        let half = value >> 1;
        let sum = value.wrapping_add(half);
        let changed = sum ^ half;
        let positive = sum & changed;
        let negative = half & changed;
        let digits = positive | negative;
        let highest = 63 - digits.leading_zeros();
        let initial_negative = negative >> highest & 1 != 0;
        let (columns, free) =
            if digits.count_ones() + u32::from(initial_negative) >= value.count_ones() {
                (value, 64 - value.trailing_zeros() as usize)
            } else {
                (
                    digits,
                    if initial_negative {
                        0
                    } else {
                        64 - highest as usize
                    },
                )
            };
        return weighted_columns(columns) - free;
    }
    let mut carry = false;
    let mut digits = 0;
    let mut signed_work = 0;
    let mut last = (0, false);
    let mut ordinary_work = 0;
    for i in 0..width {
        let bit = value >> i & 1 != 0;
        if bit {
            ordinary_work += width - i;
        }
        match usize::from(bit) + usize::from(carry) {
            0 => carry = false,
            2 => carry = true,
            _ => {
                let negative = i + 1 < width && value >> (i + 1) & 1 != 0;
                digits += 1;
                signed_work += width - i;
                last = (i, negative);
                carry = negative;
            }
        }
    }
    if digits + usize::from(last.1) >= value.count_ones() as usize {
        ordinary_work - (width - value.trailing_zeros() as usize)
    } else {
        signed_work - if last.1 { 0 } else { width - last.0 }
    }
}

fn weighted_columns(mut columns: u64) -> usize {
    let mut work = 0;
    while columns != 0 {
        work += 64 - columns.trailing_zeros() as usize;
        columns &= columns - 1;
    }
    work
}

// Factoring can expand narrow or highly correlated data. Keep the existing
// representation unless the width is in `32..=64`, the low bit is variable,
// the highest bit is not known zero, and at least half the word consists of
// distinct nonconstant literals.
fn factorable_data(data: &[L]) -> bool {
    let w = data.len();
    if !(32..=64).contains(&w) || data[0] <= TRUE || data[w - 1] == FALSE {
        return false;
    }
    let need = w / 2;
    let mut unique = [FALSE; 32];
    let mut len = 0;
    for &bit in data {
        let bit = bit & !1;
        if bit != FALSE && !unique[..len].contains(&bit) {
            unique[len] = bit;
            len += 1;
            if len == need {
                return true;
            }
        }
    }
    false
}

fn correct_product(g: &mut Aig, product: Bits, source: &[L], correction: i8) -> Bits {
    match correction {
        1 => add(g, &product, source),
        -1 => sub(g, &product, source),
        _ => product,
    }
}

fn constant_factors(constant: &[L]) -> Option<(u64, u64, i8)> {
    let width = constant.len();
    if !(32..=64).contains(&width) || constant[0] != TRUE {
        return None;
    }
    let mask = u64::MAX >> (64 - width);
    let value = constant.iter().enumerate().try_fold(0u64, |v, (i, &bit)| {
        (bit <= TRUE).then_some(v | (u64::from(bit == TRUE) << i))
    })?;
    let original = constant_work(value, width);
    if original <= 2 * width {
        return None;
    }
    let mut best = original;
    let mut factors = None;
    // Each factor * other + correction equals value modulo 2^width. A fixed
    // 381-candidate search permits two multiplication stages and one correction,
    // without recursion. Exact factorizations win ties and need no correction.
    // Newton steps double the inverse's correct bit count from one to 64.
    for factor in (3u64..256).step_by(2) {
        let mut inverse = 1u64;
        for _ in 0..6 {
            inverse = inverse.wrapping_mul(2u64.wrapping_sub(factor.wrapping_mul(inverse)));
        }
        let first_work = constant_work(factor, width);
        for correction in [0i8, 1, -1] {
            let adjusted = value.wrapping_add_signed(-i64::from(correction)) & mask;
            let other = adjusted.wrapping_mul(inverse) & mask;
            let correction_work = match correction {
                // The even product's low zeros copy the source without carrying.
                1 if other != 0 => width - (other.trailing_zeros() as usize).min(width),
                0 => 0,
                _ => width,
            };
            let work = first_work + constant_work(other, width) + correction_work;
            if work < best
                || (work == best
                    && correction == 0
                    && factors.is_some_and(|(_, _, previous)| previous != 0))
            {
                best = work;
                factors = Some((factor, other, correction));
            }
        }
    }
    if best * 10 <= original * 9 {
        factors
    } else {
        None
    }
}

fn mul_constant_unfactored(g: &mut Aig, a: &[L], constant: &[L]) -> Bits {
    let mut carry = false;
    let mut digits = Vec::new();
    for (i, &bit) in constant.iter().enumerate() {
        match u8::from(bit == TRUE) + u8::from(carry) {
            0 => carry = false,
            2 => carry = true,
            _ => {
                let negative = constant.get(i + 1) == Some(&TRUE);
                digits.push((i, negative));
                carry = negative;
            }
        }
    }
    // A carry out of the word vanishes modulo 2^w. The initial negative row needs a
    // negation, whereas the initial positive row is free.
    let signed = digits.len() + usize::from(digits.last().is_some_and(|&(_, neg)| neg))
        < constant.iter().filter(|&&bit| bit == TRUE).count();
    if (16..=64).contains(&a.len()) && digits.len() >= 6 {
        let variables = a.iter().filter(|&&bit| bit > TRUE).count();
        // A masked word with a dense fixed bias and just a few variable bits
        // needs only one conditional constant row per such bit, not one
        // symbolic row per coefficient digit.
        if (1..=8).contains(&variables)
            && 2 * variables <= digits.len()
            && a.iter().filter(|&&bit| bit == TRUE).count() * 2 >= a.len()
        {
            return mul_sparse_biased(g, a, constant);
        }
        // Group pairs only in the representation we would actually emit.
        if variables * 4 >= a.len() * 3 {
            if !signed {
                digits.clear();
                digits.extend(
                    constant
                        .iter()
                        .enumerate()
                        .filter_map(|(i, &bit)| (bit == TRUE).then_some((i, false))),
                );
            }
            if let Some(product) = mul_repeated_pair(g, a, &digits) {
                return product;
            }
        }
    }
    let mut acc = vec![FALSE; a.len()];
    if signed {
        for (shift, negative) in digits.into_iter().rev() {
            accumulate_product_row(g, &mut acc[shift..], a.iter().copied(), negative);
        }
    } else {
        let mut shifts = constant
            .iter()
            .enumerate()
            .filter_map(|(i, &bit)| (bit == TRUE).then_some(i));
        if let Some(first) = shifts.next() {
            acc[first..].copy_from_slice(&a[..a.len() - first]);
        }
        for shift in shifts {
            accumulate_product_row(g, &mut acc[shift..], a.iter().copied(), false);
        }
    }
    acc
}

// Write D = fixed + Σ bit[i]·2^i. The first variable selects between
// two constant products, so no adder is needed for either it or the bias.
// Native wrapping arithmetic also gives the right low bits for widths < 64.
fn mul_sparse_biased(g: &mut Aig, data: &[L], constant: &[L]) -> Bits {
    let fixed_word = |bits: &[L]| {
        bits.iter()
            .enumerate()
            .fold(0u64, |v, (i, &bit)| v | (u64::from(bit == TRUE) << i))
    };
    let k = fixed_word(constant);
    let bias = fixed_word(data).wrapping_mul(k);
    let mut rows = data.iter().enumerate().filter(|&(_, &bit)| bit > TRUE);
    let (first, &selector) = rows.next().expect("nonempty sparse source");
    let alternate = bias.wrapping_add(k << first);
    let mut acc: Bits = (0..data.len())
        .map(|i| {
            let low = (bias >> i & 1) as L;
            if (alternate ^ bias) >> i & 1 == 0 {
                low
            } else {
                selector ^ low
            }
        })
        .collect();
    for (shift, &selector) in rows {
        let row = constant
            .iter()
            .map(|&k| if k == TRUE { selector } else { FALSE });
        accumulate_product_row(g, &mut acc[shift..], row, false);
    }
    acc
}

// Add or subtract the row at this shift modulo the active suffix width. Bits
// below the shift stay untouched, and the carry out of its top bit is dead.
fn accumulate_product_row(
    g: &mut Aig,
    acc: &mut [L],
    row: impl Iterator<Item = L>,
    negative: bool,
) {
    let n = acc.len();
    let mask = u32::from(negative);
    let mut carry = mask;
    for (j, (sum, bit)) in acc.iter_mut().zip(row).enumerate() {
        let prev = *sum;
        let bit = bit ^ mask;
        if j + 1 == n {
            let parity = g.xor_phase(prev, bit);
            *sum = g.xor_phase(parity, carry);
        } else {
            let parity = g.xor(prev, bit);
            *sum = g.xor(parity, carry);
            carry = g.maj(prev, bit, carry);
        }
    }
}

// For a fixed gap d, adjacent digits ±2^i and ±2^(i+d) are a
// shifted copy of (2^d ± 1), with the sign of the higher digit. Find
// non-overlapping occurrences of each small pair in one pass. Its first
// use pays for forming that multiple; only later uses count as savings.
fn mul_repeated_pair(g: &mut Aig, a: &[L], digits: &[(usize, bool)]) -> Option<Bits> {
    const GAPS: usize = 8;
    let w = a.len();
    let mut pairs = [0u64; GAPS * 2];
    let mut saved = [0usize; GAPS * 2];
    for pair in digits.windows(2) {
        let (lo, neg_lo) = pair[0];
        let (hi, neg_hi) = pair[1];
        let gap = hi - lo;
        if gap > GAPS {
            continue;
        }
        let key = 2 * (gap - 1) + usize::from(neg_lo != neg_hi);
        let ends = &mut pairs[key];
        if *ends & (1 << lo) == 0 {
            if *ends != 0 {
                saved[key] += w - hi;
            }
            *ends |= 1 << hi;
        }
    }
    let (key, &savings) = saved.iter().enumerate().max_by_key(|&(_, n)| n)?;
    // Don't trade a tiny top-bit row for a change in carry topology.
    if savings < w / 2 {
        return None;
    }
    let ends = pairs[key];
    let gap = key / 2 + 1;
    let first_lo = ends.trailing_zeros() as usize - gap;
    let n = w - first_lo;
    let mut multiple = vec![FALSE; n];
    multiple[gap..].copy_from_slice(&a[..n - gap]);
    accumulate_product_row(g, &mut multiple, a.iter().copied(), key % 2 != 0);

    // Accumulate from the highest term. Only write the active suffix of a
    // row; no padded copies, and no gates for discarded high output bits.
    let mut acc = vec![FALSE; w];
    let mut i = digits.len();
    while i != 0 {
        i -= 1;
        let (hi, negative) = digits[i];
        let (shift, row) = if ends & (1 << hi) != 0 {
            i -= 1;
            (hi - gap, multiple.as_slice())
        } else {
            (hi, a)
        };
        accumulate_product_row(g, &mut acc[shift..], row.iter().copied(), negative);
    }
    Some(acc)
}

fn mul_wallace(g: &mut Aig, a: &[L], b: &[L]) -> Bits {
    let w = a.len();
    if w == 0 {
        return Vec::new();
    }
    let a_active = a.iter().filter(|&&l| l != FALSE).count();
    let b_active = b.iter().filter(|&&l| l != FALSE).count();
    let (cand, mult) = if a_active < b_active { (b, a) } else { (a, b) };
    let mut rows = Vec::with_capacity(a_active.min(b_active));
    for (i, &mi) in mult.iter().enumerate() {
        if mi == FALSE {
            continue;
        }
        let mut part = vec![FALSE; w];
        let mut any = false;
        for j in 0..w - i {
            let bit = g.and(cand[j], mi);
            part[i + j] = bit;
            any |= bit != FALSE;
        }
        if any {
            rows.push(part);
        }
    }
    if rows.is_empty() {
        return vec![FALSE; w];
    }
    sum_csa(g, &rows, 0)
}

#[cfg(test)]
fn mul_rows(g: &mut Aig, a: &[L], b: &[L]) -> Bits {
    let w = a.len();
    let mut acc = vec![FALSE; w];
    for (i, &bi) in b.iter().enumerate() {
        if bi == FALSE {
            continue;
        }
        let mut part = vec![FALSE; w];
        for j in 0..w - i {
            part[i + j] = g.and(a[j], bi);
        }
        acc = add(g, &acc, &part);
    }
    acc
}

/// A modular product with column compression and one final carry-propagating addition.
/// Constant rows use signed digits when this reduces the number of partial products.
/// Negative rows are complemented only above their shift and receive the corresponding
/// two's-complement correction bit. Eligible constant factors use two compression stages
/// with an optional final source addition or subtraction.
/// The carry out of the word is discarded.
pub fn mul_carry_save(g: &mut Aig, a: &[L], b: &[L]) -> Bits {
    if let Some((bit, data)) = binary_factor(a, b) {
        return data.iter().map(|&value| g.and(bit, value)).collect();
    }
    let constant = if b.iter().all(|&l| l <= TRUE) {
        Some((a, b))
    } else if a.iter().all(|&l| l <= TRUE) {
        Some((b, a))
    } else {
        None
    };
    if let Some((data, constant)) = constant
        && factorable_data(data)
        && let Some((small, other, correction)) = constant_factors(constant)
    {
        let first = self::small(data.len(), small);
        let second = self::small(data.len(), other);
        let intermediate = mul_carry_save_unfactored(g, data, &first);
        let product = mul_carry_save_unfactored(g, &intermediate, &second);
        return correct_product(g, product, data, correction);
    }
    mul_carry_save_unfactored(g, a, b)
}

fn mul_carry_save_unfactored(g: &mut Aig, a: &[L], b: &[L]) -> Bits {
    let w = a.len();
    let mut columns = vec![Vec::new(); w];
    let constant = if b.iter().all(|&l| l <= TRUE) {
        Some((a, b))
    } else if a.iter().all(|&l| l <= TRUE) {
        Some((b, a))
    } else {
        None
    };
    if let Some((data, constant)) = constant {
        let mut carry = false;
        let mut digits = Vec::new();
        for (i, &bit) in constant.iter().enumerate() {
            match u8::from(bit == TRUE) + u8::from(carry) {
                0 => carry = false,
                2 => carry = true,
                _ => {
                    let negative = constant.get(i + 1) == Some(&TRUE);
                    digits.push((i, negative));
                    carry = negative;
                }
            }
        }
        if digits.len() >= constant.iter().filter(|&&l| l == TRUE).count() {
            digits = constant
                .iter()
                .enumerate()
                .filter_map(|(i, &l)| (l == TRUE).then_some((i, false)))
                .collect();
        }
        for (shift, negative) in digits {
            if negative {
                columns[shift].push(TRUE);
            }
            for j in 0..w - shift {
                let bit = data[j] ^ u32::from(negative);
                if bit != FALSE {
                    columns[shift + j].push(bit);
                }
            }
        }
    } else {
        for (i, &bi) in b.iter().enumerate() {
            for j in 0..w - i {
                let bit = g.and(a[j], bi);
                if bit != FALSE {
                    columns[i + j].push(bit);
                }
            }
        }
    }
    let mut first = vec![FALSE; w];
    let mut second = vec![FALSE; w];
    for i in 0..w {
        // Consume older rows before new sums, avoiding a linear-depth chain within a
        // column. Carries from the previous column join its original partial products.
        let mut head = 0;
        while columns[i].len() - head > 2 {
            let (x, y, z) = (columns[i][head], columns[i][head + 1], columns[i][head + 2]);
            head += 3;
            if i + 1 == w {
                let xy = g.xor_phase(x, y);
                let sum = g.xor_phase(xy, z);
                if sum != FALSE {
                    columns[i].push(sum);
                }
            } else {
                let xy = g.xor(x, y);
                let sum = g.xor(xy, z);
                if sum != FALSE {
                    columns[i].push(sum);
                }
                let carry = maj_with_xor(g, x, y, z, xy);
                if carry != FALSE {
                    columns[i + 1].push(carry);
                }
            }
        }
        if let Some(&l) = columns[i].get(head) {
            first[i] = l;
        }
        if let Some(&l) = columns[i].get(head + 1) {
            second[i] = l;
        }
    }
    add_compact(g, &first, &second)
}

/// Quotient and remainder of unsigned division; by zero, all ones and `a` (restoring division
/// gives exactly that).
pub fn udivrem(g: &mut Aig, a: &[L], b: &[L]) -> (Bits, Bits) {
    let w = a.len();
    if a == b {
        // x / x is 1 for nonzero x and all ones for zero. Its low
        // bit is always set. The remainder is zero in both cases.
        let mut quotient = vec![g.or_all(a) ^ 1; w];
        if let Some(low) = quotient.first_mut() {
            *low = TRUE;
        }
        return (quotient, vec![FALSE; w]);
    }
    if let [TRUE, upper, rest @ ..] = b
        && b.len() == w
        && rest.iter().all(|bit| bit == upper)
    {
        // A divisor of one returns the dividend and zero. Division
        // by the unsigned maximum can yield one only at that maximum.
        if *upper == FALSE {
            return (a.to_vec(), vec![FALSE; w]);
        }
        let full = g.and_all(a);
        let one = g.and(*upper, full);
        let keep = g.and(*upper, full ^ 1);
        let mut q: Bits = a.iter().map(|&bit| g.and(bit, *upper ^ 1)).collect();
        q[0] = g.or(q[0], one);
        let r = a.iter().map(|&bit| g.and(bit, keep)).collect();
        return (q, r);
    }
    let mut r: Bits = vec![FALSE; w + 1];
    let mut nb = not(g, b);
    nb.push(TRUE);
    let mut q = vec![FALSE; w];
    for i in (0..w).rev() {
        // r = r·2 + a_i (w + 1 bits suffice: r < b ≤ 2^w − 1 before the shift).
        let mut shifted = Vec::with_capacity(w + 1);
        shifted.push(a[i]);
        shifted.extend_from_slice(&r[..w]);
        // Single subtraction: carry out is 1 iff shifted >= bw; low bits are shifted - bw.
        let (diff, ge) = add_carry(g, &shifted, &nb, TRUE);
        r = mux(g, ge, &diff, &shifted);
        q[i] = ge;
        if g.refused_gate() {
            // The caller discards the whole operation, including these partial outputs.
            break;
        }
    }
    r.truncate(w);
    (q, r)
}

/// `|a|` and whether `a` is negative.
fn abs(g: &mut Aig, a: &[L]) -> (Bits, L) {
    let s = *a.last().unwrap_or(&FALSE);
    let n = neg(g, a);
    (mux(g, s, &n, a), s)
}

/// Signed division truncating toward zero, SMT-LIB's (by zero: 1 for a negative dividend, −1
/// otherwise).
pub fn sdiv(g: &mut Aig, a: &[L], b: &[L]) -> Bits {
    sdiv_by(g, a, b, udivrem)
}

/// Signed remainder with the dividend's sign (by zero: the dividend).
pub fn srem(g: &mut Aig, a: &[L], b: &[L]) -> Bits {
    srem_by(g, a, b, udivrem)
}

/// [`sdiv`] with `divide` for the unsigned division of the absolute values.
pub(super) fn sdiv_by(
    g: &mut Aig,
    a: &[L],
    b: &[L],
    divide: impl FnOnce(&mut Aig, &[L], &[L]) -> (Bits, Bits),
) -> Bits {
    let (ua, sa) = abs(g, a);
    let (ub, sb) = abs(g, b);
    let (q, _) = divide(g, &ua, &ub);
    let differ = g.xor(sa, sb);
    let nq = neg(g, &q);
    mux(g, differ, &nq, &q)
}

/// [`srem`] with `divide` for the unsigned division of the absolute values.
pub(super) fn srem_by(
    g: &mut Aig,
    a: &[L],
    b: &[L],
    divide: impl FnOnce(&mut Aig, &[L], &[L]) -> (Bits, Bits),
) -> Bits {
    let (ua, sa) = abs(g, a);
    let (ub, _) = abs(g, b);
    let (_, r) = divide(g, &ua, &ub);
    let nr = neg(g, &r);
    mux(g, sa, &nr, &r)
}

/// Whether the count `s` is at least `w` (as an unsigned number).
fn at_least(g: &mut Aig, s: &[L], w: usize) -> L {
    let k = small(s.len(), w as u64);
    if s.len() < 64 && (w as u64) >> s.len() != 0 {
        return FALSE;
    }
    ult(g, s, &k) ^ 1
}

/// A shift by a variable count: `fill` for bits shifted in (`FALSE`, or the sign), `left` for
/// the direction. Counts of at least `w` give all fill.
pub fn shift(g: &mut Aig, a: &[L], s: &[L], left: bool, fill: L) -> Bits {
    let w = a.len();
    let mut cur = a.to_vec();
    let mut k = 0;
    while (1usize << k) < w && k < s.len() {
        let amt = 1usize << k;
        let moved: Bits = (0..w)
            .map(|i| {
                if left {
                    if i >= amt { cur[i - amt] } else { FALSE }
                } else if i + amt < w {
                    cur[i + amt]
                } else {
                    fill
                }
            })
            .collect();
        cur = mux(g, s[k], &moved, &cur);
        k += 1;
    }
    let over = at_least(g, s, w);
    let all = vec![if left { FALSE } else { fill }; w];
    let mut result = mux(g, over, &all, &cur);
    fold_shift_correlations(a, s, left, fill, &mut result);
    result
}

// A small shift count can share literals with the shifted word. Enumerate only the count's
// Boolean support, treating all other data bits as opaque: fold an output only when every
// count assignment makes it a constant or one of those literals. In particular, the high
// bits of (x >> j) >> (x >> m) can be zero even though a plain barrel shifter misses this.
fn fold_shift_correlations(a: &[L], s: &[L], left: bool, fill: L, result: &mut Bits) {
    let mut selectors = [FALSE; 4];
    let mut len = 0;
    for &l in s.iter().filter(|&&l| l > TRUE) {
        let base = l & !1;
        if !selectors[..len].contains(&base) {
            if len == selectors.len() {
                return;
            }
            selectors[len] = base;
            len += 1;
        }
    }
    if len == 0
        || !a
            .iter()
            .chain(core::iter::once(&fill))
            .any(|&l| l > TRUE && selectors[..len].contains(&(l & !1)))
    {
        return;
    }
    let value = |l: L, assignment: usize| -> Option<bool> {
        if l <= TRUE {
            return Some(l == TRUE);
        }
        let bit = selectors[..len].iter().position(|&s| s == l & !1)?;
        Some((assignment >> bit & 1 == 1) ^ (l & 1 != 0))
    };
    let assignments = 1usize << len;
    let mut counts = [0usize; 16];
    for (assignment, count) in counts.iter_mut().enumerate().take(assignments) {
        for (bit, &l) in s.iter().enumerate() {
            if value(l, assignment) == Some(true) {
                if bit >= usize::BITS as usize || (1usize << bit) >= a.len() {
                    *count = a.len();
                    break;
                }
                *count |= 1usize << bit;
            }
        }
    }
    let all = (1u32 << assignments) - 1;
    for (bit, output) in result.iter_mut().enumerate() {
        let mut table = 0u32;
        let mut complete = true;
        for (assignment, &count) in counts.iter().enumerate().take(assignments) {
            let source = if left {
                bit.checked_sub(count).map_or(FALSE, |i| a[i])
            } else {
                a.get(bit + count).copied().unwrap_or(fill)
            };
            let Some(v) = value(source, assignment) else {
                complete = false;
                break;
            };
            table |= u32::from(v) << assignment;
        }
        if !complete {
            continue;
        }
        if table == 0 || table == all {
            *output = if table == 0 { FALSE } else { TRUE };
        } else {
            for (i, &selector) in selectors.iter().enumerate().take(len) {
                let positive =
                    (0..assignments).fold(0u32, |mask, j| mask | (u32::from(j >> i & 1 == 1) << j));
                if table == positive || table == positive ^ all {
                    *output = selector ^ u32::from(table != positive);
                    break;
                }
            }
        }
    }
}

/// A rotation by `s mod w`.
pub fn rotate(g: &mut Aig, a: &[L], s: &[L], left: bool) -> Bits {
    let w = a.len();
    if w <= 1 {
        return a.to_vec();
    }
    // The count modulo w.
    let r = if w.is_power_of_two() {
        let k = w.trailing_zeros() as usize;
        let mut r: Bits = s.iter().copied().take(k).collect();
        r.resize(k.max(1), FALSE);
        r
    } else {
        // Maintain an accumulator in `[0, w)` of `bw + 1` bits (`w < 2^bw`, so `acc + term < 2w < 2^(bw+1)`).
        let bw = (usize::BITS - w.leading_zeros()) as usize;
        let wk = small(bw + 1, w as u64);
        let mut acc = vec![FALSE; bw + 1];
        let mut weight = 1u64 % (w as u64);
        for &si in s {
            if si != FALSE && weight != 0 {
                let term: Bits = (0..bw + 1)
                    .map(|j| if (weight >> j) & 1 == 1 { si } else { FALSE })
                    .collect();
                let sum = add(g, &acc, &term);
                let ge = ult(g, &sum, &wk) ^ 1;
                let diff = sub(g, &sum, &wk);
                acc = mux(g, ge, &diff, &sum);
            }
            weight = (weight * 2) % (w as u64);
        }
        acc.truncate(bw);
        acc
    };
    let mut cur = a.to_vec();
    for (k, &bit) in r.iter().enumerate() {
        if k >= 64 || (1u64 << k) as usize >= w {
            break;
        }
        let amt = (1usize << k) % w;
        if amt == 0 || bit == FALSE {
            continue;
        }
        let moved: Bits = (0..w)
            .map(|i| {
                if left {
                    cur[(i + w - amt) % w]
                } else {
                    cur[(i + amt) % w]
                }
            })
            .collect();
        cur = mux(g, bit, &moved, &cur);
    }
    cur
}

/// The number of set bits of `bits`, in `w` bits.
pub fn count(g: &mut Aig, bits: &[L], w: usize) -> Bits {
    if w == 0 {
        return Vec::new();
    }
    if bits.is_empty() {
        return vec![FALSE; w];
    }
    // Adder tree at the minimum width each level can reach (1, 2, 3, ... bits),
    // zero-extending to `w` once at the end.
    let mut vals: Vec<Bits> = bits.iter().map(|&b| vec![b]).collect();
    while vals.len() > 1 {
        let mut next = Vec::with_capacity(vals.len().div_ceil(2));
        for pair in vals.chunks(2) {
            if pair.len() == 2 {
                if pair[0].len() < w {
                    let (mut sum, carry) = add_carry(g, &pair[0], &pair[1], FALSE);
                    sum.push(carry);
                    next.push(sum);
                } else {
                    next.push(add(g, &pair[0], &pair[1]));
                }
            } else {
                let mut v = pair[0].clone();
                if v.len() < w {
                    v.push(FALSE);
                }
                next.push(v);
            }
        }
        vals = next;
    }
    let mut res = vals.pop().unwrap_or_default();
    res.resize(w, FALSE);
    res
}

pub fn popcnt(g: &mut Aig, a: &[L]) -> Bits {
    count(g, a, a.len())
}

/// Balanced carry-free parity (`XOR` of all bits of `a`), using at most `a.len() - 1` XOR gates.
pub fn parity(g: &mut Aig, a: &[L]) -> L {
    let mut cur: Vec<L> = a.iter().copied().filter(|&l| l != FALSE).collect();
    if cur.is_empty() {
        return FALSE;
    }
    while cur.len() > 1 {
        let mut next = Vec::with_capacity(cur.len().div_ceil(2));
        for pair in cur.chunks(2) {
            if pair.len() == 2 {
                next.push(g.xor_phase(pair[0], pair[1]));
            } else {
                next.push(pair[0]);
            }
        }
        cur = next;
    }
    cur[0]
}

/// Leading zeros: the number of prefixes (from the top) that are all zero.
pub fn clz(g: &mut Aig, a: &[L]) -> Bits {
    let mut flags = Vec::with_capacity(a.len());
    let mut all_zero = TRUE;
    for &b in a.iter().rev() {
        all_zero = g.and(all_zero, b ^ 1);
        flags.push(all_zero);
    }
    count(g, &flags, a.len())
}

pub fn ctz(g: &mut Aig, a: &[L]) -> Bits {
    let mut flags = Vec::with_capacity(a.len());
    let mut all_zero = TRUE;
    for &b in a {
        all_zero = g.and(all_zero, b ^ 1);
        flags.push(all_zero);
    }
    count(g, &flags, a.len())
}

pub fn bswap(a: &[L]) -> Bits {
    let w = a.len();
    (0..w).map(|k| a[(w / 8 - 1 - k / 8) * 8 + k % 8]).collect()
}

pub fn bitrev(a: &[L]) -> Bits {
    a.iter().rev().copied().collect()
}

/// The high half of the full product (sign or zero extended to twice the width).
pub fn mulhi(g: &mut Aig, a: &[L], b: &[L], signed: bool) -> Bits {
    mulhi_impl(g, a, b, signed, a.len() >= 8)
}

/// [`mulhi`], compressing columns before one final carry-propagating addition.
pub fn mulhi_carry_save(g: &mut Aig, a: &[L], b: &[L], signed: bool) -> Bits {
    mulhi_impl(g, a, b, signed, true)
}

fn mulhi_impl(g: &mut Aig, a: &[L], b: &[L], signed: bool, carry_save: bool) -> Bits {
    let w = a.len();
    if w <= 1 {
        // For w = 1: unsigned 1 * 1 = 1 (high bit 0), signed (-1) * (-1) = +1 = 0b01 (high bit 0).
        return vec![FALSE; w];
    }
    // Multiplication by a constant benefits from signed-digit recoding (and factoring) at width 2w.
    if a.iter().all(|&l| l <= TRUE) || b.iter().all(|&l| l <= TRUE) {
        let mut a2 = a.to_vec();
        let mut b2 = b.to_vec();
        let fa = if signed { a[w - 1] } else { FALSE };
        let fb = if signed { b[w - 1] } else { FALSE };
        a2.resize(2 * w, fa);
        b2.resize(2 * w, fb);
        let p = if carry_save {
            mul_carry_save(g, &a2, &b2)
        } else {
            mul(g, &a2, &b2)
        };
        return p[w..].to_vec();
    }
    // Exact w × w partial-product array (Baugh–Wooley for signed): w² AND gates instead of 4w².
    let tw = 2 * w;
    if carry_save {
        let mut columns = vec![Vec::new(); tw];
        if signed {
            columns[w].push(TRUE);
            columns[tw - 1].push(TRUE);
        }
        for (j, &bj) in b.iter().enumerate() {
            for (i, &ai) in a.iter().enumerate() {
                let neg_term = signed && ((i == w - 1) != (j == w - 1));
                let pp = g.and(ai, bj) ^ u32::from(neg_term);
                if pp != FALSE {
                    columns[i + j].push(pp);
                }
            }
        }
        let mut first = vec![FALSE; tw];
        let mut second = vec![FALSE; tw];
        for i in 0..tw {
            let mut head = 0;
            while columns[i].len() - head > 2 {
                let (x, y, z) = (columns[i][head], columns[i][head + 1], columns[i][head + 2]);
                head += 3;
                let sum = if i + 1 == tw {
                    let xy = g.xor_phase(x, y);
                    g.xor_phase(xy, z)
                } else {
                    let xy = g.xor(x, y);
                    g.xor(xy, z)
                };
                if sum != FALSE {
                    columns[i].push(sum);
                }
                if i + 1 < tw {
                    let carry = g.maj(x, y, z);
                    if carry != FALSE {
                        columns[i + 1].push(carry);
                    }
                }
            }
            if let Some(&l) = columns[i].get(head) {
                first[i] = l;
            }
            if let Some(&l) = columns[i].get(head + 1) {
                second[i] = l;
            }
        }
        let p = add(g, &first, &second);
        return p[w..].to_vec();
    }
    let mut acc = vec![FALSE; tw];
    if signed {
        acc[w] = TRUE;
        acc[tw - 1] = TRUE;
    }
    for (j, &bj) in b.iter().enumerate() {
        if !signed && bj == FALSE {
            continue;
        }
        let mut part = vec![FALSE; tw];
        let mut any = false;
        for (i, &ai) in a.iter().enumerate() {
            let neg_term = signed && ((i == w - 1) != (j == w - 1));
            let pp = g.and(ai, bj) ^ u32::from(neg_term);
            part[i + j] = pp;
            any |= pp != FALSE;
        }
        if any {
            acc = add(g, &acc, &part);
        }
    }
    acc[w..].to_vec()
}

/// Precomputes the `ceil(log2(w))` stages of right-shift routing switches for mask `m`.
/// In stage `s` (`step = 1 << s`), `switches[s][i]` is true iff the active bit at `i`
/// moves right to `i - step`.
fn route_switches(g: &mut Aig, m: &[L]) -> Vec<Bits> {
    let w = m.len();
    if w <= 1 {
        return Vec::new();
    }
    let stages = (usize::BITS - (w - 1).leading_zeros()) as usize;
    // z[i] = count of zeros in m[0..i] (fits in `stages` bits since z[i] <= i < w <= 2^stages).
    let mut shift: Vec<Bits> = Vec::with_capacity(w);
    let mut cur = vec![FALSE; stages];
    shift.push(cur.clone());
    for &mi in &m[..w - 1] {
        let mut carry = mi ^ 1;
        let mut next = Vec::with_capacity(stages);
        for &bit in &cur {
            next.push(g.xor(bit, carry));
            carry = g.and(bit, carry);
        }
        cur = next;
        shift.push(cur.clone());
    }
    let mut active: Bits = m.to_vec();
    let mut switches = Vec::with_capacity(stages);
    for s in 0..stages {
        let step = 1usize << s;
        let move_s: Bits = (0..w)
            .map(|i| {
                if i < step {
                    FALSE
                } else {
                    g.and(active[i], shift[i][s])
                }
            })
            .collect();
        if s + 1 < stages {
            let mut next_active = Vec::with_capacity(w);
            let mut next_shift = Vec::with_capacity(w);
            for i in 0..w {
                let stay = g.and(active[i], shift[i][s] ^ 1);
                let move_in = if i + step < w {
                    move_s[i + step]
                } else {
                    FALSE
                };
                next_active.push(g.or(stay, move_in));
                let mut ns = vec![FALSE; stages];
                if i + step < w {
                    for t in s + 1..stages {
                        ns[t] = g.mux(move_in, shift[i + step][t], shift[i][t]);
                    }
                } else {
                    ns[s + 1..stages].copy_from_slice(&shift[i][s + 1..stages]);
                }
                next_shift.push(ns);
            }
            active = next_active;
            shift = next_shift;
        }
        switches.push(move_s);
    }
    switches
}

/// Parallel bit deposit: bit `i` of the result is `m_i ∧ x_{c_i}`, `c_i` the number of set bits
/// of `m` below `i`.
pub fn pdep(g: &mut Aig, x: &[L], m: &[L]) -> Bits {
    let w = x.len();
    if m.iter().all(|&l| l <= TRUE) {
        // Constant mask: pure zero-gate wire permutation.
        let mut out = vec![FALSE; w];
        let mut j = 0;
        for (i, &mi) in m.iter().take(w).enumerate() {
            if mi == TRUE {
                out[i] = x[j];
                j += 1;
            }
        }
        return out;
    }
    let switches = route_switches(g, m);
    let mut val: Bits = x.to_vec();
    for (s, move_s) in switches.iter().enumerate().rev() {
        let step = 1usize << s;
        let mut next = Vec::with_capacity(w);
        for i in 0..w {
            if i >= step {
                next.push(g.mux(move_s[i], val[i - step], val[i]));
            } else {
                next.push(val[i]);
            }
        }
        val = next;
    }
    (0..w).map(|i| g.and(m[i], val[i])).collect()
}

/// Parallel bit extract: bit `j` of the result is the OR over `i` of `x_i ∧ m_i ∧ (c_i = j)`.
pub fn pext(g: &mut Aig, x: &[L], m: &[L]) -> Bits {
    let w = x.len();
    if m.iter().all(|&l| l <= TRUE) {
        // Constant mask: pure zero-gate wire permutation.
        let mut out = vec![FALSE; w];
        let mut j = 0;
        for (i, &mi) in m.iter().take(w).enumerate() {
            if mi == TRUE {
                out[j] = x[i];
                j += 1;
            }
        }
        return out;
    }
    let mut val: Bits = (0..w).map(|i| g.and(x[i], m[i])).collect();
    let switches = route_switches(g, m);
    for (s, move_s) in switches.iter().enumerate() {
        let step = 1usize << s;
        let mut next = Vec::with_capacity(w);
        for i in 0..w {
            let stay = g.and(val[i], move_s[i] ^ 1);
            let from = if i + step < w {
                g.and(val[i + step], move_s[i + step])
            } else {
                FALSE
            };
            next.push(g.or(stay, from));
        }
        val = next;
    }
    val
}

#[cfg(test)]
#[path = "tests/constant_factors.rs"]
mod constant_factors_tests;
