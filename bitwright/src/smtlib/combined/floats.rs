//! Floats and the reals they stand for. Both ways between them are functions the search
//! knows nothing of: where a candidate gets one wrong it is told between which reals or
//! floats the result lies. The bounds are exact, so what is told settles the neighborhood
//! of the candidate, not only its point.

use super::Stop;
use super::big::{Int, Rat};
use super::engine::{Engine, Relevant, Round};
use super::read::{number_of, rational_of};
use super::terms::{Id, Op, Sort};
use crate::fp::exact::Rational;
use crate::fp::{FpCmpOp, FpTest};
use crate::{BinOp, BitVec, CmpOpExt, Expr, FpFormat, RoundingMode, UnOp};

/// Lemmas about so many conversions in one round.
const MANY: usize = 16;

/// The float a real rounds to. `None` for formats whose numbers are too long to compute with.
pub(super) fn rounded(f: FpFormat, mode: RoundingMode, x: &Rat) -> Option<BitVec> {
    if x.is_zero() {
        return Some(f.zero(false));
    }
    let size = x.abs();
    let scale = i64::from(size.num().bits()) - i64::from(size.den().bits());
    let bias = (1i64 << (f.eb() - 1)) - 1;
    let near = if scale > bias + 2 {
        // Out of range, by how much does not matter.
        Rat::from(Int::power_of_two(u32::try_from(bias + 3).ok()?))
    } else {
        // Some bits more than the format has, and one for all the rest, round the same way.
        let digits = i64::from(f.sb()) + 4;
        let shift = (digits - scale).min(bias + digits);
        let power = Rat::from(Int::power_of_two(u32::try_from(shift.abs()).ok()?));
        let unit = if shift < 0 { power } else { power.recip() };
        let shifted = size.div(&unit);
        let whole = Rat::from(shifted.floor());
        let digits = if whole == shifted {
            whole
        } else {
            whole.add(&Rat::from(2).recip())
        };
        digits.mul(&unit)
    };
    let near = if x.is_negative() { near.neg() } else { near };
    rational_of(&near)?.round(f, mode)
}

fn is(f: FpFormat, t: FpTest, v: &BitVec) -> bool {
    f.test(t, v).expect("the format's width")
}

/// The next float up or down, over the infinities. `None` beyond them.
fn neighbor(f: FpFormat, v: &BitVec, up: bool) -> Option<BitVec> {
    let one = BitVec::wrapping_from_u64(f.width(), 1);
    if is(f, FpTest::Zero, v) {
        return Some(BitVec::bin_unchecked(BinOp::Or, &f.zero(!up), &one));
    }
    let away = up != v.msb();
    if is(f, FpTest::Infinite, v) && away {
        return None;
    }
    let op = if away { BinOp::Add } else { BinOp::Sub };
    Some(BitVec::bin_unchecked(op, v, &one))
}

/// The value of a float; of an infinity the one its place among the floats would have.
fn real(f: FpFormat, v: &BitVec) -> Option<Rat> {
    let value = |v: &BitVec| Rational::finite(f, v).map(|r| number_of(&r));
    if !is(f, FpTest::Infinite, v) {
        return value(v);
    }
    let last = neighbor(f, v, v.msb())?;
    let before = value(&neighbor(f, &last, v.msb())?)?;
    let last = value(&last)?;
    Some(last.add(&last.sub(&before)))
}

/// Where the reals end that round to a float or one below it.
struct Edge {
    at: Rat,
    /// Whether this real itself certainly does, and whether it possibly does. They differ
    /// halfway between two floats.
    surely: bool,
    maybe: bool,
}

fn upper(f: FpFormat, mode: RoundingMode, v: &BitVec) -> Option<Option<Edge>> {
    if is(f, FpTest::Infinite, v) && !v.msb() {
        return Some(None);
    }
    let value = real(f, v)?;
    let next = neighbor(f, v, true)?;
    let down = match mode {
        RoundingMode::Rtn => true,
        RoundingMode::Rtp => false,
        RoundingMode::Rtz => !value.is_negative(),
        _ => {
            let at = value.add(&real(f, &next)?).div(&Rat::from(2));
            return Some(Some(Edge {
                at,
                surely: false,
                maybe: true,
            }));
        }
    };
    Some(if !down {
        Some(Edge {
            at: value,
            surely: true,
            maybe: true,
        })
    } else if is(f, FpTest::Infinite, &next) {
        // Nothing rounds down to infinity.
        None
    } else {
        Some(Edge {
            at: real(f, &next)?,
            surely: false,
            maybe: false,
        })
    })
}

/// [`upper`] for the other direction, by the symmetry of all of it.
fn lower(f: FpFormat, mode: RoundingMode, v: &BitVec) -> Option<Option<Edge>> {
    let mirror = match mode {
        RoundingMode::Rtp => RoundingMode::Rtn,
        RoundingMode::Rtn => RoundingMode::Rtp,
        mode => mode,
    };
    let edge = upper(f, mirror, &f.neg(v).ok()?)?;
    Some(edge.map(|e| Edge {
        at: e.at.neg(),
        ..e
    }))
}

impl Engine<'_, '_> {
    /// Facts about conversions the candidate gets wrong.
    pub(super) fn floats(&mut self, relevant: &Relevant, round: &mut Round) -> Result<(), Stop> {
        for &t in &relevant.terms {
            if round.lemmas.len() >= MANY {
                break;
            }
            let term = self.store.get(t);
            match (&term.op, &*term.args) {
                (Op::FloatValue, &[x]) => self.float_value(t, x, round)?,
                (Op::Round, &[mode, x]) => self.rounding(t, mode, x, round)?,
                _ => {}
            }
        }
        Ok(())
    }

    fn up_to(&mut self, f: FpFormat, a: Expr, b: Expr) -> Result<Expr, Stop> {
        Ok(self.cx.fp_cmp(f, FpCmpOp::Le, a, b)?)
    }

    /// `r` is the real value of the float `x`.
    fn float_value(&mut self, r: Id, x: Id, round: &mut Round) -> Result<(), Stop> {
        let Sort::Float(f) = self.store.sort(x) else {
            unreachable!("a float")
        };
        let e = self.store.expr(self.cx, x)?;
        let v = self.word_value(e);
        if is(f, FpTest::Nan, &v) || is(f, FpTest::Infinite, &v) {
            return Ok(());
        }
        let (value, now) = (real(f, &v), self.column_value(r));
        self.budget.charge(16)?;
        if value.as_ref() == Some(&now) {
            return Ok(());
        }
        let nan = self.cx.fp_test(f, FpTest::Nan, e)?;
        let special = self.cx.fp_test(f, FpTest::Infinite, e)?;
        // The floats next to where the real is now.
        for up in [false, true] {
            let mode = if up {
                RoundingMode::Rtp
            } else {
                RoundingMode::Rtn
            };
            let Some(c) = rounded(f, mode, &now) else {
                continue;
            };
            let beyond = if up {
                self.at_most(r, &now, true)?
            } else {
                self.at_least(r, &now, true)?
            };
            let mut any = vec![nan, special, beyond];
            if !is(f, FpTest::Infinite, &c) {
                let c = self.cx.constant(&c)?;
                let (a, b) = if up { (c, e) } else { (e, c) };
                any.push(self.up_to(f, a, b)?);
            }
            round.lemma(any);
        }
        // And the real where the float is.
        if let Some(value) = value {
            let c = self.cx.constant(&v)?;
            let high = value > now;
            let (a, b) = if high { (c, e) } else { (e, c) };
            let side = self.up_to(f, a, b)?;
            let side = self.cx.un(UnOp::Not, side)?;
            let bound = if high {
                self.at_least(r, &value, false)?
            } else {
                self.at_most(r, &value, false)?
            };
            round.lemma(vec![nan, special, side, bound]);
        }
        Ok(())
    }

    /// `y` is the number `x` rounded to a float.
    fn rounding(&mut self, y: Id, mode: Id, x: Id, round: &mut Round) -> Result<(), Stop> {
        let Sort::Float(f) = self.store.sort(y) else {
            unreachable!("a float")
        };
        let (m, e) = (
            self.store.expr(self.cx, mode)?,
            self.store.expr(self.cx, y)?,
        );
        let (k, v, now) = (self.word_value(m), self.word_value(e), self.number_value(x));
        let which = RoundingMode::ALL.get(k.limbs()[0] as usize);
        let Some(&which) = which else {
            return Ok(());
        };
        self.budget.charge(16)?;
        let Some(c) = rounded(f, which, &now) else {
            return Ok(());
        };
        let k = self.cx.constant(&k)?;
        let same = self.cx.cmp(CmpOpExt::Eq, m, k)?;
        let other = self.cx.un(UnOp::Not, same)?;
        self.error(f, which, other, (y, e), x, &now, round)?;
        if c == v {
            return Ok(());
        }
        let result = self.cx.constant(&c)?;
        {
            let number = self.store.number(now, Sort::Real);
            let same = self.store.same(self.cx, x, number)?;
            let not = self.cx.un(UnOp::Not, same)?;
            let is = self.cx.cmp(CmpOpExt::Eq, e, result)?;
            round.lemma(vec![other, not, is]);
        }
        for up in [false, true] {
            let edge = |v: &BitVec| {
                if up {
                    upper(f, which, v)
                } else {
                    lower(f, which, v)
                }
            };
            // What rounds to this result or beyond it on one side.
            if let Some(edge) = edge(&c) {
                let (a, b) = if up { (e, result) } else { (result, e) };
                let mut any = vec![other, self.up_to(f, a, b)?];
                if let Some(edge) = edge {
                    any.push(if up {
                        self.at_least(x, &edge.at, edge.surely)?
                    } else {
                        self.at_most(x, &edge.at, edge.surely)?
                    });
                }
                round.lemma(any);
            }
            // And from where on the result can be what the candidate says.
            if !is(f, FpTest::Nan, &v)
                && let Some(Some(edge)) = edge(&v)
            {
                let v = self.cx.constant(&v)?;
                let (a, b) = if up { (e, v) } else { (v, e) };
                let side = self.up_to(f, a, b)?;
                let side = self.cx.un(UnOp::Not, side)?;
                let bound = if up {
                    self.at_most(x, &edge.at, !edge.maybe)?
                } else {
                    self.at_least(x, &edge.at, !edge.maybe)?
                };
                round.lemma(vec![other, side, bound]);
            }
        }
        Ok(())
    }

    /// How far apart a number and its float can be: less than the distance of floats of the
    /// number's size, or half of it. That goes for all numbers up to a power of two at once.
    #[allow(clippy::too_many_arguments)]
    fn error(
        &mut self,
        f: FpFormat,
        mode: RoundingMode,
        other: Expr,
        (y, e): (Id, Expr),
        x: Id,
        now: &Rat,
        round: &mut Round,
    ) -> Result<(), Stop> {
        let value = self.store.add(Op::FloatValue, &[y], Sort::Real);
        if self.column_of(value).is_none() {
            return Ok(());
        }
        let off = self.column_value(value).sub(now);
        let two = Rat::from(2);
        let bias = (1i64 << (f.eb() - 1)) - 1;
        let size = now.abs();
        let mut k = i64::from(size.num().bits()) - i64::from(size.den().bits());
        let power = |k: i64| {
            let p = Rat::from(Int::power_of_two(k.unsigned_abs() as u32));
            if k < 0 { p.recip() } else { p }
        };
        while size >= power(k) {
            k += 1;
        }
        // Among the smallest floats the distance stays the same.
        let k = k.max(2 - bias);
        if k > bias + 1 {
            return Ok(());
        }
        let end = power(k);
        let unit = power(k - i64::from(f.sb()));
        let zero = Rat::ZERO;
        let (low, high) = match mode {
            RoundingMode::Rtp => (zero, unit),
            RoundingMode::Rtn => (unit.neg(), zero),
            RoundingMode::Rtz => (unit.neg(), unit),
            _ => (unit.div(&two).neg(), unit.div(&two)),
        };
        let bound = if off > high {
            high
        } else if off < low {
            low
        } else {
            return Ok(());
        };
        let gap = [(value, Rat::ONE), (x, Rat::MINUS_ONE)];
        let gap = self.store.sum(&gap, Rat::ZERO, Sort::Real);
        let any = vec![
            other,
            self.cx.fp_test(f, FpTest::Infinite, e)?,
            self.at_least(x, &end, false)?,
            self.at_most(x, &end.neg(), false)?,
            if off > bound {
                self.at_most(gap, &bound, false)?
            } else {
                self.at_least(gap, &bound, false)?
            },
        ];
        round.lemma(any);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every edge is one: reals on either side of it round as it says, for all floats of a
    /// small format and all modes.
    #[test]
    fn edges_are_where_rounding_changes() {
        let f = FpFormat::new(3, 3).unwrap();
        let step = Rat::from(256).recip();
        let floats: Vec<BitVec> = (0..64)
            .map(|k| BitVec::wrapping_from_u64(f.width(), k))
            .filter(|v| !is(f, FpTest::Nan, v))
            .collect();
        for mode in RoundingMode::ALL {
            for v in &floats {
                let place = real(f, v).unwrap();
                let test = |edge: &Edge, up: bool| {
                    for k in [-1i64, 0, 1] {
                        let x = edge.at.add(&step.mul(&Rat::from(k)));
                        let y = real(f, &rounded(f, mode, &x).unwrap()).unwrap();
                        let inside = if up { y <= place } else { y >= place };
                        let side = if up { -k } else { k };
                        match side {
                            1 => assert!(inside, "{mode:?} {v:?} {x:?}"),
                            0 if edge.surely => assert!(inside),
                            0 if !edge.maybe => assert!(!inside),
                            0 => {}
                            _ => assert!(!inside, "{mode:?} {v:?} {x:?}"),
                        }
                    }
                };
                // Some modes never give an infinity.
                let given = |x: i64| rounded(f, mode, &Rat::from(x)).unwrap();
                if v == &f.inf(true) && given(-1000) != *v
                    || v == &f.inf(false) && given(1000) != *v
                {
                    continue;
                }
                if let Some(edge) = upper(f, mode, v).unwrap() {
                    test(&edge, true);
                }
                if let Some(edge) = lower(f, mode, v).unwrap() {
                    test(&edge, false);
                }
            }
        }
    }

    #[test]
    fn long_numbers_round_like_themselves() {
        let f = FpFormat::new(5, 11).unwrap();
        for (n, d) in [
            (1i64, 3i64),
            (2049, 1),
            (-65519, 1),
            (-65520, 1),
            (1, 1 << 40),
            (70001, 3),
        ] {
            let x = Rat::from(n).div(&Rat::from(d));
            let tiny = Rat::from(Int::power_of_two(3000)).recip();
            for mode in RoundingMode::ALL {
                let direct = rational_of(&x).unwrap().round(f, mode).unwrap();
                assert_eq!(rounded(f, mode, &x), Some(direct));
                // A little more changes nothing but ties and exact values.
                let more = rounded(f, mode, &x.add(&tiny)).unwrap();
                let near = Rat::from(1 << 60).recip();
                let direct = rational_of(&x.add(&near)).unwrap().round(f, mode).unwrap();
                assert_eq!(more, direct, "{n}/{d} {mode:?}");
            }
        }
    }
}
