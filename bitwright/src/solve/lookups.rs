//! Try concrete witnesses for repeated lookups in small literal tables.
//!
//! Pack consecutive indices into each input word. Independent fields
//! then exercise different entries in a single traversal. A miss does
//! not establish anything, including when every index has been visited.
//! Accept a candidate only after replaying every original assertion.

use super::{
    BitVec, Context, Deadline, Error, Expr, Model, Width, fit_declared, holds_with_arrays_until,
};
use crate::expr::OpCode;

fn packed(width: Width, bits: usize, next: &mut u64) -> BitVec {
    let mask = (1_u64 << bits) - 1;
    let mut limbs = [0; 8];
    for start in (0..usize::from(width.bits())).step_by(bits) {
        let v = *next & mask;
        *next += 1;
        let (i, shift) = (start / 64, start % 64);
        limbs[i] |= v << shift;
        if shift + bits > 64 && i + 1 < limbs.len() {
            limbs[i + 1] |= v >> (64 - shift);
        }
    }
    BitVec::wrapping_from_limbs(width, &limbs)
}

pub(super) fn trial(
    cx: &mut Context,
    es: &[Expr],
    tries: u32,
    deadline: Option<Deadline<'_>>,
) -> Result<Option<Model>, Error> {
    if es.len() > 16
        || cx.len() > 131_072
        || cx.symbol_count() > 256
        || deadline.is_some_and(|stop| stop.clock.now_ticks() >= stop.at)
    {
        return Ok(None);
    }
    let mut writes = 0;
    let mut covered = [false; 256];
    let mut bits = 0;
    let mut symbols = Vec::new();
    for e in cx.post_order(es)? {
        let node = cx.node(e.index());
        match node.op {
            OpCode::ArrEq => return Ok(None),
            OpCode::ArrStore => {
                if cx.wid(node.b) > 8 || !cx.is_const(node.b) || !cx.is_const(node.c) {
                    return Ok(None);
                }
                let address = cx.const_val(node.b).expect("constant index");
                covered[address.limbs()[0] as usize] = true;
                writes += 1;
            }
            OpCode::ArrSelect
                if cx.node(node.a).op == OpCode::ArrStore
                    && cx.wid(node.b) <= 8
                    && !cx.is_const(node.b) =>
            {
                bits = bits.max(usize::from(cx.wid(node.b)));
            }
            OpCode::Sym => {
                let id = cx.symbol_id(e)?.expect("scalar symbol");
                symbols.push((
                    cx.symbol_key(id).expect("key").clone(),
                    cx.symbol_width(id).expect("width"),
                ));
            }
            _ => {}
        }
    }
    if bits == 0 || writes < 8 || symbols.is_empty() {
        return Ok(None);
    }
    // Include a read of the underlying default whenever possible.
    // The mask only selects a starting point for the trial. It may
    // combine unrelated tables and is never used to prove an answer.
    let domain = 1 << bits;
    let first = covered[..domain].iter().position(|&bit| !bit).unwrap_or(0) as u64;
    let mut next = first;
    for _ in 0..tries.min(8) {
        let candidate = symbols
            .iter()
            .map(|(key, width)| {
                let value = packed(*width, bits, &mut next);
                (key.clone(), fit_declared(cx, key, value))
            })
            .collect::<Model>();
        match holds_with_arrays_until(cx, es, &candidate, &[], deadline)? {
            Some(true) => return Ok(Some(candidate)),
            None => break,
            Some(false) if (next - first).is_multiple_of(domain as u64) => break,
            Some(false) => {}
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BinOp, KnownBits, engine::Clock};

    #[test]
    fn packed_indices_cross_limb_boundaries() -> Result<(), Error> {
        for bits in 1..=8 {
            let mut cursor = 17;
            let fields = packed(Width::new(511)?, bits, &mut cursor);
            let width = Width::new(bits as u16)?;
            for i in 0..511 / bits {
                let part = fields.extract((i * bits) as u16, width)?;
                assert_eq!(part, BitVec::wrapping_from_u64(width, 17 + i as u64));
            }
            assert_eq!(cursor, 17 + 511_u64.div_ceil(bits as u64));
        }
        Ok(())
    }

    #[test]
    fn probe_visits_an_unwritten_slot_in_a_partial_table() -> Result<(), Error> {
        let mut cx = Context::new();
        let key = Width::new(5)?;
        let x = cx.symbol("x", key)?;
        let one = cx.bool(true)?;
        let zero = cx.bool(false)?;
        let mut memory = cx.array_const(key, one)?;
        for k in 0..32 {
            if k != 21 {
                let index = cx.constant_u64(key, k)?;
                memory = cx.array_store(memory, index, zero)?;
            }
        }
        let goal = cx.array_select(memory, x)?;
        let model = trial(&mut cx, &[goal], 1, None)?.expect("unwritten witness");
        assert!(super::super::holds(&mut cx, &[goal], &model)?);
        Ok(())
    }

    #[test]
    fn only_a_replayed_model_can_finish_a_probe() -> Result<(), Error> {
        let mut cx = Context::new();
        let width = Width::new(160)?;
        let key = Width::new(5)?;
        let x = cx.symbol("x", width)?;
        let zero = cx.bool(false)?;
        let mut memory = cx.array_const(key, zero)?;
        for k in 0..32 {
            let index = cx.constant_u64(key, k)?;
            let value = cx.bool(k == 13)?;
            memory = cx.array_store(memory, index, value)?;
        }
        let i = cx.extract(x, 60, key)?;
        let j = cx.extract(x, 65, key)?;
        let a = cx.array_select(memory, i)?;
        let b = cx.array_select(memory, j)?;
        let goal = cx.bin(BinOp::Or, a, b)?;
        let model = trial(&mut cx, &[goal], 1, None)?.expect("packed witness");
        assert!(super::super::holds(&mut cx, &[goal], &model)?);
        assert!(trial(&mut cx, &[goal], 0, None)?.is_none());
        assert!(trial(&mut cx, &[goal, zero], 4, None)?.is_none());

        struct Stop;
        impl Clock for Stop {
            fn now_ticks(&self) -> u64 {
                1
            }
        }
        assert!(trial(&mut cx, &[goal], 1, Some(Deadline::new(&Stop, 1)))?.is_none());
        cx.declare_known(
            x,
            KnownBits::new(BitVec::ones(width), BitVec::zero(width)).unwrap(),
        )?;
        assert!(trial(&mut cx, &[goal], 4, None)?.is_none());
        Ok(())
    }
}
