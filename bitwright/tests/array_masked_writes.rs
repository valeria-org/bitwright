use bitwright::{ArrayExpr, BitVec, ConcreteArray, Context, Error, Expr, SymbolKey, Width};

// Deliberately use a gate expression, not a primitive XOR.
fn xor_gate(cx: &mut Context, x: Expr, y: Expr) -> Result<Expr, Error> {
    let a = cx.not(x)?;
    let b = cx.not(y)?;
    let low = cx.and(b, a)?;
    let high = cx.and(x, y)?;
    let either = cx.not(low)?;
    let different = cx.not(high)?;
    cx.and(either, different)
}

fn exchange(cx: &mut Context, a: ArrayExpr, i: Expr, j: Expr) -> Result<ArrayExpr, Error> {
    let x = cx.array_select(a, i)?;
    let y = cx.array_select(a, j)?;
    let pair = xor_gate(cx, x, y)?;
    let first = xor_gate(cx, y, pair)?;
    let second = xor_gate(cx, pair, first)?;
    let a = cx.array_store(a, i, pair)?;
    let a = cx.array_store(a, j, first)?;
    cx.array_store(a, i, second)
}

#[test]
fn shadowed_masks_drop_even_when_symbolic_addresses_may_alias() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::new(2)?;
    let a = cx.array_symbol("a", w, Width::W8)?;
    let i = cx.symbol("i", w)?;
    let j = cx.symbol("j", w)?;
    let x = cx.array_select(a, i)?;
    let y = cx.array_select(a, j)?;
    let b = cx.array_store(a, j, x)?;
    let direct = cx.array_store(b, i, y)?;
    assert_eq!(exchange(&mut cx, a, i, j)?, direct);
    Ok(())
}

#[test]
fn a_similar_gate_and_a_third_write_must_still_take_effect() -> Result<(), Error> {
    let mut cx = Context::new();
    let w = Width::new(2)?;
    let a = cx.array_symbol("a", w, w)?;
    let i = cx.symbol("i", w)?;
    let j = cx.symbol("j", w)?;
    let k = cx.symbol("k", w)?;
    let x = cx.not(i)?;
    let y = cx.not(k)?;
    let low = cx.and(x, y)?;
    let high = cx.and(i, j)?;
    let either = cx.not(low)?;
    let different = cx.not(high)?;
    let almost = cx.and(either, different)?;
    let mixed = cx.xor(almost, i)?;
    let b = cx.array_store(a, i, k)?;
    let b = cx.array_store(b, j, mixed)?;
    let b = cx.array_store(b, k, j)?;
    let ri = cx.array_select(b, i)?;
    let rj = cx.array_select(b, j)?;
    let v = |n| BitVec::wrapping_from_u64(w, n);
    let arrays = [(SymbolKey::from("a"), ConcreteArray::constant(w, v(0)))];
    for u in 0..4 {
        for t in 0..4 {
            for s in 0..4 {
                let env = [
                    (SymbolKey::from("i"), v(u)),
                    (SymbolKey::from("j"), v(t)),
                    (SymbolKey::from("k"), v(s)),
                ];
                let masked = ((u | s) & !(u & t)) ^ u;
                let values = cx.eval_with_arrays(&[ri, rj], &env[..], &arrays)?;
                assert_eq!(
                    values[0],
                    v(if u == s {
                        t
                    } else if u == t {
                        masked
                    } else {
                        s
                    })
                );
                assert_eq!(values[1], v(if t == s { t } else { masked }));
            }
        }
    }
    Ok(())
}
