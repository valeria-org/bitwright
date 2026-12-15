# Invertibility

Hash functions and mixers are usually chains of invertible steps: xor with a key, multiply by
an odd constant, rotate, a data-dependent xorshift. bitwright proves when an expression is an
*injective* or *bijective* function of one of its subexpressions, and the simplifier uses that
at equalities:

- **cancel**: `f(x) == f(y)` is `x == y` when `f` is injective (`!=` likewise);
- **move a constant across**: `f(x) == c` is `x == f⁻¹(c)`, or `false` when `c` has no
  preimage. A hash comparison becomes a plain equality.

Both sides may be `select` trees over such values (a minimum or maximum written out): their
leaves are cancelled together, a constant leaf by its preimage, so
`select(c, x * 3, 7) == y * 3` is `select(c, x, 0xad) == y` at 8 bits.

A bijection does not preserve order, so none of this applies to `<u` or `<s`: an ordering sees
through a *strictly monotone* map instead (below).

```rust
use bitwright::engine::Engine;
use bitwright::{Context, ParseOptions, Width};

// A keyed mixer: F_K(v) = S((v ^ K) * K) * K, with S(h) = h ^ ((h >>u 32) >>u (h >>u 60)).
const K: &str = "0xd3220fb78e33751f";
let fk = |v: &str, k: &str| {
    let m = format!("(({v} ^ {k}) * {k})");
    format!("(({m} ^ (({m} >>u 32) >>u ({m} >>u 60))) * {k})")
};
let engine = Engine::standard();
let mut cx = Context::new();
let o = ParseOptions::width(Width::W64);
let mut simplify = |src: String| -> Result<String, bitwright::Error> {
    let e = cx.parse(&src, &o)?;
    let out = engine.simplify(&mut cx, e)?;
    Ok(cx.display(out.expr).to_string())
};
// Equal hashes under one key: equal inputs.
assert_eq!(simplify(format!("{} == {}", fk("x", K), fk("y", K)))?, "x == y");
// Solved at a constant: F_K(x) is 0 at exactly one input, the key.
assert_eq!(simplify(format!("{} == 0", fk("x", K)))?, "x == 0xd3220fb78e33751f");
// Two keys ored are 0 only where both are: at two different inputs, so never.
let two = format!("({} | {}) == 0", fk("x", K), fk("x", "0xfa173d6f19f30f7d"));
assert_eq!(simplify(two)?, "0:1");
// Feeding the input back in destroys injectivity: F_K(x) ^ x is not cancelled.
let mix = |v: &str| format!("({} ^ {v})", fk(v, K));
assert_ne!(simplify(format!("{} == {}", mix("x"), mix("y")))?, "x == y");
// A bijection says nothing about orderings: the mixer scrambles them.
assert!(simplify(format!("{} <u 0x1000", fk("x", K)))?.contains("<u"));
# Ok::<(), Box<dyn std::error::Error>>(())
```

The round trip `F_K⁻¹(F_K(x)) = x` needs no special support: the passes cancel it from the
middle out (`y * K * K⁻¹` is `y`, and `S(S(y))` is `y` once the demanded-bits pass sees that
`S` leaves bits 32 to 63 alone).

## Layers

An expression is read as a chain of *layers* from a subexpression up to its root. A layer is
one node that is an injective function of one operand when every other operand (a
*parameter*) is fixed:

| Layer | Kind |
|-|-|
| `~v`, `-v`, `bswap(v)`, `bitrev(v)` | bijective |
| `v + k`, `v - k`, `k - v`, `v ^ k`, `rotl(v, k)`, `rotr(v, k)`, any `k` | bijective |
| `v * k` with `k` proved odd (a constant, or known bits, or an assumption) | bijective |
| `zext(v)`, `sext(v)`, `concat(v, k)`, `concat(k, v)` | injective |
| an extension output declared invertible in an argument | as declared |
| several nodes whose value determines the inner value bit by bit (below) | injective |

Composing layers keeps injectivity, so a chain of them is injective in its innermost value.
Cancelling needs the parameters to be the same on both sides (the same subexpressions): a map
injective for each fixed parameter can collide across two parameters. Moving a constant across
needs them to be constants, so the preimage is one.

A node combining two values that *both* depend on the inner one is not a layer in general,
even when each is a bijection: `f(x) ^ x`, `f_a(x) ^ f_b(x)` and `f_a(x) | f_b(x)` all
collide. The exception is a map that gives the inner value back bit by bit.

## Orderings

What `f(x) <u f(y)` sees through is a map that is *strictly monotone* from an order of `x`
(unsigned or signed) to an order of `f(x)`: then `f(x) <u f(y)` is `x < y` in the order `f` is
monotone from, with the sides swapped when `f` is decreasing, and `f(x) <u c` is a comparison
of `x` with the value where it starts to hold, or a constant. A layer is strictly monotone
when:

| Layer | From → to | Direction | When |
|-|-|-|-|
| `zext(v)` | unsigned → unsigned or signed | increasing | always |
| `sext(v)` | signed → signed, unsigned → unsigned | increasing | always |
| `concat(v, k)` | unsigned → unsigned, signed → signed | increasing | always |
| `concat(k, v)` | unsigned → unsigned or signed | increasing | always |
| `v + k`, `v - k`, `v ^ smin` | any | increasing | the facts keep `v` where the sum does not wrap (or always wraps) |
| `k - v`, `~v`, `-v` | any | decreasing | likewise |
| `v * k` | within one order | by the sign of `k` | the facts rule out overflow, `k` nonzero |
| `v << s` | within one order | increasing | the facts rule out a bit shifted out |

The facts about `v` hold wherever the result is used, so a sum need only be monotone on the
range they give: `x + 7 <u y + 7` is `x <u y` wherever both sums are known not to wrap (both on
the wrapping side is fine too), and `x ^ 0x80` turns a signed comparison into an unsigned one.
Against a constant, the threshold is found by bisection over the range of `x`. A `select`
passes the order it is read in to its arms, so the leaves of `select` trees on both sides are
peeled together, like the leaves of an equality: `select(c, zext(x), zext(y)) <u zext(z)` is
`select(c, x, y) <u z`, and a minimum written out, `select(zext(x) <u zext(y), zext(x), zext(y))`,
loses its casts in the condition as well, in that comparison's own step.

```rust
use bitwright::engine::{Engine, Run};
use bitwright::{Assumptions, Context, ParseOptions, Width};

let engine = Engine::standard();
let mut cx = Context::new();
let o = ParseOptions::width(Width::W8);
let mut simplify = |cx: &mut Context, src: &str, under: &[&str]| -> Result<String, bitwright::Error> {
    let e = cx.parse(src, &o)?;
    let mut a = Assumptions::new();
    for u in under {
        let u = cx.parse(u, &o)?;
        a.assume_true(cx, u)?;
    }
    let out = engine.run(cx, &[e], Run::default().with_assumptions(&a))?;
    Ok(cx.display(out.roots[0].expr).to_string())
};
// Casts, in the order they are monotone from; a complement swaps the sides.
assert_eq!(simplify(&mut cx, "zext<32>(x) <s zext<32>(y)", &[])?, "x <u y");
assert_eq!(simplify(&mut cx, "sext<32>(x) <s sext<32>(y)", &[])?, "x <s y");
assert_eq!(simplify(&mut cx, "~x <u ~y", &[])?, "y <u x");
// Against a constant: a threshold, or decided.
assert_eq!(simplify(&mut cx, "sext<16>(x) <s 5", &[])?, "x <s 5");
assert_eq!(simplify(&mut cx, "zext<16>(x) <u 300", &[])?, "1:1");
// A sum, only where the facts show it does not wrap.
assert!(simplify(&mut cx, "x + 7 <u y + 7", &[])?.contains("+"));
assert_eq!(simplify(&mut cx, "x + 7 <u y + 7", &["x <u 100", "y <u 100"])?, "x <u y");
assert_eq!(simplify(&mut cx, "x + 7 <u 50", &["x <u 100"])?, "x <u 43");
// Select trees: every leaf loses the layer, a constant leaf becomes its preimage.
assert_eq!(
    simplify(&mut cx, "select(zext<16>(x) <u zext<16>(y), zext<16>(x), zext<16>(y)) <u zext<16>(z)", &[])?,
    "select(x <u y, x, y) <u z"
);
assert_eq!(simplify(&mut cx, "select(c, ~x, 5) <u ~z", &[])?, "z <u select(c, x, -6)");
# Ok::<(), Box<dyn std::error::Error>>(())
```

## Maps recovered bit by bit

Over the nodes between a node and its inner value, the analysis tracks for every bit which
bits of the inner value it can depend on (bitwise operators bit by bit, arithmetic from the bits
below, shifts, rotations and casts re-indexed, nothing for bits the facts pin), and which of
those *flip* it whatever the others are: its pivots. Bit `k` of `x + c` is flipped by `x_k`,
because a carry only comes from below; bit `k` of `x ^ (x >> 4)` is flipped by `x_k` and by
`x_(k+4)`. The map is injective when every bit of the inner value can be recovered: it is the
one dependency of some output bit not recovered yet, and a pivot of it. Those facts are computed
with the inner value unknown, so the answer holds for every value, not only the ones it takes in
context.

A product of two values that both vary reads, at bit `k`, only the bits of each that can reach
it (none of `x`'s from bit `k` on in `(x << 1)·x`, and in a square `x·x` none from bit `k` on
past bit 0), and a factor known odd passes the other's pivot through. So permutation
polynomials are bijections to it: `2x² + x` is `x_k` flipped by lower bits at every bit `k`.
Below a truncation, a comparison is also tried at the truncated width, where a map can be a
bijection of the bits it reads:

```rust
use bitwright::engine::Engine;
use bitwright::{Context, ParseOptions, Width};

let engine = Engine::standard();
let mut cx = Context::new();
let o = ParseOptions::width(Width::new(17)?);
for (input, simplified) in [
    ("2 * x * x + x == 2 * y * y + y", "x == y"),
    ("x * (2 * x + 1) == y * (2 * y + 1)", "x == y"),
    // 2·72115² + 72115 = 5 modulo 2^17.
    ("2 * x * x + x == 5", "x == 72115"),
    // x² + x is always even. The two preimages are x and its complement.
    ("x * x + x == y * y + y", "-(x ^ y) <=u 1"),
] {
    let e = cx.parse(input, &o)?;
    let want = cx.parse(simplified, &o)?;
    assert_eq!(engine.simplify(&mut cx, e)?.expr, want, "{input}");
}
let o = ParseOptions::width(Width::W64);
let e = cx.parse("trunc<17>(2 * a * a + a) == trunc<17>(2 * b * b + b)", &o)?;
let want = cx.parse("trunc<17>(a) == trunc<17>(b)", &o)?;
assert_eq!(engine.simplify(&mut cx, e)?.expr, want);
# Ok::<(), Box<dyn std::error::Error>>(())
```

The last quadratic uses a separate comparison rule. The difference factors
as `(x − y)(x + y + 1)`. Exactly one factor is odd, so the product vanishes
modulo the word size's power of two exactly when the other factor vanishes.
Thus `x ^ y` is zero or all ones. Negating it gives zero or one.

That covers xorshift steps like `x ^ (x << 13)`; the mixer's `S`, whose low half reads only the
high half, which it leaves alone; T-functions, where bit `i` reads only lower bits; and block
maps, such as a pointer encoding whose low bits are a bijection of the pointer's low bits and
whose high bits, once those are known, are one of its high bits:

```rust
use bitwright::engine::Engine;
use bitwright::{Context, ParseOptions, Query, Truth, Width};

let mut cx = Context::new();
let o = ParseOptions::width(Width::new(22)?);
let u = cx.parse("u", &o)?;
// Bit i of ((u << 1) | b) & h reads only bit i - 1 of u: a bijection of u, for every b and h.
let t = cx.parse("u - (((u << 1) | b) & h)", &o)?;
assert_eq!(cx.prove(Query::Bijective { e: t, of: u })?, Truth::True);
// Without the shift, bit i reads bit i: not proved (and not injective).
let t0 = cx.parse("u - ((u | b) & h)", &o)?;
assert_eq!(cx.prove(Query::Injective { e: t0, of: u })?, Truth::Unknown);
// Independent of `u`, or narrower than it: disproved.
let y = cx.parse("y * 3", &o)?;
assert_eq!(cx.prove(Query::Injective { e: y, of: u })?, Truth::False);

// A pointer encoding: 42 low bits, then 22 high bits corrected by the low half's carry.
let compact = |x: &str, [k, l, c, d, h]: [&str; 5]| {
    format!(
        "let dec = {x} ^ {l}; \
         let carry = zext<64>({k} >u ((dec + ({k} - {l} + {c})) & 0x3ffffffffff)); \
         let high = ({x} >>u 42) - (({x} >>u 41) & {h}) + carry - 1; \
         (high << 42) | ((dec + ({k} - {l} + {d})) & 0x3ffffffffff)"
    )
};
let mut cx = Context::new();
let o = ParseOptions::width(Width::W64);
let x = cx.parse("x", &o)?;
let e = cx.parse(&compact("x", ["k", "l", "c", "d", "h"]), &o)?;
assert_eq!(cx.prove(Query::Bijective { e, of: x })?, Truth::True);
// So a comparison with an encoded pointer is a comparison with the pointer.
let params = ["0x1234567890abcdef", "0x0f0f0f0f0f0f0f0f", "0x11", "0x22", "0x3ffff"];
let e = cx.parse(&format!("{} == 0x1234567812345678", compact("x", params)), &o)?;
let out = Engine::standard().simplify(&mut cx, e)?;
assert_eq!(cx.display(out.expr).to_string(), "x == 0x1dcbac019f989879");
# Ok::<(), Box<dyn std::error::Error>>(())
```

For a node combining two varying values, the analysis tries the nearest node every varying path
goes through as the inner value first, then deeper ones: the mixer's `S((x ^ k) * k)` is proved
over `(x ^ k) * k`, since the multiplication mixes every bit of `x` below. To cancel
`f(a) == f(b)`, the two sides are first matched as one function of a pair of different
subterms, as deep as their structure allows.

`Query::Injective { e, of }` and `Query::Bijective { e, of }` answer the question for any
subexpression `of`, with every value that does not depend on it held fixed. Like every proof,
`True` is proved and `Unknown` is always possible; `False` is reserved for the cases with a
simple witness (`e` does not depend on `of`, or is narrower than it). Under
[assumptions](constraints.md) (`prove_under`), facts assumed about parameters count, and the
answer reports the constraints it relied on: `x * k` is a bijection of `x` wherever `k & 1 == 1`
is assumed.

The analysis looks at no more than 256 nodes at a time, across inner values of any width from 1
to 512 bits; larger layers are simply not recognized. Composed bijections can also be collapsed
directly, and causal T-function equations are solved bit by bit through 2-adic Hensel root
lifting in [`Solver`](solving.md).

## Linear maps

A value mixed with rotations and shifts of itself by xor (`x ^ rotl(x, 3) ^ rotl(x, 5)`) reads
every bit several times, so no bit can be recovered first. Such a map is linear over GF(2):
every output bit is the xor of some input bits (and a constant), `M·x ⊕ c`. It is injective
exactly when the matrix `M` has full rank, and then its inverse is found by elimination.
bitwright reads any `1..=512`-bit region built from `^`, `~`, masks, shifts and rotations by
constants, byte swaps, bit reversals, constant-mask `pdep`/`pext`, disjoint `|`/`+`, and casts
(`extract`, `zext`, `sext`, `concat`) this way when bit-by-bit recovery fails, including
multi-atom GF(2)-affine forms. `x ^ rotl(x, 3)` is not injective (it maps `x` and `~x` alike),
and stays.

```rust
use bitwright::engine::Engine;
use bitwright::{Context, ParseOptions, Width};

let mut cx = Context::new();
let o = ParseOptions::width(Width::W32);
let e = cx.parse("(x ^ rotl(x, 3) ^ rotl(x, 5)) == (y ^ rotl(y, 3) ^ rotl(y, 5))", &o)?;
let out = Engine::standard().simplify(&mut cx, e)?;
assert_eq!(cx.display(out.expr).to_string(), "x == y");
let e = cx.parse("(x ^ rotl(x, 3)) == (y ^ rotl(y, 3))", &o)?;
let out = Engine::standard().simplify(&mut cx, e)?;
assert_eq!(out.expr, e);
# Ok::<(), bitwright::Error>(())
```

The xor pass uses the same reading to simplify: it writes such an expression as the xor of
rotations of `x` masked by the diagonals of `M` when that is smaller, so an involution applied
twice is `x`.

## Knowing more about data-dependent shifts

`h ^ ((h >>u 32) >>u (h >>u 60))` shifts the high half by its own top four bits. When those
bits are `t`, the high half is at most `(t + 1) · 2^28 - 1`, and shifting it right by `t` keeps
it below `2^28`, so `S` changes only bits 0 to 27. The facts for a right shift by a value's own
top bits (`a >>u (a >>u k)`, however the two shifts are spelled) take this into account, so the
demanded-bits pass can drop `S` under any mask or shift that ignores the low 28 bits:

```rust
use bitwright::engine::Engine;
use bitwright::{Context, ParseOptions, Width};

let mut cx = Context::new();
let o = ParseOptions::width(Width::W64);
let src = |n: u32| format!("let m = x * 0xd3220fb78e33751f; (m ^ ((m >>u 32) >>u (m >>u 60))) >>u {n}");
let e = cx.parse(&src(28), &o)?;
let out = Engine::standard().simplify(&mut cx, e)?;
assert_eq!(cx.display(out.expr).to_string(), "x * 0xd3220fb78e33751f >>u 28");
// One bit lower it would be wrong (S can change bit 27), and nothing happens.
let e = cx.parse(&src(27), &o)?;
assert!(!Engine::standard().simplify(&mut cx, e)?.changed);
# Ok::<(), Box<dyn std::error::Error>>(())
```

## Extension operations

An [extension operation](extensions.md) declares, per output and argument, whether the output is
injective or bijective in that argument with the others fixed, and supplies the inverse at a
value. The declaration may depend on the known bits of the other arguments (a key known to be
odd, say). Registration checks both at sampled points: `invert` must recover the argument from
the output, and for a bijection find an argument for any value. The simplifier checks every
answer of `invert` by evaluation before using it.

```rust
use bitwright::engine::Engine;
use bitwright::ext::{ExtOp, ExtSig, Invertible, Registry};
use bitwright::{BinOp, BitVec, CmpOpExt, Context, ContextConfig, KnownBits, Width};
use std::sync::Arc;

/// `rotl(x ^ k, 7)`: a bijection of `x` for every `k`.
struct Scramble;
impl ExtOp for Scramble {
    fn name(&self) -> &str { "acme.scramble" }
    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        match args {
            [x, k] if x == k && x.bits() == 32 => Ok(ExtSig::new(&[("s", *x)])),
            _ => Err("two 32-bit operands".into()),
        }
    }
    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        let t = BitVec::apply_bin(BinOp::Xor, &args[0], &args[1]).unwrap();
        out[0] = BitVec::apply_bin(BinOp::RotL, &t, &BitVec::from_u64(Width::W32, 7).unwrap()).unwrap();
    }
    fn invertible(&self, _output: u8, arg: u8, _args: &[KnownBits]) -> Invertible {
        if arg == 0 { Invertible::Bijective } else { Invertible::No }
    }
    fn invert(&self, _output: u8, _arg: u8, args: &[BitVec], value: &BitVec) -> Option<BitVec> {
        let t = BitVec::apply_bin(BinOp::RotR, value, &BitVec::from_u64(Width::W32, 7).unwrap()).ok()?;
        BitVec::apply_bin(BinOp::Xor, &t, &args[1]).ok()
    }
}

let reg = Arc::new(Registry::builder().register(Scramble)?.build());
let mut cx = Context::with_registry(ContextConfig::default(), reg.clone());
let op = reg.id("acme.scramble").unwrap();
let (x, y, k) = (cx.symbol("x", Width::W32)?, cx.symbol("y", Width::W32)?, cx.symbol("k", Width::W32)?);
let (a, b) = (cx.ext(op, &[x, k])?[0], cx.ext(op, &[y, k])?[0]);
let e = cx.cmp(CmpOpExt::Eq, a, b)?;
let out = Engine::standard().simplify(&mut cx, e)?;
assert_eq!(cx.display(out.expr).to_string(), "x == y");
# Ok::<(), Box<dyn std::error::Error>>(())
```

An operation can also name the operation that undoes it (`ExtOp::inverse`): a decryption for
an encryption under one key, whose arguments are the encryption's output and its other
arguments. Once both are registered, the registry checks the round trip by sampled evaluation
(refusing a wrong declaration), and the builder cancels it: `dec(k, enc(k, x))` is `x`, while
`dec(j, enc(k, x))` stays.

## Facts proved elsewhere

Some facts hold only on a finite domain and were proved by exhaustion elsewhere, for example
"below `2^32`, `F_A(x) ^ F_B(x)` equals the salt only at `x = 0`". Such a fact is a rule, guarded
by a fact predicate that proves the input fits:

```text
bitwright 1;

group eos.facts32 {
    rule fact00<W>(x: W) where W == 64 {
        FA(x) ^ FB(x) == 0xd734e14a2ead11b5 => x == 0
        if proves(x <=u 0xffffffff)
    }
}
```

(with `FA(x)` and `FB(x)` written out in full). The [checker](checking.md) cannot enumerate
`2^32` inputs and reports it inconclusive, so no ledger vouches for it: link it with
`EngineBuilder::unproven_program` and `allow_unproven(true)`, which states that you vouch for
it, and add its group with `Strategy::with_rule_groups`. It then fires only where the facts
prove `x <=u 0xffffffff` (a zero extension, a mask, or an assumption).
