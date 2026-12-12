# Extension operations

An instruction set has operations that bitwright's operators express only clumsily or not at
all: a flags bundle, a funnel shift, a vendor-defined count. A host registers such an operation
as an `ExtOp`. It is total, deterministic, and takes 1 to 3 arguments. It has 1 to 8 outputs, and
each output is a node of its own.

An operation provides:

- `signature`: its outputs' roles and widths, given the argument widths;
- `eval`: the exact values;
- optionally `known_bits`, for facts;
- optionally `expand`: the same operation built from bitwright's own operators;
- optionally `smtlib`: a term for solvers;
- optionally `invertible` and `invert`: which outputs are injective or bijective in which
  argument, and the inverse at a value (see [Invertibility](invertibility.md)).

Registration runs a self-test at the argument widths the signature accepts, mixed widths
included, up to 512 bits. It checks that `eval` is deterministic and returns the declared widths,
that a commutative operation really is, that `known_bits` and `expand` agree with `eval`, and
that `invert` undoes `eval` wherever invertibility is declared. The test samples inputs, so it
catches most broken operations, not all of them.

`ExtTraits::commutative` allows the first two arguments to trade places when
their widths match. A third argument stays in its original slot. For a call
with different first and second widths, argument order remains significant
through construction, inverse matching and shape hashing. Checked registration
also samples signatures whose three argument widths are all distinct, subject
to the accepted-signature limit.

```rust
use std::sync::Arc;
use bitwright::ext::{ExtOp, ExtSig, Registry};
use bitwright::{BitVec, BinOp, CmpOpExt, Context, ContextConfig, KnownBits, SymbolKey, Width};

/// x86 `add` with its carry flag: the sum and CF.
struct AddCf;
impl ExtOp for AddCf {
    fn name(&self) -> &str { "x86.add_cf" }
    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        match args {
            [a, b] if a == b => Ok(ExtSig::new(&[("sum", *a), ("cf", Width::W1)])),
            _ => Err("two operands of one width".into()),
        }
    }
    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        let s = BitVec::apply_bin(BinOp::Add, &args[0], &args[1]).unwrap();
        out[1] = BitVec::from_bool(BitVec::apply_cmp(CmpOpExt::Ult, &s, &args[0]).unwrap());
        out[0] = s;
    }
    fn known_bits(&self, args: &[KnownBits], out: &mut [KnownBits]) {
        // The sum's bits come from bitwright's own transfer.
        out[0] = KnownBits::apply_bin(BinOp::Add, &args[0], &args[1]).unwrap();
    }
}

let registry = Arc::new(Registry::builder().register(AddCf)?.build());
let add_cf = registry.id("x86.add_cf").unwrap();
let mut cx = Context::with_registry(ContextConfig::default(), registry);
let x = cx.symbol("x", Width::W32)?;
let y = cx.symbol("y", Width::W32)?;
let out = cx.ext(add_cf, &[x, y])?;
assert_eq!(cx.display(out[1]).to_string(), "@x86.add_cf[1](x, y)");
// Parsed back in the same context, it is the same node.
assert_eq!(cx.parse("@x86.add_cf[1](x, y)", &Default::default())?, out[1]);
// 0xffffffff + 1 wraps to 0 and sets the carry.
let env = [
    (SymbolKey::from("x"), BitVec::ones(Width::W32)),
    (SymbolKey::from("y"), BitVec::one(Width::W32)),
];
let v = cx.eval(&out, &env[..])?;
assert!(v[0].is_zero() && v[1].is_ones());
# Ok::<(), Box<dyn std::error::Error>>(())
```

## Using several outputs

Use `cx.ext(op, args)` to build all outputs together. The builder checks one signature
and evaluates constant arguments once. Use `cx.ext_output(op, k, args)` when only one
projection is needed. Passing related expressions to one `cx.eval` lets the evaluator
compute each distinct call once, even if its outputs feed different roots. Each
evaluation uses the current environment.

Fact analysis shares the raw `known_bits` tuple when the operation, operands and input
masks agree. Each output retains its own constraints and assumption dependencies.
When all arguments are known, facts use `eval`. The prover checks every output of an
`expand` callback against its signature. Only requested projections enter the circuit.
As with `eval`, the result of `expand` must be deterministic.

## Simplifying calls

The simplifier can use a declared inverse at equalities. It simplifies the arguments
and rebuilds the call unless the operation's `traits()` mark it `opaque`. Opaque calls
keep their arguments during guard specialization and replay of remembered results.
The host can still provide `known_bits` for an opaque call.

For a nonopaque call, fact folding can evaluate two concrete argument tuples
when all varying arguments are selects over constants with the same condition.
For example, a byte XOR of `select(t, 85, 170)` and `select(t, 170, 85)` is
always 255. This works even if the operation has no expansion.

The casts pass can also factor `select(t, F(k, x), F(k, y))` into
`F(k, select(t, x, y))`. The calls must have the same operation, output and argument
widths, with only one argument changing. By default the pass checks that releasing
the old calls actually saves nodes across the live roots.

`enumerate_values` and `enumerate_values_under` propagate small input sets through
nonopaque calls. Repeated inputs share one choice. Shared or complementary guards
keep their branch decisions together. For independent choices the search takes
the Cartesian product if it fits the work budget. A cover can include infeasible
values. If the search runs out of work, it can use a coarser cover or return
`None`. It never reports a partially evaluated product as complete.

## Solving without an expansion

The native incremental solver first relates a small number of unexpanded calls
directly. For larger sets, it checks candidate answers by evaluating the original
predicates and adds missing equalities between relevant calls on demand. A
comparison can consume circuit nodes even when both calls were built earlier.
If a limit interrupts that work, the solver can return `Unknown`. A later call can
reuse completed gates with a larger allowance.

With feature `smtlib`, an operation without an `smtlib` term exports as an
uninterpreted function, and the script declares `QF_UFBV`. A solver's `unsat` still
proves equality, but a `sat` model may rely on values the real operation never produces.

An operation that must never be merged with another call on the same arguments (for example a
read of a volatile resource) takes a fresh symbol as one of its arguments.
