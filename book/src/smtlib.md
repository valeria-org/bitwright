# SMT-LIB (feature `smtlib`)

bitwright's semantics are SMT-LIB's, so every expression has an exact QF_BV counterpart, and any
SMT-LIB 2.6 solver (z3, cvc5, bitwuzla, …) can evaluate it, check an equivalence, or prove a rule.

## Export

`smtlib::export` writes a `declare-const` per symbol and a `define-fun` per node (so sharing is
kept), then `root0`, `root1`, … for the roots. Operators QF_BV lacks (population count, leading
and trailing zeros, byte swap, bit reverse, `pdep`, `pext`, the high half of a product, rotation
by a variable count) are expanded exactly.

```rust
use bitwright::{Context, ParseOptions, Width, smtlib};

let mut cx = Context::new();
let o = ParseOptions::width(Width::W32);
let a = cx.parse("(x ^ y) + 2 * (x & y)", &o)?;
let b = cx.parse("x + y", &o)?;
let script = smtlib::equivalence_query(&mut cx, a, b)?;
// `unsat` from a solver proves a = b at 32 bits.
assert!(script.ends_with("(assert (not (= root0 root1)))\n(check-sat)\n"));
# Ok::<(), bitwright::Error>(())
```

`smtlib::equivalence_query_under` does the same under [constraints](constraints.md). It asserts
the constraints a rewrite relied on (its `relies_on`), so `unsat` proves the rewrite wherever they
hold.

## Import

`smtlib::import` reads a QF_BV subset: declarations and definitions without parameters,
assertions, `let`, `ite`, `=`, `distinct`, the Boolean operators, every QF_BV operator, and
z3's rotations by a term (`ext_rotate_left`, `ext_rotate_right`). Booleans become 1-bit
expressions. Terms, `let`s and calls of defined functions may nest as deeply as the script is
long, and a definition is expanded once for each tuple of arguments it is applied to. Arrays
from bit-vectors to bit-vectors (QF_ABV) become
[memories](memory.md): `select` a load, `store` a store, resolved as the memory chapter
describes; arrays that are compared, chosen by `ite` or constant are read element by element
(see the session below). When an equality involves a constant array,
the importer also checks agreement outside the observed indices. It
chooses one fresh index distinct from all observed terms if the domain
is larger than their count. Otherwise it checks each concrete index,
since symbolic terms can coincide. Anything else is an error, never a guess, and the
reader is iterative and bounded, so hostile input cannot exhaust the stack.

```rust
use bitwright::{Context, smtlib};

let mut cx = Context::new();
let script = smtlib::import(
    &mut cx,
    "(declare-const x (_ BitVec 8))
     (define-fun twice () (_ BitVec 8) (let ((t (bvadd x x))) t))
     (assert (bvult twice #x10))",
)?;
let twice = script.definition("twice").unwrap();
assert_eq!(cx.display(twice).to_string(), "x << 1");
assert_eq!(script.assertions.len(), 1);
# Ok::<(), bitwright::Error>(())
```

## Solving

With the `prove` feature, `smtlib::run` runs a script as a solver, on a
[`solve::Solver`](https://docs.rs/bitwright/latest/bitwright/solve/struct.Solver.html): the
importer's declarations, definitions and assertions, and `push`, `pop`, `check-sat`,
`check-sat-assuming`, `minimize`, `maximize`, `get-objectives`, `get-model`, `get-value`,
`get-unsat-core`, `get-unsat-assumptions`, `get-info`, `set-option`, `echo`, `reset`,
`reset-assertions` and `exit`, each answered as the standard prescribes. `bitwright solve` is the
same from the shell:

```text
$ bitwright solve - <<'EOF'
(declare-const x (_ BitVec 64))
(assert (= (bvmul (bvxor x #xd3220fb78e33751f) #xd3220fb78e33751f) #x0000000000001234))
(check-sat)
(get-value (x))
(push)
(assert (! (bvult x #x0000000000010000) :named small))
(check-sat)
(get-unsat-core)
EOF
sat
((x #x5a01246bd1cb6653))
unsat
(small)
```

For bit-vector questions the session uses the stages described in
[Solving](solving.md). It can reuse a circuit and earlier assignments between
checks. An unsatisfiable core can contain redundant assertions.

A `:named` annotation gives a closed term a name for the rest of the
current scope. This also applies inside `get-value`. For example, the
last check below is unsatisfiable whatever the first model printed.
The name `answer` still means `(f x)` when new assertions change the model.

```smt2
(declare-const x Bool)
(declare-fun f (Bool) Bool)
(check-sat)
(get-value ((! (f x) :named answer)))
(assert (distinct answer (f x)))
(check-sat)
```

The term may include its own `let` bindings. It cannot depend on a
variable bound outside the annotation.

- **Uninterpreted functions and sorts** (`QF_UF`, `QF_UFBV` and `QF_AUFBV`).
  Each `(declare-sort U 0)` introduces a distinct sort. Its elements have
  opaque 64-bit identifiers inside the solver. A `define-sort` alias keeps
  the identity of the original sort. Models print abstract values with
  their sort, including arguments and results of functions. Supported
  functions with a scalar result and an argument tuple of at most 512 bits
  can use a private read-only array. Other supported signatures use
  pairwise consistency constraints. In word and array sessions a function
  can also take or return a wide bit-vector or a supported array. For
  example, if `f` takes an array, `(f a)` and
  `(f (store a i (select a i)))` must agree. The solver compares arrays
  by their contents and uses the same interpretation for `get-model`
  and subsequent `get-value` calls on that model.

  A finite set of named values can sometimes suffice to prove a
  contradiction. Suppose `a`, `b`, `c` and `d` are distinct and the
  assertions restrict `x` and `y` to these four values. If all 16
  table entries of `f` return their first argument, `(distinct (f x y) x)`
  is impossible. Remove the bound on `x` and the interpretation can use
  a fifth value. Bitwright checks the argument and result bounds before
  enumerating finite tables. It can skip equivalent choices when swapping
  names preserves every clause, including the assumptions. An unfinished
  search leaves the question to the ordinary equality solver.
- **Arrays** (`QF_AX` and `QF_ABV`). Indices and elements may be Boolean,
  bit-vector or declared sorts. Elements can also be floating-point values.
  For example, `(Array Bool Float32)` has two single-precision cells. Equality
  of arrays uses SMT-LIB value equality. Two NaNs of the same format are
  equal, and `+0` and `-0` are distinct. Use `fp.eq` on selected cells for
  floating-point comparison. The session handles `select`, `store`,
  equality, `distinct` and `ite`. Extensional equality requires agreement
  at every relevant index. Disequality needs a witness where the two
  arrays differ. A constant array written with `as const` needs a Boolean
  or bit-vector index. A declared sort could have just one element.
  The model describes an array by a default and a list of stores.
  The reader handles long chains of stores and conditional arrays with
  an explicit stack. For a table with at most eight index bits, it can
  replace a read by a constant and a weighted sum of bits. It first
  checks the most recent write to every possible index and verifies
  the sum at each one, with arithmetic modulo the element width.
  For a value known to be present in a finite table, the solver can
  also check whether a sequence of lookups could miss that value.
  It considers each possible position. A required miss makes a
  non-strict comparison with the key strict, which can determine
  the next address. The proof must exclude every possible position.
  Signed and unsigned order are tracked separately.
  For large sets of guarded updates, the solver can try small values
  for free inputs and table reads. Whenever it finds two reads of
  the same table at the same address with different results, it adds
  an implication requiring them to agree. A candidate has to pass
  the original full-width constraints. Failure to find a candidate
  leaves the question open for the regular solver.

  A session can also use an array of rows. The outer index must be Boolean
  or a bit-vector of at most 512 bits. The row is a native array, so it can
  have a declared index sort or floating-point elements. For example, the
  following check is unsatisfiable. At equal indices the stored row is
  already present, and every other row stays unchanged.

  ```smt2
  (define-sort Row () (Array Bool (_ BitVec 8)))
  (declare-const a (Array (_ BitVec 32) Row))
  (declare-const i (_ BitVec 32))
  (declare-const j (_ BitVec 32))
  (assert (= i j))
  (assert (distinct a (store a j (select a i))))
  (check-sat)
  ```

  Equal tables agree at each observed address, including addresses read
  after the equality was asserted. A disequality requires a row where the
  tables differ. When stores cover every possible address, a difference in
  the original default rows is immaterial. The session reuses repeated
  stores and conditional rows until their scope ends. Nested array
  declarations require a solver session.
- **Bit-vector proofs.** When several words must be pairwise disjoint,
  the solver can count the bit positions they need. Three disjoint masks
  cannot each have a set bit among the same two positions. It can also
  check a proposed high half of a product by expanding its smaller
  products and carries. For some conditionals the solver first checks
  whether the guards allow a mismatch. For others it groups corresponding
  bits of the inputs in a decision diagram. These attempts are bounded.
- **Floating-point arithmetic.** Comparisons can bound the set of possible
  values of each operand. On short intervals the solver tries endpoints
  and interior values as witnesses, then checks the original constraints.
  It can also prove relations between a rounded value and a conversion
  through an integer when the entire interval satisfies the conversion's
  range check. NaNs and out-of-range inputs can leave the integer result
  unspecified. The solver preserves those choices across model queries.
  Some calculations on positive normal inputs repeat when the exponent
  increases by a fixed amount. The solver can reuse a bound across these
  intervals when it proves how each intermediate result scales and checks
  that rounding commutes with the change of scale. Near underflow and
  overflow it can check intervals separately.
- **Optimization objectives**: `(minimize <term>)` and `(maximize <term>)` register unsigned
  bit-vector objectives solved by `Solver::minimize` / `Solver::maximize` on `check-sat`, with
  optimal values reported by `(get-objectives)` (and pushed/popped with the assertion stack).
- **Quantifiers.** In `ALL` and the logics without `QF_` in their name they can range over any
  sort ([below](#quantifiers)). In a quantifier-free logic an asserted `exists` and a denied
  `forall` take new symbols for their variables, at any width. A quantifier anywhere else is
  read once for each value of its variables, up to 12 bits of them, and a wider one is refused.

- **Bit-vectors above 512 bits**, up to 65,536: read as limbs of 256 bits, for the operators
  that are limb by limb (the bitwise ones, `ite`, `=`, `distinct`), a chain of carries
  (`bvadd`, `bvsub`, `bvneg`, the orders), a choice of limbs (shifts, rotations, `concat`,
  `extract`, the extensions, `repeat`), a sum of limb products (`bvmul`) or the schoolbook
  division (`bvudiv`, `bvurem`, `bvsdiv`, `bvsrem`, `bvsmod`: a circuit of as many steps as
  bits, which answers at values and is slow to reason about). The session also handles
  wide indices and elements in a single array. It stores each limb of a wide element
  in a separate native array. For wide addresses, it assigns short tags to the addresses
  in the problem and checks that two tags agree exactly when the original addresses
  agree. A conflict adds a constraint and triggers another check. This keeps high address
  bits significant even for addresses that agree in the low 512 bits.

  For small arrays with bitwise operations on data, the solver can
  keep the addresses and controls while working with a few bits of each
  word. Different comparisons may require different bits. For example,
  the bits where `x & y` is nonzero and the bits where `x & ~y`
  is nonzero are disjoint. The solver can retain up to sixteen positions
  to cover the required differences. It uses a contradiction only if the
  positions suffice to represent any possible solution. It checks each
  candidate model on the original words and arrays. The solver follows
  data through word operations and comparisons. It can substitute equal
  or complementary input bits before generating clauses. Equations that
  define the same bit twice or form cycles remain constraints. An unrelated counter
  can keep its full width even when it is as wide as the stored data.

  When a query asks whether any of many outputs can differ, the solver
  can also check them together. It builds a reduced ordered binary
  decision diagram for the Boolean circuit and verifies that every
  mismatch reduces to false. The diagram can treat reads as independent
  inputs. A proof then holds for all readings of the arrays. A mismatch
  in this abstraction still requires a check with the actual arrays.
  If a diagram grows too large the solver can try SAT instead.

  `get-model` and `get-value` print wide values whole. Quantifiers over wide
  words remain unsupported. A native value still holds at most 512 bits, so
  standalone `smtlib::import` continues to require a native width for each name.

A term that `get-value` or `check-sat-assuming` reads for the first time (an application, a
read of a compared array) is tied to the others before it is answered.

- **Integers where a bit-vector bounds them**: `(bv2nat x)`, numerals, sums, differences,
  products, `div` and `mod` by a constant that is not zero, comparisons, `ite` and
  `((_ int2bv n) i)`. Each is read as a bit-vector wide enough that nothing it computes
  wraps (up to 512 bits), so the arithmetic is the integers' own. In a bit-vector script,
  an unbounded variable of sort `Int` and division by a symbolic integer are unsupported.

A command outside the supported language produces an `(error "…")` response.
The session continues with the next command. Use `get-info :error-behavior`
to check this behavior. The `solve` command prints the whole transcript and
exits with status 1 if any command failed. A check that returns `unknown`
counts as a successful command.

### Any mixture of theories

`(set-logic ALL)`, the name of a mixed logic such as `QF_UFDTNIA`, or no logic at all accept
every theory on this page in one script. Integers and reals have any size there. Sorts nest
freely: arrays of datatypes, functions of strings, datatypes with parameters, arrays indexed by
floats. Sorts and functions with parameters (`declare-sort`, `define-sort`, `match`) are read too.

```smt2
(set-logic ALL)
(declare-datatypes ((Order 0))
  (((order (price Int) (count (_ BitVec 8)) (note String)))))
(declare-const orders (Array Int Order))
(define-fun cost ((o Order)) Int (* (price o) (bv2nat (count o))))
(assert (= 1001 (+ (cost (select orders 0)) (cost (select orders 1)))))
(assert (> (price (select orders 0)) (price (select orders 1)) 1))
(assert (= (count (select orders 0)) (bvmul #x02 (count (select orders 1)))))
(assert (str.prefixof "gift" (note (select orders 0))))
(check-sat)
(get-value ((select orders 0) (select orders 1)))
```

The answer is `sat`, for example with prices 4 and 3 and counts 182 and 91.

A session first looks at what a script uses. A script that stays within one of the logics below
gets the engine of that logic, whatever its `set-logic` says, so `ALL` costs nothing there.
Anything else goes to one search over all theories. When a later command needs more, the session
continues on another engine with the same declarations, scopes and names. The same happens when
the engine of a logic gives up on a check, or in a script that names its logic, when a number
gets too large for it. A time or work limit covers all engines a check goes through.

What to expect of mixtures:

- `sat` always means that the assertions evaluated to true in the model.
- [Quantifiers](#quantifiers) may appear anywhere in a formula. A check with them can run
  without end, so give it a limit.
- Products of real variables are decided, though many of them together can take long, and
  [irrational](#irrational-values) solutions are found. Such a number can only take part in arithmetic. A model that needs one as an element of
  an array, or as an argument of a function or constructor, is `unknown`.
- Products of integer variables, and `div` and `mod` by a variable, are handled by lemmas. No
  procedure decides all of them.
- An uninterpreted sort has at least one element. Nothing assumes that there are more.
- Words have at most 512 bits.
- Division by zero, `hd` of an empty list and `fp.to_real` of a NaN have some value, the same
  for the same arguments.
- If an assertion cannot be read, the session reports an error, and `unknown` in place of a later
  `sat` as long as the scope of that assertion is open.
- Numeric optimization and `get-proof` are unsupported.

### Quantifiers

`forall` and `exists` work over every sort, nested and mixed with the other connectives, in
`ALL`, in logics such as `UFLIA`, `AUFLIRA`, `BV` or `UFDT`, and without `set-logic`.

```smt2
(set-logic ALL)
(declare-const a (Array Int Int))
(declare-const n Int)
(declare-fun twice (Int) Int)
(assert (forall ((i Int) (j Int))
  (=> (<= 0 i j n) (<= (select a i) (select a j)))))
(assert (= (select a n) 100))
(push)
(assert (exists ((i Int)) (and (<= 0 i n) (> (select a i) 100))))
(check-sat)
(pop)
(assert (forall ((x Int)) (= (twice x) (+ x x))))
(assert (> n 1))
(assert (= (select a 1) (twice 17)))
(check-sat)
(get-value ((select a 1) (twice 1000)))
```

The array is sorted up to `n`, so the first check is `unsat`. The second one is `sat` with 34
and 2000, and `get-model` defines `twice` as `(* 2 x0)`.

- For `unsat` the solver puts terms of the script in for the variables. It looks for terms that
  match parts of the formula. A `:pattern` tells it which parts. Without one it chooses them
  itself.
- For `sat` it takes a model of everything else and proves each quantified formula in it, for all
  values of the variables. If that fails, the values that refute the formula lead to the next
  instance.
- Where nothing but linear arithmetic or products of reals stand between the quantifiers, as in
  `LRA`, `LIA` and `NRA`, the check is a game. One player chooses the `exists` variables and wants
  the formula true, the other chooses the `forall` variables and wants it false. A player that has
  lost learns which earlier positions lose too. This also decides formulas with many
  alternations, and it finds values for free constants, irrational ones included.
- `(forall ((x S)) (= (f x) t))` defines `f` if `t` does not depend on `f`. The definition then
  replaces `f`, and a model prints it.
- `(forall ((x S)) (=> c (= (f x) t)))` gives `f` by [recursion](#recursive-functions) if `t` depends
  on `f` for other arguments than `x`.
- Named assertions with quantifiers appear in cores. They can be pushed, popped and assumed like
  others.
- Quantified logic is undecidable. A check may go on until its limit and then answer `unknown`,
  for example where every model has a function that neither a table nor a formula of the script
  describes. Set `--timeout`
  on the command line. In Rust use `Session::with_time_limit`, or
  `prove::Config::with_max_propagations` for a limit that gives the same answer on every
  machine.
- Satisfiable scripts that quantify over arrays or datatypes with values of an uninterpreted
  sort in them are often `unknown` whatever the limit.
- `get-model` reports an error if a function is defined through floating-point operations.
  `get-value` still works.

### Recursive functions

`define-fun-rec` and `define-funs-rec` define functions by values of the same functions.

```smt2
(set-logic ALL)
(declare-datatypes ((List 0)) (((nil) (cons (head Int) (tail List)))))
(define-fun-rec len ((x List)) Int
  (match x ((nil 0) ((cons h t) (+ 1 (len t))))))
(define-fun-rec app ((x List) (y List)) List
  (match x ((nil y) ((cons h t) (cons h (app t y))))))
(push)
(assert (not (forall ((x List) (y List))
  (= (len (app x y)) (+ (len x) (len y))))))
(check-sat)
(pop)
(declare-const a List)
(declare-const b List)
(assert (= (app a b) (cons 1 (cons 2 (cons 3 nil)))))
(assert (> (len a) (len b) 0))
(check-sat)
(get-value (a b (len (app b b))))
```

The first check is `unsat`, which is shown by induction. The second one is `sat`. `a` is
`(cons 1 (cons 2 nil))`, `b` is `(cons 3 nil)` and the last value is 2.

- As in the standard, a definition is an axiom: the function has this value for all arguments. No
  function satisfies `(define-fun-rec f ((n Int)) Int (+ (f n) 1))`, so every check after it is
  `unsat`.
- For `sat` the solver has to prove that there is a function like that. It does so by finding
  something that gets less with each step and cannot do so forever: an integer, a bit-vector, the
  size of a value of a datatype, the length of a string, or several of them in order. Functions
  that use each other are looked at together. Where a recursion has no end, it looks for a value
  that satisfies the definition there. If it finds no proof, `sat` becomes `unknown`.
- Claims about all values are proven by induction over the constants of a script and over the
  arguments that get less. If a proof needs [other facts](#facts-found-on-the-way), the solver
  looks for them.
- A claim that is false for small values is refuted by computing it for some of them. If it is
  about declared constants instead of `forall`, `get-value` prints these values.
- The commands work in `ALL`, in logics with quantifiers and in logics of numbers.
  In other logics they work if the whole script is known at the start, as with
  `bitwright solve file.smt2`. Where commands arrive one by one, set `ALL` before them.

#### Facts found on the way

Many claims do not follow by one induction. Here `rev` reverses a list, and `onto` does the same
with an accumulator.

```smt2
(set-logic ALL)
(declare-datatypes ((List 0)) (((nil) (cons (head Int) (tail List)))))
(define-fun-rec app ((x List) (y List)) List
  (match x ((nil y) ((cons h t) (cons h (app t y))))))
(define-fun-rec rev ((x List)) List
  (match x ((nil nil) ((cons h t) (app (rev t) (cons h nil))))))
(define-fun-rec onto ((x List) (y List)) List
  (match x ((nil y) ((cons h t) (onto t (cons h y))))))
(push)
(assert (not (forall ((x List)) (= (rev (rev x)) x))))
(check-sat)
(pop)
(push)
(assert (not (forall ((x List)) (= (onto x nil) (rev x)))))
(check-sat)
(pop)
(assert (not (forall ((x List) (y List))
  (= (rev (app x y)) (app (rev x) (rev y))))))
(check-sat)
```

The answers are `unsat`, `unsat` and `sat`. The first claim rests on
`rev(app(x, cons(h, nil))) = cons(h, rev(x))`, which the script does not mention.

- The solver builds small terms from the functions that a claim is about and computes them for 96
  tuples of values. Two terms that always agree make a conjecture, and so does a condition that
  always holds when another one does.
- A conjecture counts once it is proven by induction from the assertions and from conjectures
  proven before it. One that is not proven is dropped, so it cannot make an answer wrong.
- This covers functions over datatypes, integers and Booleans whose recursion ends. A proof can
  still be out of reach: if it needs a large term, or an induction over something else than an
  argument, such as the length of a list. You can then assert the missing fact for all values, or
  prove it first in a scope of its own.

#### Axioms with recursion

An axiom can define a function by recursion as well, for all arguments or for those that satisfy a
condition.

```smt2
(set-logic UFNIA)
(declare-fun pow2 (Int) Int)
(assert (= (pow2 0) 1))
(assert (forall ((i Int)) (=> (> i 0) (= (pow2 i) (* 2 (pow2 (- i 1)))))))
(assert (forall ((i Int) (j Int)) (=> (and (<= 0 i) (< i j)) (< (pow2 i) (pow2 j)))))
(declare-const k Int)
(assert (> k 3))
(assert (= (mod (pow2 k) 7) 4))
(check-sat)
(get-value (k (pow2 k) (pow2 40)))
(get-model)
```

The answer is `sat` with `k` equal to 5, and `get-model` prints `pow2` with `define-fun-rec`.

- In a model the formula is the definition of the function wherever its condition holds.
  Elsewhere the function has a table as usual. Arguments can also be terms without variables, as in
  `(forall ((a Int)) (= (f k a) (f (- k 1) a)))`.
- Other formulas about the function, such as the third assertion, are proven by induction. If a
  proof fails, the solver looks for values that refute the formula. If it finds none, the answer
  is `unknown`.
- It looks for models with small arguments first.
- If a script has only values, at least four next to each other as in `(= (pow2 0) 1)` to
  `(= (pow2 3) 8)`, the solver tries `f(i) = a * f(i - 1) + b` with the numbers that fit. A
  model has to satisfy all assertions as always, and a contradiction with this guess proves
  nothing.

### Irrational values

Values that are no fractions are printed as roots of polynomials.

```smt2
(set-logic NRA)
(declare-const x Real)
(assert (>= x 0.0))
(assert (forall ((y Real)) (=> (> y x) (> (* y y) 2.0))))
(assert (forall ((y Real)) (=> (and (<= 0.0 y) (< y x)) (< (* y y) 2.0))))
(check-sat)
(get-value (x (* x x) (< 1.414 x 1.415)))
```

The value of `x` is `(root-obj (+ (^ x 2) (- 2)) 2)`, the second smallest root of `x² - 2`. SMT-LIB
has no notation for such numbers, and this one is that of Z3. The solver computes with them
exactly, so the other two values are `2.0` and `true`. The engine for `QF_NRA` can name a number
instead, as [described there](#real-products-and-symbolic-division).

### Real values in floating-point scripts

Real literals and constant arithmetic can supply an exact argument to
`to_fp`. The conversion rounds once in the requested mode. For example,
the following number is exactly halfway between two binary16 values.

```smt2
(set-logic QF_BVFPLRA)
(define-fun midpoint () Real (/ 2049.0 2048.0))
(declare-const x Float16)
(assert (= x ((_ to_fp 5 11) RNE midpoint)))
(assert (< (fp.to_real x) midpoint))
(check-sat)
(get-value ((fp.to_real x)))
(push 1)
(assert (= x ((_ to_fp 5 11) RTP midpoint)))
(check-sat)
(pop 1)
```

Nearest-even chooses 1, so the first check returns `sat` and the query
reads `1.0`. Rounding toward positive infinity chooses the next number,
so the second check returns `unsat`.

Finite inputs to `fp.to_real` give their exact real value. Both zeros
give 0. For a NaN and each signed infinity the conversion is unspecified.
The solver makes a consistent choice for each of these three inputs in
each format. You can compare the results, select them with `ite` and
read them in a model. An alias introduced by `:named` still denotes its
original expression when the next check changes the assignment.

The exact constant evaluator supports decimals, fractions, addition,
subtraction, multiplication and division by a nonzero constant. The
numerator and denominator of each intermediate result must fit the
1,280-bit arithmetic used here. Symbolic comparisons accept formats with
2 to 11 exponent bits and 2 to 53 significand bits. Comparison constants
can be fractions with up to 90 bits on each side after reduction, or
values exactly representable in binary64. These scripts support real
projections and ground terms. Use [`ALL`](#any-mixture-of-theories) to declare free
real variables or to calculate with projections.

### String sessions

Choose `QF_S` or `QF_SLIA` before declaring variables, starting scopes or
adding assertions. For example, a single code point can take several bytes
when encoded as UTF-8. Its string length is still one.

```smt2
(set-logic QF_SLIA)
(declare-const x String)
(assert (= (str.to_code x) 955))
(check-sat)
(get-value ((str.len x) (str.++ "[" x "]")))
(push 1)
(assert (str.in_re x (re.* (re.range "0" "9"))))
(check-sat)
(pop 1)
(check-sat)
```

The three checks return `sat`, `unsat` and `sat`. The value query gives
`1` and `"[\u{3bb}]"`. The string contains a Greek lambda. The extra
assertion asks for a string of decimal digits, which excludes lambda.

Use doubled quotation marks inside a literal. For code points outside
printable ASCII, use `\uXXXX` or `\u{...}`. The maximum code point is
`\u{2ffff}`. Length, indexing and substring operations count code
points. Positions start at zero.

- Build words with `str.++`. Test equality, order, containment, prefixes
  and suffixes. Use `str.len`, `str.at`, `str.substr`, `str.indexof`,
  `str.replace` and `str.replace_all` for indexing and editing.
- Use `str.to_code` and `str.from_code` to convert a single character.
  Decimal conversion uses `str.to_int` and `str.from_int`. The result of
  `str.to_int` is `(- 1)` on an empty or nondecimal string.
- Use `str.in_re` for membership. Build languages with `str.to_re`,
  `re.range`, `re.++`, `re.union`, `re.inter`, `re.diff`, `re.comp`, `re.*`,
  `re.+`, `re.opt`, `re.allchar`, `re.none` and `re.all`.
  Use `((_ re.^ 3) pattern)` for exactly three repetitions, or
  `((_ re.loop 2 4) pattern)` for two through four repetitions.
  `str.replace_re` replaces the earliest shortest match, including
  an empty match. `str.replace_re_all` replaces successive nonempty
  matches and leaves intervening characters untouched.
- Use `let` and nullary `define-fun` for local abbreviations and named
  constants. Declare variables of sort `String`, `Int` or `Bool`.
  Regular-language variables, positive-arity function declarations and
  combinations with other theories are unsupported. Use `reset` to
  leave the string session.

String search is incomplete. Bitwright propagates length intervals,
compares word boundaries and counts, and uses regular-language derivatives.
For example, if `x` is surrounded by runs of `a` and the entire string
equals `"aaabaaabaa"`, both `b` characters must occur in `x` with exactly
three `a` characters between them. The solver can reuse that information
in other equations. If both `x ++ y` and `y ++ x` are fixed strings, the
second must be a rotation of the first. The solver can find possible
splits by looking for the second string in two copies of the first,
including overlapping occurrences and both endpoints.

It checks proposed models against the original assertions and assumptions.
Failure to find a model within a search bound leaves a check `unknown`
unless the solver has an independent contradiction. Integer computation
uses checked signed 128-bit arithmetic. Large expressions, lengths and
automata can exceed resource limits. A string session can return
nonminimal cores and unsatisfiable assumptions. It does not emit proofs.

### Free datatypes

Select `QF_DT` for free datatypes or `QF_UFDT` to include
uninterpreted functions and sorts. Select the logic before declarations,
assertions or scopes. A datatype value is a finite tree of constructors.
Constructor names distinguish alternatives and each field has a
selector. This script checks whether a list can contain itself as a
proper tail.

```smt2
(set-logic QF_DT)
(declare-datatype List ((nil) (cons (head Bool) (tail List))))
(declare-const xs List)
(assert ((_ is cons) xs))
(push 1)
(assert (= xs (tail xs)))
(check-sat)
(pop 1)
(assert (= xs (cons true nil)))
(check-sat)
(get-value (xs (head xs) (tail xs)))
```

The answers are `unsat` and `sat`. The three values are `(cons true nil)`,
`true` and `nil`. Use an indexed tester like `((_ is cons) xs)` to check
the constructor, or an exhaustive `match` to branch on it. A selector
such as `(head nil)` is legal. The solver can choose a result of the
right sort, and must return the same result for equal inputs in that
model.

Use `declare-datatype` for a single type or `declare-datatypes` for
mutually recursive types. Each type needs a finite inhabitant. Fields
can refer to `Bool` or declared datatypes and, in `QF_UFDT`, to
uninterpreted sorts. Definitions with `define-fun` must be nonrecursive. See
[Recursive functions](#recursive-functions) for others.
Type parameters and combinations with other theories are unsupported.
Use `reset` before switching to another logic.

A function can take several arguments and return a datatype, a Boolean
or a member of an uninterpreted sort. In this example the first check
requires the same call to return two different colors.

```smt2
(set-logic QF_UFDT)
(declare-sort Site 0)
(declare-datatype Color ((red) (blue)))
(declare-const a Site)
(declare-const b Site)
(declare-fun paint (Site Bool) Color)
(assert (= (paint a true) red))
(assert (= (paint b true) blue))
(check-sat-assuming ((= a b)))
(check-sat)
(get-value ((paint a true) (paint b true)))
(get-model)
```

The answers are `unsat` and `sat`. The values are `red` and `blue`.
The second check can choose distinct sites. In `get-model`, abstract
elements carry their nominal sort. A function definition gives a total
interpretation, including a default for unobserved arguments. The same
interpretation answers subsequent `get-value` requests. You can use a
qualified abstract value from this model as an argument in those requests.

The solver shares codes for terms known to be equal, tracks constructor
tags and orders observed recursive fields below their parents. It checks
finite domain sizes and can assign distinct values directly. If calls to
one function must have distinct results and all arguments except one
are fixed, the remaining arguments must also be distinct. A shared
index propagates equalities through nested calls. When a
proposed model gives different results for equal selector or function
arguments, it adds congruence constraints and tries again. For large
sets of disequalities over enumerations, it can also look for a group of
pairwise distinct terms too large for the domain, or try a coloring.
The solver checks every model against the original assertions and
assumptions. Resource limits, including a limit on
refinement rounds, can leave a check `unknown`. Datatype sessions do
not emit proofs. Cores and unsatisfiable assumptions can include
redundant entries.

### Arithmetic sessions

Select a logic before declaring variables. The session supports the following
quantifier-free fragments. Use `reset` to change logic, or [`ALL`](#any-mixture-of-theories)
to combine them with other theories.

| Logic | Variable sort | Typical constraint |
| --- | --- | --- |
| `QF_IDL` | `Int` | `(<= (- finish start) 8)` |
| `QF_RDL` | `Real` | `(< (- finish start) (/ 1 3))` |
| `QF_LIA` | `Int` | `(= (+ (* 2 x) (* 3 y)) 11)` |
| `QF_NIA` | `Int` | `(= (* width height) 84)` |
| `QF_UFNIA` | `Int` | `(= (price (* width height)) 50)` |
| `QF_LRA` | `Real` | `(< (+ x (* 1.5 y)) 10)` |
| `QF_NRA` | `Real` | `(<= (+ (* x x) (* y y)) 1)` |
| `QF_UFNRA` | `Real` | `(= (cost (* x y)) 0.5)` |
| `QF_LIRA` | `Int`, `Real` | `(= (to_int price) units)` |
| `QF_UFIDL` | `Int` | `(<= (- (finish task) start) 8)` |
| `QF_UFLIA` | `Int` | `(= (+ (cost a) (* 2 (cost b))) 17)` |
| `QF_UFLRA` | `Real` | `(< (price item) (/ 7 2))` |
| `QF_UFLIRA` | `Int`, `Real` | `(<= (cost units) price)` |
| `QF_ALIA` | `Int`, `(Array Int Int)` | `(= (select a i) (+ i 1))` |
| `QF_AUFLIA` | `Int`, `(Array Int Int)` | `(= (select (f i) j) 5)` |

Each supports Boolean combinations, `push`, `pop`, `check-sat-assuming`,
named assertions, cores, models and value queries. The numeric solvers
work on the current assertion set at each check. They share the search
limits and deadline with the Boolean search. Numeric optimization
and `get-proof` in these logics are unsupported. The standalone
`smtlib::import` API continues to accept integers whose ranges fit
bit-vector expressions.

#### Functions over numbers

Choose `QF_UFIDL`, `QF_UFLIA`, `QF_UFLRA`, `QF_UFLIRA`, `QF_UFNIA` or `QF_UFNRA` to add uninterpreted
functions, predicates and abstract sorts. Function arguments and results
can use `Bool`, the logic's numeric sorts and declared sorts of arity zero.
For chains of applications, the solver can give independent groups of
arguments different values by shifting each group by a whole number.
This preserves all differences within each group. Bitwright still checks
that equal argument tuples have equal results before returning `sat`.

```smt2
(set-logic QF_UFLIA)
(declare-sort Product 0)
(declare-const a Product)
(declare-const b Product)
(declare-fun price (Product) Int)
(assert (= (price a) 7))
(assert (> (price b) 8))
(check-sat)
(get-value ((= a b) (price a)))
(push 1)
(assert (= a b))
(check-sat)
(pop 1)
(check-sat)
```

The first check returns `sat`. The products must be different and the price
of `a` is 7. Equating the products forces their prices to agree, so the
second check returns `unsat`. After `pop` the script is satisfiable again.

The solver first treats applications as variables. It checks each candidate
model for calls that agree on every argument but have different results.
Each disagreement adds an implication requiring equal outputs on equal
inputs. The search repeats within the same check budget. With an explicit
finite domain the solver can also refute every possible choice using known
function rows. A missing row leaves that choice open.

A model supplies a default value for tuples outside its table. `get-model`
and `get-value` use the same interpretation, including for a new tuple.
A definition that introduces a fresh application after `check-sat` needs
a new check before the model can be read. Use `reset` to change logics.
All numeric bounds on the selected logic still apply. In `QF_UFIDL`,
comparing two argument expressions may require a constraint outside
difference logic. Such a refinement can leave the answer `unknown`.

#### Integer arrays

Use `QF_ALIA` for linear integer arithmetic with arrays of sort
`(Array Int Int)`. Use `QF_AUFLIA` to include uninterpreted functions
and predicates. This is a solver session feature. Array operations include
`select`, `store`, `ite`, equality and `distinct`. Bitwright also accepts
`((as const (Array Int Int)) 0)` for the array whose entries are all zero.

```smt2
(set-logic QF_ALIA)
(declare-const a (Array Int Int))
(declare-const i Int)
(declare-const j Int)
(assert (= (select a i) 4))
(define-const b (Array Int Int) (store a j 9))
(check-sat)
(check-sat-assuming ((distinct i j) (= (select b i) 9)))
(check-sat-assuming ((= i j)))
(get-value ((select b i)))
```

The answers are `sat`, `unsat`, `sat` and `(((select b i) 9))`. The
first assumption query writes at a different index, so the read at `i`
still returns 4. In the next query both indices coincide and the write
determines the answer.

An array model contains a default integer and a finite set of updates.
Equality covers every index. Two arrays may differ at an index that never
appears in a user assertion. The solver can introduce a private index to
witness this difference. When it follows a chain of writes and equalities
to a contradiction, it records the conditions that made the read follow
that path. New assumptions can change the path.

Array arguments and results of functions use the same interpretation in
`check-sat`, `get-model` and `get-value`. Nested arrays, arrays of reals
and quantified constraints are outside this fragment. Large combinations
of symbolic indices and choices can exhaust the work limit.

#### Difference constraints

Select `(set-logic QF_IDL)` at the start of a solver session to declare integer
variables. Bitwright accepts Boolean combinations of difference constraints.
For instance, `(<= (- finish start) 8)` limits the time between two events.
A single variable can also be compared with a constant. Offsets, strict
comparisons, equality, `distinct`, and Boolean assumptions are supported.

```smt2
(set-logic QF_IDL)
(declare-const start Int)
(declare-const finish Int)
(assert (! (>= (- finish start) 3) :named duration))
(assert (! (= start 5) :named release))
(push 1)
(assert (! (< finish 8) :named deadline))
(check-sat)
(get-unsat-core)
(pop 1)
(check-sat)
(get-value (start finish))
```

The first check is unsatisfiable. All three assertions are needed. After
`pop`, a schedule with `start = 5` and `finish = 8` satisfies both remaining
assertions.

A bound `x - y <= c` gives a directed edge from `y` to `x` of weight `c`.
A negative cycle proves that the inequalities cannot hold together.
Otherwise distances give an integer model after translating the origin
to zero. Bitwright orders the first scan by traversing the edges in
reverse postorder. On an acyclic graph this puts each predecessor before
its successors, even if a script declares a long chain backwards. A clause with two alternatives can leave the other bound open
when one holds. For more general Boolean structure, Bitwright learns a
clause excluding each inconsistent set of comparisons and searches again.
Cores refer to the original assertions and assumptions. Integer values
and new comparisons in `get-value` use the same assignment.

In `QF_RDL`, strict bounds really are open. The solver scales rational
edge weights by a common denominator and a factor larger than the number
of vertices. It then subtracts one unit from each strict upper bound.
This leaves every positive simple cycle nonnegative and exposes a zero
cycle containing a strict inequality as a contradiction. Dividing a
witness by the scale gives a rational model. The resulting integer
weights in both difference logics must fit in `[-2^88, 2^88 - 1]`. Larger ones go
to the [combined search](#any-mixture-of-theories).

When both branches of a Boolean choice limit the same difference,
Bitwright can use the weaker bound immediately. For example, if
`finish - start` is either 1 or 3, it is always at least 1 and at
most 3. Propagating these bounds along a chain can detect an impossible
deadline before choosing any branches. The original alternatives still
rule out a duration of 2. The same reasoning applies to bounds on a shared
linear expression. Large Boolean combinations of comparisons can
go directly to the SAT solver as clauses. If expanding a shared
expression would cost too much, the circuit encoder preserves sharing.

#### Resource constraints

A pair of jobs sharing a machine can require either `x + 3 <= y` or
`y + 4 <= x`. If a job can choose a lane, the exclusion can depend on
two Boolean choices. For example, the following assertion says that
jobs `x` and `y` cannot overlap if both use the first lane.

```smt2
(assert (or (not x_first) (not y_first)
            (<= (+ x 3) y) (<= (+ y 4) x)))
```

For small integer schedules, Bitwright can combine these exclusions with
a clause requiring each job to pick at least one lane. It checks every
pair on every lane before deriving a capacity bound. That bound can
ignore extra constraints, so a schedule that fits the available capacity
still needs to satisfy the original formula. If even the relaxed problem
is infeasible, the original one is infeasible too.

For chains of tasks that each use one machine, the solver can move a
task along a critical path. On large schedules, only the part of the task
order affected by the move needs to be sorted again. If a move creates a
cycle, the solver discards that order. A successful schedule must still
pass the original constraints. An unsuccessful attempt leaves the question
open. A search that pauses
to try a different ordering keeps its pending branches. Running out of
search budget cannot establish infeasibility.

#### Finite integer choices

Suppose each site can ship zero or three units from a stock of five.
A truck can take at most six units in total, and the sites can store at
most fourteen units between them. With four sites, two have to ship.
A site only affects the others through the two totals.

Bitwright can split a formula at shared bounds like these and build a
graph for each component. A path assigns the local variables and
records the contribution to each bound. Partial assignments that agree
on every value needed later can share the rest of the path. The solver
combines paths across components and checks all shared bounds. If the
graphs or the search would exceed their limits, it falls back to the
general solver when the remaining budget allows.

When several machines can do the same work, their assignments may be
interchangeable. Names such as `use_4_2` and `use_4_3` suggest a swap of
machines 2 and 3. Bitwright checks that the swap preserves all clauses,
including arithmetic comparisons and temporary assumptions. It can
then prefer the earlier machine on first use. A new check repeats the
test, since an assumption could require machine 3 specifically.

For bounded integers, the solver can also try assigning an endpoint of
a range and propagating its consequences. It checks a complete assignment
before accepting it. Failure to find a model this way leaves the question
open because an interior point may still work.

Two simple checks can resolve a set of requests competing for slots.
Adding the mandatory demand and capacity inequalities may cancel all
variables and leave an impossible inequality. For example, three requests
that each need a slot cannot share two slots of capacity one. If total
capacity suffices, a subset of requests might still share too few slots.
With disjoint unit requests and disjoint capacity rows over binary
variables, Bitwright can find a matching or prove such a local shortage.
Extra constraints are checked on the actual assignment.

The same counting argument can apply to a block of time. For each task
with several possible starts, count the least load it places inside a
chosen interval. If the combined minimum exceeds capacity in that
interval, the schedule is impossible. A nearly full interval can also
rule out just one start and force a later task to move.

#### Linear constraints

`QF_LIA` and `QF_LRA` allow sums of variables, multiplication by constants
and numeric `ite`. Real terms also support decimals and division by a
nonzero rational constant. Integer terms support `abs`, `div` and `mod`
by nonzero integer constants and `((_ divisible n) x)` for a positive
32-bit index. Remainders are nonnegative even for negative divisors.

```smt2
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (= (+ (* 2 x) (* 3 y)) 11))
(assert (>= x 0))
(assert (>= y 0))
(assert (= (mod x 2) 0))
(check-sat)
(get-value (x y))
(push 1)
(assert (> y 1))
(check-sat)
(pop 1)
```

The unique first solution is `x = 4`, `y = 1`. Requiring `y > 1` makes
the system unsatisfiable.

The solver uses the graph procedure when the active constraints are
differences. Otherwise it maintains a sparse simplex tableau during
Boolean search. It compares strict real bounds symbolically, solves
integer equations, propagates integer ranges and can split fractional
solutions into complementary integer bounds. If an integer cut relies
on a bound selected by Boolean search, its clause also records that
premise. Backtracking can therefore disable the cut.

A conjunction that bounds each integer to one value or two consecutive
values can use a smaller search. Each two-value choice becomes a Boolean.
When a weighted sum reaches its limit, any remaining choice that would
exceed the limit is forced off. The solver keeps track of which choices
justified that inference so it can backtrack.

Repeated checks can reuse an existing numeric model. An extension
checks new assertions and assumptions at that assignment, including
any comparisons introduced since the last check. A failed replay
triggers another search. After a refutation, the solver can reuse its
core while the assertion stack and ordered assumptions stay the same.

For disjunctions that prevent task overlap, the solver can derive
capacity constraints. On one shared resource a task must start after
some subset of the other tasks, with at most the total idle time to
spare. This can rule out a range of starts at once. Heuristic schedules
must pass all original constraints. Failure to find a schedule leaves
the question open for exact search.

Variables have no fixed word width. Arithmetic uses checked signed
128-bit numerators and denominators. Where they do not fit, the
[combined search](#any-mixture-of-theories) with numbers of any size gets
a turn. A term outside the supported fragment can produce a command
error or `unknown`. Integer search can also reach
a work limit. A limit never proves infeasibility. Use
`(get-info :reason-unknown)` after an inconclusive check.

A Boolean choice can also determine which real value precedes another.
Ignoring distances gives a simpler problem that still requires every
strict ordering to be respected. For example, `a + 3 <= b` implies
`a < b`. If every choice leads to a contradiction even with the distances
removed, the original question is unsatisfiable. Otherwise, the arithmetic
solver still has to check the distances.

In real linear problems, several choices made by Boolean variables can
jointly control a resource bound. For disjoint groups the solver can count
how many true or false choices each group needs. It can also propose
assignments by balancing the groups or routing demands through a network
where several shipments can share an activation cost. It accepts a
candidate only after exact checks on the original rows. Failed searches
leave the regular linear solver available.

For dense integer systems the solver can use floating-point arithmetic to
look for a point near the bounding planes. It checks every constraint on
the proposed integer point exactly. Failing to find a point this way gives
no evidence of infeasibility.

#### Integer products and symbolic divisors

Use `QF_NIA` for products of integer expressions. For example, find the
dimensions of a rectangle with area 84 and perimeter 38.

```smt2
(set-logic QF_NIA)
(declare-const width Int)
(declare-const height Int)
(assert (and (> width 0) (< width height)))
(assert (= (+ width height) 19))
(assert (= (* width height) 84))
(check-sat)
(get-value (width height (* width height)))
(check-sat-assuming ((> width 7)))
```

The first check returns `sat` with width 7 and height 12. Increasing
the width while keeping it smaller than the height is `unsat`.

The solver shares products between comparisons and derives ranges
from the current assertions and assumptions. For example, a bound
`(* x x) <= 20` implies `-4 <= x <= 4`. When all independent inputs
have finite bounds, a bit-vector search covers the entire range.
The widths account for signed values and intermediate products.

For open ranges the solver can try small witnesses or replace products
with fresh integers and add consequences of the multiplication laws.
A contradiction in this relaxation proves `unsat`. A candidate must
satisfy the original constraints. Exhausting a trial range without a
witness yields `unknown`. General nonlinear integer search is incomplete.
The same numeric representation limits apply as for linear integer arithmetic.

Use `QF_UFNIA` for functions over integer products. Both nonlinear integer
logics allow symbolic divisors in `div` and `mod`. For a nonzero
divisor `d`, the quotient `q` and remainder `r` are the unique integers
satisfying `x = d*q + r` and `0 <= r < abs(d)`.

```smt2
(set-logic QF_UFNIA)
(declare-fun capacity (Int) Int)
(declare-const d Int)
(assert (= d (capacity (* 3 4))))
(assert (= (capacity 12) (- 5)))
(check-sat)
(get-value ((div (- 17) d) (mod (- 17) d)))
(check-sat-assuming ((= (mod (- 17) d) (- 2))))
```

The quotient is 4 and the remainder is 3. The second check returns
`unsat`. With a zero divisor both operations have unspecified results.
Each operation must give the same answer on equal arguments. For
example, after asserting `(= (div x 0) 7)`, a check with `x = 3` and
`(distinct (div 3 0) 7)` is unsatisfiable. The value of `(mod x 0)`
is independent. Use `get-value` to query those terms in a model.

#### Real products and symbolic division

Use `QF_NRA` for products and quotients of real expressions. Add
uninterpreted functions and sorts with `QF_UFNRA`. This example asks
whether two coordinates in a disk can have a product greater than one.

```smt2
(set-logic QF_NRA)
(declare-const x Real)
(declare-const y Real)
(assert (<= (+ (* x x) (* y y)) 2))
(check-sat-assuming ((> (* x y) 1)))
(check-sat-assuming ((= x 1) (= y 1)))
(get-value ((* x y) (/ y x)))
```

The first answer is `unsat` because `(x - y)² >= 0` implies
`2xy <= x² + y²`. The second answer is `sat`. Both values are one.
Division by zero has an unspecified result. Equal inputs must still
give equal results. For example, an assertion that `(/ x y)` equals
two only implies `x = 2y` when `y` is nonzero.

Bitwright checks rational assignments and can also find exact irrational
solutions. In this example the two coordinates on a unit circle are equal.
Substituting `y = x` gives `2x² = 1`. Only the positive root satisfies
the last assertion.

```smt2
(set-logic QF_NRA)
(declare-const x Real)
(declare-const y Real)
(assert (= (+ (* x x) (* y y)) 1))
(assert (= x y))
(assert (> x 0))
(check-sat)
(get-value (x y (* x y)))
```

The result can look like this.

```text
sat
((x (as @bw_real_1_0 Real)) (y (as @bw_real_1_0 Real)) ((* x y) (/ 1.0 2.0)))
```

The repeated identifier denotes the same exact irrational number. To
inspect its value, use the identifier that the solver returned in a
subsequent `get-value` command on that model. For example, with this
output, `(get-value ((< 0.707 @bw_real_1_0 0.708)))` returns true. The
identifier belongs to this model only. It cannot be used in assertions
or carried across solver checks. Its spelling can change. The value can also be
printed as [a root of a polynomial](#irrational-values).

A model can use two successive square roots. For example, the following
query needs both `√2` and `√3`. The second check asks whether their
product has square 6.

```smt2
(set-logic QF_NRA)
(declare-const x Real)
(declare-const y Real)
(assert (= (* x x) 2))
(assert (= (* y y) 3))
(assert (and (> x 0) (> y 0)))
(check-sat)
(get-value ((= (* x x y y) 6)))
```

The answers are `sat` and `(((= (* x x y y) 6) true))`. More generally
the solver can represent `u + v√e`, where `u`, `v` and `e` have the form
`a + b√d` with rational coefficients and one positive rational `d`.
This also covers nested roots such as `√(1 + √2)`. It only introduces
a second generator after checking that the new square root is real
and independent of the first one.

The solver can also use an isolated real root of a single polynomial
of degree up to ten. For example, the following system has a solution
with `x = ∛2` and `y = 1/x`.

```smt2
(set-logic QF_NRA)
(declare-const x Real)
(declare-const y Real)
(assert (= (* x x x) 2))
(assert (= (* x y) 1))
(check-sat)
(get-value ((< 1 x 2) (= (* y y y) 0.5)))
```

The result is `sat` and both comparisons are true. A polynomial and a
rational interval identify the root. Bitwright checks the polynomial
and isolates the chosen root before using it. It can also represent
up to two independent real cube roots of small rationals and express
related roots, such as `∛6 = ∛2 · ∛3`, using the same two generators.

Some comparisons can be settled before constructing a model. If the
square of a real variable is known, the solver can compare both possible
signs. If an equation reduces to a polynomial in one variable, a Sturm
sequence can count its distinct real roots. A count of zero rules out the
equation. An explicit disequality can also rule out a root when the
polynomial vanishes at the excluded value. The solver counts that root
once even if it is repeated or excluded more than once. When there is
only one possible root left, the solver can use a rational value in the
other constraints after checking it against the original polynomial.
If counting overflows, the solver can first divide out a factor for an
explicitly forbidden root. It requires a zero remainder at each division
and retries the count only when the polynomial degree decreased.

Some systems involve both an odd-degree root and a square root.
Two coordinates can use the same square root at different scales and
with opposite signs. The solver tries the signs and checks every
assertion using exact arithmetic. A later query can compare these
coordinates or divide by a coordinate already known to be nonzero.

```smt2
(set-logic QF_NRA)
(set-option :produce-models true)
(declare-const x Real)
(declare-const a Real)
(declare-const b Real)
(assert (= (* x x x x x) 2))
(assert (= (* a a) 1000003))
(assert (= (* b b) 9000027))
(assert (< a 0))
(assert (> b 0))
(check-sat)
(get-value ((= (/ (* x b) (* x a)) (- 3))))
```

Here the ratio is exactly `-3`. The fifth root cancels because the
same nonzero factor appears above and below the fraction bar.

Search is incomplete. Failure to certify a root, large coefficients,
and combinations with uninterpreted functions can still leave a query
`unknown`.

For proofs, Bitwright can eliminate variables using mandatory equations,
check all roots of a univariate quadratic, or bound polynomials by signs,
intervals and exact coefficients over a box. It can also bound quadratic
forms on certain three-dimensional cones. When those methods are
inconclusive, it can multiply nonnegative inequalities and use bounds
from squares. Replacing each distinct monomial with a free real variable
gives a linear relaxation. If that relaxation is infeasible, the original
system is infeasible too. A feasible point still has to satisfy the original
polynomials. Exhausting a set of samples never establishes `unsat`.

The solver can eliminate a shared variable from two inequalities when
the signs of the polynomial coefficients justify the direction of the
comparison. It can also use finite sets of powers directly. In the
example below, the only possible products of the two squares are
6, 10, 12 and 20. No approximation to a square root is needed.

```smt2
(set-logic QF_NRA)
(declare-const x Real)
(declare-const y Real)
(assert (or (= (* x x) 2) (= (* x x) 4)))
(assert (or (= (* y y) 3) (= (* y y) 5)))
(assert (= (* x x y y) 8))
(check-sat)
```

To prove `unsat` this way, the solver must exclude every combination.
If a tuple survives, other constraints may still rule it out.

#### Mixed integers and reals

Use `QF_LIRA` or `QF_UFLIRA` to combine linear integer and real arithmetic
in one session. `to_real` embeds an integer exactly. `to_int` returns the
greatest integer less than or equal to its argument. `is_int` tests whether
a real has an integral value. For example, a reading of -1.5 belongs to
the interval [-2, -1).

```smt2
(set-logic QF_LIRA)
(declare-const reading Real)
(declare-const bucket Int)
(assert (= reading (- 1.5)))
(assert (= bucket (to_int reading)))
(check-sat)
(get-value (bucket (is_int reading)))
(push 1)
(assert (= reading (to_real bucket)))
(check-sat)
(pop 1)
```

The first check gives `sat` with `bucket` equal to `(- 2)` and
`(is_int reading)` equal to `false`. The second gives `unsat`. The solver
uses the exact inequalities `bucket <= reading < bucket + 1`. It only
branches on fractional values of variables that must be integral.

## Rule obligations

`smtlib::rule_obligation(rule, widths)` states a rule's soundness at one width assignment: the
parameters are free, the guard is asserted, and the two sides are asserted to differ. It is
translated from the rule itself, not from expressions built through the canonicalizing
constructors, so nothing stands between the rule and the proof. `unsat` proves the rule at those
widths; `sat` comes with a counterexample. A rule with floating-point operations gives a
`QF_BVFP` script, and the assignment lists its rounding-mode parameters after the widths, each
as an index in `RoundingMode::ALL` (`bitwright smt` writes one obligation per mode).

```rust
use bitwright::rules::RuleProgram;
use bitwright::smtlib;

let src = "bitwright 1;
group g {
    #[allow(BW0407)]
    rule mask<W>(x: W, c: const W) { x & c => x if zero_bits(x, ~c) }
}";
let program = RuleProgram::compile(src).map_err(|e| e.to_string())?;
let rule = program.rule("g::mask").unwrap();
assert!(rule.admits(&[256]));
let script = smtlib::rule_obligation(rule, &[256]).map_err(|e| e.to_string())?;
assert!(script.contains("(declare-const |x| (_ BitVec 256))"));
# Ok::<(), String>(())
```

From the command line, `bitwright smt rules.bwr | z3 -in` (or `| bitwuzla`) prints one answer
per obligation; every answer must be `unsat`.

## Solvers

bitwright runs no other solver itself. Its nightly tests run every kind of script it writes
through both z3 and bitwuzla: exported expressions evaluated at random points, every built-in
rule proved at widths up to 512, simplification results proved equal to their inputs (with
extension calls as uninterpreted functions), and rewrites proved under the constraints they rely
on. Both read a script from standard input:

```text
bitwright smt rules.bwr | z3 -in
bitwright smt rules.bwr | bitwuzla
```

On the widest obligations (shifts and division at 256 bits) each gives up on a few, not always
the same ones. A per-query time limit is `-t:<ms>` for z3 and `--time-limit-per=<ms>` for
bitwuzla; either answers `unknown` when it runs out.
