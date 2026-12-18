// node bitwright-wasm/js/test.mjs path/to/bitwright_wasm.wasm
import { readFile } from "node:fs/promises";
import assert from "node:assert/strict";
import { instantiate } from "./bitwright.mjs";

const bw = await instantiate(await readFile(process.argv[2]));
assert.match(bw.version(), /^\d+\.\d+\.\d+$/);
assert.equal(bw.simplify("(x & y) * (x | y) + (x & ~y) * (~x & y)", 64), "x * y");
assert.equal(bw.simplify("(x ^ y) + 2 * (x & y)", 32, { deobfuscate: false }), "x + y");
assert.equal(bw.synthesize("((x + y) & 1) ^ (x & 1)", 32), "y & 1");
assert.equal(bw.equivalent("x * 2", "x + x", 16), "equivalent");
assert.match(bw.equivalent("x + y", "x | y", 8), /^different at /);
assert.match(bw.prove("%r = select %c, %x, false\n=>\n%r = and %c, %x"), /^INVALID/);
assert.match(
  bw.validate(
    "define i8 @src(i8 %x) {\n  %r = mul i8 %x, 2\n  ret i8 %r\n}\n" +
      "define i8 @tgt(i8 %x) {\n  %r = add i8 %x, %x\n  ret i8 %r\n}\n",
  ),
  /^valid/,
);
assert.equal(bw.infer("%r = mul %x, C\n=>\n%r = shl %x, log2(C)"), "transformation 1\tisPowerOf2(C)\n");
assert.equal(
  bw.lift("vex", "t0 = GET:I64(rdi)\nt1 = GET:I64(rsi)\nt2 = Xor64(t0,t1)\nt3 = And64(t0,t1)\nt4 = Add64(t3,t3)\nt5 = Add64(t2,t4)\nPUT(rax) = t5"),
  "rax = rdi + rsi\n",
);
assert.match(bw.toSmtlib("x + 1", 8), /bvadd/);
assert.throws(() => bw.simplify("x +", 8), /./);

// A run as a trace: header first, the rewrites with their reasoning, the result, the counters.
const trace = bw.trace("((x ^ 0x5a) + 3 - 3) ^ 0x5a", 32).trim().split("\n").map((l) => JSON.parse(l));
assert.equal(trace[0].trace, "bitwright");
assert.ok(trace.some((l) => l.ev === "applied" && l.pass === "linear"));
assert.ok(trace.some((l) => l.ev === "explain" && l.why.kind === "linear"));
assert.equal(trace.at(-1).stats.rewrites, 2);
const assumed = bw.trace("x & 15", 8, { assume: ["x <u 16"], deobfuscate: false }).trim().split("\n").map((l) => JSON.parse(l));
assert.ok(assumed.some((l) => l.assume === 0));
assert.throws(() => bw.trace("x", 8, { bogus: 1 }), /unknown option/);
// A strategy of chosen phases: the linear and xor passes alone cancel the masking; the rules
// alone do not touch it.
const only = bw.trace("((x ^ 0x5a) + 3 - 3) ^ 0x5a", 32, { phases: ["linear", "xor"] }).trim().split("\n").map((l) => JSON.parse(l));
assert.equal(only[0].phases.length, 2);
assert.equal(only.at(-1).stats.rewrites, 2);
const rulesOnly = bw.trace("((x ^ 0x5a) + 3 - 3) ^ 0x5a", 32, { phases: ["local"] }).trim().split("\n").map((l) => JSON.parse(l));
assert.equal(rulesOnly.at(-1).stats.rewrites, 0);
assert.throws(() => bw.trace("x", 8, { phases: ["nope"] }), /unknown phase/);
// Evaluation at a point.
assert.equal(bw.evaluate("x + y", 8, { x: 200, y: "0x40" }), "0x8");
assert.equal(bw.evaluate("x - 1", 8, { x: 0, z: 9 }), "0xff");
assert.throws(() => bw.evaluate("x + y", 8, { x: 1 }), /./);
// SMT-LIB in, and out as an equivalence query; Lean out.
const script = bw.toSmtlib("x + 1", 8);
assert.equal(bw.fromSmtlib(script), "x:8 + 1");
assert.equal(bw.fromSmtlib("(declare-const a (_ BitVec 16)) (assert (= a #x0001)) (assert (bvult a #x0010))"), "(a:16 == 1) & (a <u 16)");
assert.match(bw.equivalenceQuery("x * 2", "x + x", 16), /check-sat/);
const lean = bw.toLean("(x & y) + (x | y)", "x + y", 32);
assert.match(lean, /example \(x : BitVec 32\) \(y : BitVec 32\) :/);
assert.match(lean, /\(\(x &&& y\) \+ \(x \|\|\| y\)\)\n  = \(x \+ y\) := by\n  bv_decide/);
assert.equal(bw.toLean("rotl(x, 8)", "", 32), "(x.rotateLeft 8)");
assert.equal(bw.toLean("bswap(x)", "", 16), "((x.extractLsb' 0 8) ++ (x.extractLsb' 8 8))");
assert.ok(bw.toLean("clz(x)", "", 8).includes("extractLsb'"));
assert.throws(() => bw.toLean("pdep(x, y)", "", 32), /pdep/);
// Rules of your own: checked, then linked; an unsound one is refused unless trusted.
const mine = 'bitwright 1;\ngroup mine {\n  #[allow(BW0407)]\n  rule ctz_shifted_or<W>(x: W) { ctz(x | (x << 1)) => ctz(x) }\n}\n';
const checked = bw.checkRules(mine);
assert.equal(checked.rules.length, 1);
assert.equal(checked.rules[0].verdict, "sound");
const withMine = bw.trace("ctz(y | (y << 1))", 16, { rules: mine, phases: ["local"] }).trim().split("\n").map((l) => JSON.parse(l));
const userRule = withMine.find((l) => l.name === "mine::ctz_shifted_or");
assert.ok(userRule?.source.startsWith("rule ctz_shifted_or"));
assert.ok(withMine.some((l) => l.ev === "applied" && l.rule === userRule.rule));
const unsound = 'bitwright 1;\ngroup bad {\n  #[allow(BW0407)]\n  rule add_is_or<W>(x: W, y: W) { x + y => x | y }\n}\n';
assert.equal(bw.checkRules(unsound).rules[0].verdict, "unsound");
assert.throws(() => bw.trace("a + b", 8, { rules: unsound }), /unsound/);
assert.ok(bw.trace("a + b", 8, { rules: unsound, trusted: true }).includes('"trace":"bitwright"'));
assert.ok(bw.checkRules("bitwright 1;\ngroup g { rule t<W>(x: W) { x + => x } }").diagnostics.length > 0);
// Lean theorems as rules.
const fromLean = bw.leanToRules(`
theorem and_or {w : Nat} (x y : BitVec w) : (x &&& y) + (x ||| y) = x + y := by bv_decide
theorem masked (x : BitVec 32) (h : x.ult 16#32) : x &&& 0xff#32 = x := by bv_decide
theorem notBV (a b : Bool) : a = b := by rfl
theorem wishful {w : Nat} (x : BitVec w) : x * 3 = x := by sorry
`);
// A statement whose proof is `sorry` is a claim, not a theorem: no rule.
assert.match(fromLean, /wishful: not translated: its proof is `sorry`/);
assert.ok(!fromLean.includes("rule wishful"));
assert.match(fromLean, /rule and_or<W>\(x: W, y: W\) \{\n\s+\(x & y\) \+ \(x \| y\) => x \+ y/);
assert.match(fromLean, /rule masked\(x: 32\) \{\n\s+x & 0xff => x\n\s+if proves\(x <u 16\)/);
assert.match(fromLean, /notBV: not translated/);
// The generic rule is proved exhaustively; the fixed 32-bit one with a guard cannot be
// enumerated, so the checker is inconclusive and Lean's proof is what vouches for it.
assert.equal(bw.checkRules(fromLean).rules.map((r) => r.verdict).join(","), "sound,inconclusive");
// Linked trusted, the translated rules run (fact folding gets `y & 0xff` first under the
// assumption, so the rule is not what fires here; the run itself is what is checked).
assert.ok(bw.trace("y & 0xff", 32, { rules: fromLean, trusted: true, assume: ["y <u 16"] }).includes('"trace":"bitwright"'));
// The rule catalog.
const rules = bw.rules();
assert.ok(rules.length > 300);
const r = rules.find((r) => r.name === "core.arith::add_xor_and");
assert.equal(r.kind, "identity");
assert.ok(r.source.startsWith("identity add_xor_and"));
assert.ok(r.ledger.startsWith("identity exhaustive"));
assert.throws(() => bw.lift("arm", "x"), /unknown front end/);

// In a compiler: the compile engine, declared known bits, counters.
assert.equal(bw.simplify("(x ^ y) + 2 * (x & y)", 32, { engine: "compile" }), "x + y");
assert.equal(bw.simplify("p & 15", 64, { engine: "compile", known: { p: [15n, 0n] } }), "0:64");
const counted = bw.simplify("(x ^ y) + 2 * (x & y)", 32, { engine: "compile", stats: true });
assert.equal(counted.expr, "x + y");
assert.equal(counted.stats.rounds, 1);
assert.equal(counted.stats.host.calls, 0);
assert.equal(bw.simplify("x + 0", 8, { engine: "standard", sharing: "ignored", maxRegion: 8, maxRounds: 2 }), "x");
assert.throws(() => bw.simplify("x", 8, { known: { y: [1n, 0n] } }), /no symbol y/);
assert.throws(() => bw.simplify("x", 8, { known: { x: [1n, 1n] } }), /both 0 and 1/);
assert.throws(() => bw.simplify("x", 8, { engine: "fast" }), /unknown option/);

// A host rewrite: `urem(x, c)` as `x` when the facts show `x < c`.
const needlessRem = {
  name: "acme.needless_rem",
  rewrite: (site, e) => {
    if (site.op(e) !== "urem") {
      return null;
    }
    const [x, c] = site.children(e);
    const bound = site.value(c);
    const facts = site.facts(x);
    return bound !== null && facts !== null && facts.umax < bound ? x : null;
  },
};
const rem = "urem(zext<32>(b:8), 1000)";
assert.equal(bw.simplify(rem, 32, { engine: "compile" }), "urem(zext<32>(b), 1000)");
for (const trusted of [false, true]) {
  const out = bw.simplify(rem, 32, { engine: "compile", rewrites: [{ ...needlessRem, trusted }], stats: true });
  assert.equal(out.expr, "zext<32>(b)");
  assert.equal(out.stats.host.changed, 1);
}
// Every site accessor, at `urem(zext<32>(b), 1000)`; the result (larger) is not committed.
let seen = 0;
const inspect = {
  name: "t.inspect",
  trusted: true,
  rewrite: (site, e) => {
    if (site.op(e) !== "urem") {
      return null;
    }
    seen += 1;
    const [x, c] = site.children(e);
    assert.equal(site.kind(e), "binary");
    assert.equal(site.kind(x), "zext");
    assert.equal(site.kind(0n), null);
    assert.equal(site.width(e), 32);
    assert.equal(site.width(0n), null);
    assert.equal(site.value(c), 1000n);
    assert.equal(site.value(x), null);
    assert.equal(site.print(e), "urem(zext<32>(b), 1000)");
    const f = site.facts(x);
    assert.equal(f.umax, 255n);
    assert.equal(f.smin, 0n);
    const one = site.constant(1, 32);
    assert.equal(site.value(site.constant(-1, 32)), 0xffffffffn);
    const ex = site.extract(x, 2, 4);
    assert.equal(site.lo(ex), 2);
    const made = [
      site.un("neg", x),
      site.bin("add", x, one),
      site.cmp("ult", x, one),
      site.zext(x, 64),
      site.sext(x, 64),
      site.trunc(x, 8),
      site.concat(site.trunc(x, 8), site.trunc(x, 8)),
    ];
    for (const h of made) {
      assert.equal(typeof h, "bigint");
    }
    assert.equal(site.width(made[6]), 16);
    assert.equal(site.bin("add", x, site.trunc(x, 8)), null);
    assert.throws(() => site.bin("frob", x, one), /unknown binary operator/);
    return site.select(made[2], x, one);
  },
};
assert.equal(bw.simplify("urem(zext<32>(b:8), 1000)", 32, { engine: "compile", rewrites: [inspect] }), "urem(zext<32>(b), 1000)");
assert.ok(seen > 0);
// A wrong rewrite, sampled, is quarantined; an exception is rethrown after the call.
const dropAddend = { name: "t.drop", rewrite: (s, e) => (s.op(e) === "add" ? s.children(e)[0] : null) };
const bad = bw.simplify("x * y + z", 16, { engine: "compile", rewrites: [dropAddend], stats: true });
assert.equal(bad.expr, "x * y + z");
assert.ok(bad.stats.quarantined >= 1 && bad.stats.host.rejected >= 1);
assert.throws(
  () => bw.simplify("x + y", 8, { rewrites: [{ name: "t.throw", rewrite: () => { throw new Error("oops"); } }] }),
  /oops/,
);
assert.throws(() => bw.simplify("x", 8, { rewrites: [{ name: "two words", rewrite: () => null }] }), /one word/);

// Checking a rewrite offline.
const passed = bw.checkRewrite(needlessRem, ["urem(zext<32>(b), 1000)", "urem(x, 1000)"]);
assert.ok(passed.passed && passed.applications > 0 && passed.failure === null);
const small = bw.checkRewrite(
  { name: "t.xor", rewrite: (s, e) => {
    if (s.op(e) !== "xor") return null;
    const [a, y] = s.children(e);
    if (s.op(a) !== "xor") return null;
    const [x, z] = s.children(a);
    return z === y ? x : x === y ? z : null;
  } },
  ["(x ^ y) ^ y"],
  { widths: [4], variants: 0 },
);
assert.deepEqual([small.applications, small.points], [1, 256]);
const wrong = bw.checkRewrite({ name: "t.or", rewrite: (s, e) => (s.op(e) === "or" ? s.children(e)[0] : null) }, ["x | y"], { seed: 7 });
assert.equal(wrong.passed, false);
assert.equal(wrong.failure.kind, "differs");
assert.equal(wrong.failure.node, "x | y");
assert.equal(wrong.failure.result, "x");
assert.deepEqual(Object.keys(wrong.failure.assignment).sort(), ["x", "y"]);
assert.match(wrong.failure.message, /differs at/);
assert.equal(bw.checkRewrite(needlessRem, ["x + y"]).failure.kind, "never_applied");
assert.equal(bw.checkRewrite(needlessRem, ["x +"]).failure.kind, "unparsable");

// Templates.
assert.equal(bw.template("select(a <u b, a, b)", ["a", "b"], ["x * 3", "y"], 32), "let %0 = x * 3;\nselect(%0 <u y, %0, y)");
bw.checkTemplate("select(c, a + 1, b)", ["c", "a", "b"], [1, 32, 32]);
assert.throws(() => bw.checkTemplate("select(c, a + 1, b)", ["c", "a", "b"], [8, 8, 8]), /./);
assert.throws(() => bw.template("a + a", ["a", "a"], ["x", "x"], 8), /repeated/);

// Memory growth between calls keeps working.
const big = Array.from({ length: 200 }, (_, i) => `(x${i % 7} ^ ${i})`).join(" + ");
bw.simplify(big, 64);

// SMT-LIB session (QF_UFBV / QF_ABV) and Site relational queries.
const smtSession = bw.runSmtlib(
  "(set-logic QF_UFBV)(declare-fun f ((_ BitVec 8)) (_ BitVec 8))(declare-const a (_ BitVec 8))(assert (= (f a) #x2a))(check-sat)(get-model)",
);
assert.match(smtSession, /^sat\n/);
assert.match(smtSession, /\(define-fun f /);

const relCheck = {
  name: "t.rel",
  rewrite: (s, e) => {
    if (s.op(e) !== "sub") return null;
    const [a, b] = s.children(e);
    if (s.proveEq(a, b)) return s.constant(0, s.width(e));
    const d = s.constDiff(a, b);
    if (d !== null) return s.constant(d, s.width(e));
    assert.equal(s.proveCmp("ult", a, a), false);
    return null;
  },
};
assert.equal(
  bw.simplify("(x + 9) - x", 32, { engine: "compile", rewrites: [relCheck] }),
  "9:32",
);
const omtSession = bw.runSmtlib(
  "(set-logic QF_BV)(declare-const x (_ BitVec 8))(assert (bvult x #x05))(maximize x)(check-sat)(get-objectives)",
);
assert.match(omtSession, /^sat\n\(objectives\n \(x #x04\)\n\)/);
const definition = bw.functionalDef(["y * 3 == x + 6"], "y", ["x"], 32);
assert.ok(definition !== null);
assert.equal(bw.equivalent(`(${definition}) * 3`, "x + 6", 32), "equivalent");

// Track 7C WASM parity: saturate, synthesizeWith, decompose, isDeterminedBy, tightenFacts,
// minimize/maximize, decompile preset, classes/contextPush, and site.fp*.
assert.equal(bw.simplify("(x ^ y) + 2 * (x & y)", 32, { engine: "decompile" }), "x + y");
assert.equal(bw.simplify("(x ^ y) + 2 * (x & y)", 32, { engine: "deobfuscate", classes: true, contextPush: false }), "x + y");
assert.ok(bw.trace("(x ^ y) + 2 * (x & y)", 32, { engine: "decompile" }).includes('"strategy":"decompile"'));

const sat = bw.saturate("a * b + a * c", 32, { mode: "dag" });
assert.ok(sat !== null && bw.equivalent("a * b + a * c", sat, 32) === "equivalent");
const lat = bw.saturate("((a + b) + c) + d", 32, { mode: "latency", groups: ["eqsat.assoc"] });
assert.ok(lat !== null && bw.equivalent("((a + b) + c) + d", lat, 32) === "equivalent");

const synRot = bw.synthesizeWith("(r << 5) | (r >>u 27)", 32, { maxSize: 5, rotations: true });
assert.equal(synRot, "rotl(r, 5)");
const synAsmp = bw.synthesizeWith("x & 15", 8, { assume: ["x <u 16"] });
assert.equal(synAsmp, "x");
const promotedAnd = "sext<64>(x) & sext<64>(y)";
assert.equal(bw.saturate(promotedAnd, 8, { mode: "bitWork", groups: ["eqsat.casts"] }), "sext<64>(x & y)");
assert.equal(bw.synthesizeWith(promotedAnd, 8, { mixedWidths: true, maxSize: 4 }), "sext<64>(x & y)");
const product = "zext<64>(x) * zext<64>(y)";
const cheaper = bw.synthesizeWith(product, 4, { bitWork: true, maxSize: 6 });
assert.match(cheaper, /^zext<64>\(zext<8>\(\w\) \* zext<8>\(\w\)\)$/);
assert.equal(bw.equivalent(product, cheaper, 4), "equivalent");

const dec = bw.decompose("select(a <u 10, 1:32, 2:32)", 32);
assert.equal(dec.depth, 1);
assert.equal(dec.leaves.length, 2);

assert.equal(bw.isDeterminedBy(["y == (x ^ 5)"], "y", ["x"], 8), true);
assert.equal(bw.isDeterminedBy(["y <u 10"], "y", ["x"], 8), false);
const tf = bw.tightenFacts(["x <u 4"], "x", 8);
assert.ok(tf !== null && tf.umin === 0n && tf.umax === 3n);
assert.equal(bw.minimize(["x <u 4"], "x", 8), 0n);
assert.equal(bw.maximize(["x <u 4"], "x", 8), 3n);

let fpSeen = false;
bw.simplify("fp.add.rne.f32(a, b)", 32, {
  engine: "compile",
  rewrites: [{
    name: "t.fp",
    trusted: true,
    rewrite: (s, e) => {
      if (s.kind(e) === "fp" && s.op(e) === "add") {
        const [a, b] = s.children(e);
        const lt = s.fpCmp("lt", [8, 24], a, b);
        const nan = s.fpTest("nan", [8, 24], a);
        const add = s.fp("add", [8, 24], [a, b], { rm: "rne" });
        if (lt !== null && nan !== null && add !== null) fpSeen = true;
      }
      return null;
    },
  }],
});
assert.ok(fpSeen);
console.log("ok");
