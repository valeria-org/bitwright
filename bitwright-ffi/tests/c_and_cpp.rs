//! Compiles the C and C++ examples with the system compilers (`$CC`, default `cc`; `$CXX`,
//! default `c++`), strict warnings on, links them against the library this package builds, and
//! checks what they print.
#![cfg(unix)]

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

const C_EXPECTED: &str = "\
simplified: x + y
f(100) = 45
known zero 0x0e, known one 0x01, range [1, 241] by 16
a <u 16 proves a & 0xf0 == 0: yes (relies on 0x1)
fp.add.rne.f32(p, q) at 0.1, 0.2: 0x3e99999a, toward zero 0x3e999999
error 9: expected an expression (at bytes 3..3)
";

const CPP_EXPECTED: &str = "\
x + y
x
x == 0xd3220fb78e33751f
x + y
(2^64)^2 + 1 mod 2^128 = 0x1:128
known zero 0xe:8, range [0x1:8, 0xf1:8] by 16
b <u 16 proves (b & 0xf0) == 0: yes
x + y has 2 children: x, y
fp.add.rne.f32(p, q) at 0.1, 0.2: 0x3e99999a:32, toward zero 0x3e999999:32
error 9: expected an expression (at bytes 3..3)
";

fn manifest() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

/// Where `libbitwright` is, built for this test: `cargo test` builds no library it cannot link
/// into a test, and this one has no rlib, so the test asks the cargo running it for the
/// current one (once), into the same target directory and profile. Cargo writes it to
/// `deps/`, next to the test.
fn lib_dir() -> PathBuf {
    static BUILT: OnceLock<PathBuf> = OnceLock::new();
    BUILT
        .get_or_init(|| {
            let exe = std::env::current_exe().unwrap();
            let parent = exe.parent().unwrap();
            let profile_dir = if parent.file_name().and_then(|s| s.to_str()) == Some("deps") {
                parent.parent().unwrap()
            } else {
                exe.ancestors()
                    .find(|p| p.file_name().and_then(|s| s.to_str()) == Some("build"))
                    .and_then(|b| b.parent())
                    .unwrap_or_else(|| parent.parent().unwrap())
            };
            let profile = match profile_dir.file_name().unwrap().to_str().unwrap() {
                "debug" => "dev",
                name => name,
            };
            run(Command::new(env!("CARGO"))
                .current_dir(manifest())
                .args([
                    "build",
                    "--quiet",
                    "-p",
                    "bitwright-ffi",
                    "--profile",
                    profile,
                ])
                .arg("--target-dir")
                .arg(profile_dir.parent().unwrap()));
            let lib_name = format!("libbitwright{}", std::env::consts::DLL_SUFFIX);
            for cand in [profile_dir.to_path_buf(), profile_dir.join("deps")] {
                if cand.join(&lib_name).exists() {
                    return cand;
                }
            }
            panic!("no {} under {}", lib_name, profile_dir.display());
        })
        .clone()
}

fn compiler(var: &str, default: &str) -> String {
    std::env::var(var).unwrap_or_else(|_| default.to_string())
}

fn run(cmd: &mut Command) -> String {
    let out = cmd
        .output()
        .unwrap_or_else(|e| panic!("cannot run {cmd:?}: {e}"));
    assert!(
        out.status.success(),
        "{cmd:?} failed:\n{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}

/// Compiles `source` with `cc` and `flags` against the shared library, and runs it.
fn build_and_run(cc: &str, flags: &[&str], source: &Path, name: &str) -> String {
    let lib = lib_dir();
    let exe = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    run(Command::new(cc)
        .args(flags)
        .args(["-Wall", "-Wextra", "-pedantic", "-Werror", "-I"])
        .arg(manifest().join("include"))
        .arg(source)
        .arg("-L")
        .arg(&lib)
        .arg(format!("-Wl,-rpath,{}", lib.display()))
        .args(["-lbitwright", "-o"])
        .arg(&exe));
    run(&mut Command::new(&exe))
}

#[test]
fn the_c_example() {
    let cc = compiler("CC", "cc");
    let src = manifest().join("examples/simplify.c");
    for std in ["-std=c99", "-std=c11"] {
        let out = build_and_run(&cc, &[std], &src, &format!("simplify-c-{std}"));
        assert_eq!(out, C_EXPECTED, "{std}");
    }
}

#[test]
fn the_cpp_example() {
    let cxx = compiler("CXX", "c++");
    let src = manifest().join("examples/simplify.cpp");
    for std in ["-std=c++17", "-std=c++20"] {
        let out = build_and_run(&cxx, &[std], &src, &format!("simplify-cpp-{std}"));
        assert_eq!(out, CPP_EXPECTED, "{std}");
    }
}

#[test]
fn cpp_solver_omt_memory_merge_and_site_queries() {
    let cxx = compiler("CXX", "c++");
    let code = r#"
#include "bitwright.hpp"
#include <cassert>

int main() {
    bitwright::Context cx;
    auto x = cx.symbol("x", 8);
    auto y = cx.symbol("y", 8);
    bitwright::Solver s(cx);
    s.add(x.cmp(bitwright::CmpOp::Ult, cx.constant(8, 4)));
    assert(s.check() == true);
    auto en = s.enumerate(x, 8);
    assert(en.has_value() && en->second && en->first.size() == 4);
    assert(s.minimize(x)->to_u64() == 0);
    assert(s.maximize(x)->to_u64() == 3);
    auto tf = s.tighten_facts(x);
    assert(tf.has_value() && tf->umin.to_u64() == 0 && tf->umax.to_u64() == 3);
    s.add(y.cmp(bitwright::CmpOp::Eq, x ^ 5));
    auto fdef = s.functional_def(y, {x});
    assert(fdef.has_value() && fdef->str() == "x ^ 5");

    bitwright::Memory mem("mem", 64, 8);
    auto sp = cx.symbol("sp", 64);
    auto c = cx.symbol("c", 1);
    auto v0 = mem.snapshot();
    mem.store(sp, cx.constant(32, 0x11223344));
    auto vt = mem.snapshot();
    mem.restore(v0);
    mem.store(sp, cx.constant(32, 0x55667788));
    auto ve = mem.snapshot();
    mem.merge(c, vt, ve);
    auto loaded = mem.load(sp, 4);
    mem.memcpy(sp + 16, sp, 4);
    assert(bitwright::equivalent(loaded, mem.load(sp + 16, 4)) == true);
    mem.memset(sp + 16, cx.constant(8, 0xaa), 2);
    assert(mem.load(sp + 16, 2).value()->to_u64() == 0xaaaa);

    auto smt = cx.run_smtlib("(set-logic QF_BV)(declare-const k (_ BitVec 8))(assert (bvult k #x05))(maximize k)(check-sat)");
    assert(smt == "sat\n");
    return 0;
}
"#;
    let src = Path::new(env!("CARGO_TARGET_TMPDIR")).join("solver-omt-cpp.cpp");
    std::fs::write(&src, code).unwrap();
    for std in ["-std=c++17", "-std=c++20"] {
        let out = build_and_run(&cxx, &[std], &src, &format!("solver-omt-cpp-{std}"));
        assert_eq!(out, "");
    }
}

/// The C header compiles as C++ too (inside `extern "C"`).
#[test]
fn the_c_example_as_cpp() {
    let cxx = compiler("CXX", "c++");
    let src = manifest().join("examples/simplify.c");
    let out = build_and_run(
        &cxx,
        &["-x", "c++", "-std=c++17"],
        &src,
        "simplify-c-as-cpp",
    );
    assert_eq!(out, C_EXPECTED);
}

/// The static library links with the system libraries Rust's standard library needs.
#[cfg(target_os = "linux")]
#[test]
fn the_static_library() {
    let cc = compiler("CC", "cc");
    let lib = lib_dir();
    let exe = Path::new(env!("CARGO_TARGET_TMPDIR")).join("simplify-c-static");
    run(Command::new(&cc)
        .args(["-std=c99", "-I"])
        .arg(manifest().join("include"))
        .arg(manifest().join("examples/simplify.c"))
        .arg(lib.join("libbitwright.a"))
        .args(["-lpthread", "-ldl", "-lm", "-o"])
        .arg(&exe));
    assert_eq!(run(&mut Command::new(&exe)), C_EXPECTED);
}

/// The code blocks of `lang` in the book's chapters on the bindings and their examples.
fn book_blocks(lang: &str) -> Vec<String> {
    let fence = format!("```{lang}\n");
    ["bindings.md", "examples-bindings.md"]
        .iter()
        .flat_map(|chapter| {
            let text =
                std::fs::read_to_string(manifest().join("../book/src").join(chapter)).unwrap();
            text.split(&fence)
                .skip(1)
                .map(|rest| rest.split("```\n").next().unwrap().to_string())
                .collect::<Vec<_>>()
        })
        .collect()
}

/// Every C and C++ example of the book compiles and runs (its checks are `assert`s).
#[test]
fn the_book_examples() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"));
    for (lang, cc, std, ext) in [
        ("c", compiler("CC", "cc"), "-std=c99", "c"),
        ("cpp", compiler("CXX", "c++"), "-std=c++17", "cpp"),
    ] {
        let blocks = book_blocks(lang);
        assert!(!blocks.is_empty(), "no {lang} examples in the book");
        for (i, code) in blocks.iter().enumerate() {
            let src = dir.join(format!("book-{i}.{ext}"));
            std::fs::write(&src, code).unwrap();
            build_and_run(&cc, &[std], &src, &format!("book-{lang}-{i}"));
        }
    }
}

/// Track 7B FFI parity: EqSat (Tree/DAG/Latency/CostNode), extended synth, decompile/classes/
/// context_push, solver reset/depth/core/is_determined_by, memory zeroed/lazy/endian, cases,
/// and Site::fp* across C++17 and C++20.
#[test]
fn track7_ffi_parity_cpp() {
    let cxx = compiler("CXX", "c++");
    let code = r#"#include "bitwright.hpp"
#include <cassert>

static uint64_t custom_cost(void *user, const bw_cost_node *n) {
    int *calls = static_cast<int *>(user);
    (*calls)++;
    if (n->kind == BW_KIND_BINARY && n->op == BW_MUL) return 20;
    return 1;
}

int main() {
    bitwright::Context cx;
    auto a = cx.symbol("a", 32);
    auto b = cx.symbol("b", 32);
    auto c = cx.symbol("c", 32);
    auto d = cx.symbol("d", 32);

    // Preset::Decompile, classes, context_push
    auto dec = bitwright::Engine::decompile();
    auto custom = bitwright::EngineBuilder(bitwright::Preset::Deobfuscate)
                      .classes(true)
                      .context_push(false)
                      .build();
    assert(dec.simplify(a + 0) == a);
    assert(custom.simplify(cx.parse("(a ^ b) + 2 * (a & b)", 32)).str() == "a + b");

    // EqSat: Tree + CostNode callback, Latency, and joint multi-root DAG
    auto mac = cx.parse("a * b + a * c", 32);
    auto want_mac = cx.parse("a * (b + c)", 32);
    int cost_calls = 0;
    bitwright::EqsatConfig ecfg;
    ecfg.mode = bitwright::EqsatMode::Tree;
    ecfg.cost_fn = &custom_cost;
    ecfg.cost_user = &cost_calls;
    auto sat = bitwright::saturate(mac, ecfg);
    assert(sat.has_value() && *sat == want_mac && cost_calls > 0);

    bitwright::EqsatConfig lcfg;
    lcfg.mode = bitwright::EqsatMode::Latency;
    lcfg.groups = {"eqsat.assoc"};
    auto chain = ((a + b) + c) + d;
    auto lat = bitwright::saturate(chain, lcfg);
    assert(lat.has_value() && bitwright::equivalent(chain, *lat) == true);

    bitwright::EqsatConfig bcfg;
    bcfg.mode = bitwright::EqsatMode::Dag;
    auto batch = bitwright::saturate_batch({mac, cx.parse("a * b + a * d", 32)}, bcfg);
    assert(batch.size() == 2 && batch[0].has_value() && batch[1].has_value());

    // Extended synthesis with assumptions
    auto x = cx.symbol("x", 8);
    bitwright::Assumptions asmp;
    asmp.assume(x.cmp(bitwright::CmpOp::Ult, cx.constant(8, 16)));
    bitwright::SynthConfig scfg;
    auto syn = bitwright::synthesize_with(x & 15, scfg, &asmp);
    assert(syn.has_value() && *syn == x);

    // Narrow arithmetic can be cheaper even when it needs an extra cast.
    auto y = cx.symbol("y", 8);
    auto wide = x.sext(64) & y.sext(64);
    auto mixed = bitwright::synthesize_mode(wide, bitwright::SynthMode::Mixed);
    assert(mixed.has_value() && *mixed == (x & y).sext(64));
    auto product = bitwright::synthesize_mode(x.sext(64) * y.sext(64), bitwright::SynthMode::BitWork);
    assert(product.has_value() && *product == (x.sext(16) * y.sext(16)).sext(64));
    bcfg.mode = bitwright::EqsatMode::BitWork;
    bcfg.groups = {"eqsat.casts"};
    auto narrow = bitwright::saturate_batch({wide, x.sext(64), y.sext(64)}, bcfg);
    assert(narrow.at(0) == mixed && !narrow.at(1) && !narrow.at(2));

    // Solver reset, depth, core, is_determined_by
    bitwright::Solver s(cx);
    s.add(y.cmp(bitwright::CmpOp::Eq, x ^ 5));
    assert(s.is_determined_by(y, {x}) == bitwright::Truth::True);
    s.push();
    assert(s.depth() == 1);
    s.add(x.cmp(bitwright::CmpOp::Eq, cx.constant(8, 1)));
    assert(s.check({x.cmp(bitwright::CmpOp::Eq, cx.constant(8, 2))}) == false);
    auto core = s.core();
    assert(!core.empty());
    s.reset();
    assert(s.depth() == 0 && s.check() == true);

    // Memory zeroed, lazy, store_endian, load_endian
    bitwright::Memory zm("zm", 32, 8);
    zm.zeroed();
    assert(zm.load(a, 2).value()->to_u64() == 0);
    bitwright::Memory lm("lm", 32, 8);
    lm.lazy();
    lm.store_endian(a, cx.constant(16, 0x0102), true);
    assert(bitwright::equivalent(lm.load_endian(a, 2, true), cx.constant(16, 0x0102)) == true);
    assert(bitwright::equivalent(lm.load_endian(a, 2, false), cx.constant(16, 0x0201)) == true);

    // Case decomposition
    auto sel = a.cmp(bitwright::CmpOp::Ult, cx.constant(32, 10))
                   .select(cx.constant(32, 1), cx.constant(32, 2));
    bitwright::Cases cases(cx, bitwright::Engine::standard(), sel);
    assert(cases.depth() == 1 && cases.leaf_count() == 2);
    assert(bitwright::equivalent(cases.to_expr(), sel) == true);

    // Site::fp / fp_cmp / fp_test + new FP8/TF32 formats
    assert(bitwright::F8_E5M2.width() == 8 && bitwright::F8_E4M3_IEEE.width() == 8 &&
           bitwright::TF32.width() == 19);
    bool fp_seen = false;
    bitwright::Rewrite rw;
    rw.name = "t.fp";
    rw.fn = [&](bitwright::Site &site, bw_expr n) -> bw_expr {
        auto info = site.node(n);
        if (info && info->kind == bitwright::Kind::Fp && info->op == BW_FP_ADD) {
            auto c_lt = site.fp_cmp(bitwright::FpCmp::Lt, bitwright::F32, info->children[0],
                                    info->children[1]);
            auto t_nan = site.fp_test(bitwright::FpTest::IsNan, bitwright::F32, info->children[0]);
            auto built = site.fp(bitwright::FpOp::Add, bitwright::F32, info->children);
            if (c_lt != BW_NULL_EXPR && t_nan != BW_NULL_EXPR && built != BW_NULL_EXPR) {
                fp_seen = true;
            }
        }
        return BW_NULL_EXPR;
    };
    auto fa = cx.symbol("fa", 32);
    auto fb = cx.symbol("fb", 32);
    auto fadd = fa.fadd(fb, bitwright::F32);
    auto fp_eng = bitwright::EngineBuilder(bitwright::Preset::Compile).rewrite(rw, true).build();
    fp_eng.simplify(fadd);
    assert(fp_seen);
    return 0;
}
"#;
    let src = Path::new(env!("CARGO_TARGET_TMPDIR")).join("track7-ffi-parity.cpp");
    std::fs::write(&src, code).unwrap();
    for std in ["-std=c++17", "-std=c++20"] {
        let out = build_and_run(&cxx, &[std], &src, &format!("track7-ffi-parity-{std}"));
        assert_eq!(out, "");
    }
}
