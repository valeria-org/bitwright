"""Build the four benchmark combinations without changing the source checkout.

Usage: python tools/interval-bench/build.py NEW_OUTPUT_DIRECTORY
"""
from pathlib import Path
import io
import os
import shutil
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
BASE = "d32b89676e8a44ebe1e75ac033a7e7b728170d27"
BENCHMARK = "ba6096959aba428a7fdf49716b0569230b99c9a3"
FILE = Path("bitwright/src/engine/pass/intervals.rs")
SUFFIX = ".exe" if os.name == "nt" else ""


def costing(source):
    start = source.index("fn cost(&self, m: u64)")
    return source[start:source.index("\n    }", start)]


def sources(old, new):
    assert costing(old) != costing(new)
    assert "fn leaf_lower_bound(" in new and "fn leaf_lower_bound(" not in old
    return {
        "base": old,
        "cost": old.replace(costing(old), costing(new)),
        "bound": new.replace(costing(new), costing(old)),
        "candidate": new,
    }


def build(out):
    out.mkdir(parents=True, exist_ok=False)
    # The live path dependency follows the workspace version, while every
    # archived variant still builds 0.34.0 with the original benchmark pins.
    lock = subprocess.check_output(
        ["git", "show", f"{BENCHMARK}:tools/interval-bench/Cargo.lock"], cwd=REPO)
    archive = subprocess.check_output(
        ["git", "archive", "--format=zip", BASE, "Cargo.toml", "Cargo.lock",
         "bitwright", "bitwright-ref", "bitwright-bench/src/workload.rs",
         "workbench/samples/corpus-32.txt", "workbench/samples/corpus-64.txt"], cwd=REPO)
    with zipfile.ZipFile(io.BytesIO(archive)) as files:
        variants = sources(files.read(FILE.as_posix()).decode().replace("\r\n", "\n"),
                           (REPO / FILE).read_text(encoding="utf-8"))
        for label, src in variants.items():
            root = out / label
            files.extractall(root)
            (root / FILE).write_text(src, encoding="utf-8", newline="\n")
            folder = root / "tools/interval-bench"
            folder.mkdir(parents=True)
            (folder / "Cargo.lock").write_bytes(lock)
            for name in ("Cargo.toml", "bench.rs", "meter.rs", "quality.rs"):
                shutil.copyfile(HERE / name, folder / name)
            for mode, name in (("perf", "bench"), ("q", "quality"), ("meter", "bench")):
                args = ["cargo", "build", "--release", "--locked", "--bin", name,
                        "--target-dir", str(out / "build")]
                if mode == "meter":
                    args += ["--features", "meter"]
                subprocess.run(args, cwd=folder, check=True)
                shutil.copy2(out / "build/release" / (name + SUFFIX),
                             out / (mode + "-" + label + SUFFIX))


if __name__ == "__main__":
    build(Path(sys.argv[1]).resolve())
