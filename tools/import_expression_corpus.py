#!/usr/bin/env python3
"""Copy anonymous Bitwright questions from matching directories or tar archives.

Run with SOURCE OUTPUT. SOURCE can be a parent directory or a single export
whose name starts with bitwright or bw. Use a fresh OUTPUT for each snapshot.
Only question text is read. No archive member is unpacked.
"""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import tarfile


def documents(source):
    """Read only regular text files, never links, scripts or replay programs."""
    if source.is_dir():
        for path in source.rglob("*.txt"):
            if not path.is_symlink() and path.is_file():
                yield path.read_bytes()
    elif source.name.lower().endswith((".tar", ".tar.gz", ".tgz")):
        with tarfile.open(source, "r|*") as archive:
            for entry in archive:
                if entry.isfile() and entry.name.endswith(".txt"):
                    yield archive.extractfile(entry).read()


def blocks(text):
    """Return a root and ordered (truth value, expression) assumptions."""
    if re.search(r"^#ROOT\b", text, re.M):
        fields = re.split(r"^#ROOT\s+", text, flags=re.M)
        if len(fields) != 2 or not fields[1].endswith("\n#END"):
            raise ValueError("incomplete predicate record")
        header, body = fields
        if re.search(r"^(?:#A|## (?:root|assume))\b", header, re.M):
            raise ValueError("misplaced question section")
        root, *facts = re.split(r"^#A\s+", body.removesuffix("\n#END"), flags=re.M)
        count = re.search(r"^#Q .*?\bpreds=([0-9]+)\b", header, re.M)
        if count and int(count[1]) != len(facts):
            raise ValueError("predicate assumption count mismatch")
        return "predicate", root, [(1, fact) for fact in facts]
    if not re.search(r"^## root\b", text, re.M):
        return None
    fields = re.split(r"^## (.*)$", text, flags=re.M)
    roots, facts = [], []
    for label, expr in zip(fields[1::2], fields[2::2]):
        if label == "root 0":
            roots.append(expr)
        elif label in ("assume == 0x0", "assume == 0x1"):
            facts.append((int(label[-1]), expr))
        elif label != "left" and not label.startswith("left "):
            raise ValueError("unexpected question section")
    if len(roots) != 1:
        raise ValueError("expected exactly one root")
    return "word", roots[0], facts


# Allow only the vocabulary of the exported bit-vector expressions. Check
# numeric literals separately from numbered inputs and local let bindings.
TOKEN = re.compile(
    r">>[su]|[<>]=?[su]|[#%][0-9]+\b|0[xX][0-9a-fA-F]+\b|[0-9]+\b|"
    r"\b(?:let|trunc|zext|sext|extract|concat|select|rotl|rotr|popcnt|umulhi|urem|udiv)\b|"
    r"(?P<other>[^ \n\t~+*^&|:;,<>=!()\-])"
)


def address_like(value):
    """Conservative low image range and high-half page literals in these exports."""
    # A single bit or a contiguous low mask can resemble a negated page.
    # Exempt the literal as written, before checking its modular negation.
    if value & (value - 1) == 0 or value & (value + 1) == 0:
        return False
    for candidate in (value, (1 << 64) - value):
        if 0x140000000 <= candidate < 0x190000000:
            return True
        if 0xFFFF800000000000 <= candidate < 0xFFFFFFFF00000000 and candidate & 0xFFFF0000 == 0:
            return True
    return False


def normalize(raw):
    if b"#ROOT" not in raw and b"## root" not in raw:
        return None
    parsed = blocks(raw.decode("utf-8-sig").replace("\r\n", "\n").strip())
    if parsed is None:
        return None
    kind, root, facts = parsed
    aliases = {}
    address = False

    def replace(match):
        nonlocal address
        token = match[0]
        if match.lastgroup == "other":
            raise ValueError("unsupported token in expression")
        if token.startswith("#"):
            return aliases.setdefault(int(token[1:]), f"x{len(aliases)}")
        if len(token) >= 10 and token[0].isdigit():
            value = int(token, 16 if token[:2].lower() == "0x" else 10)
            if address_like(value):
                address = True
        return token

    def render(expr):
        if not expr.strip():
            raise ValueError("empty expression")
        return TOKEN.sub(replace, expr.strip()) + "\n"

    text = "## root 0\n" + render(root)
    for truth, fact in facts:
        text += f"## assume == 0x{truth}\n" + render(fact)
    # Never rewrite an arithmetic literal to anonymize a question.
    return kind, None if address else text.encode("ascii")


def import_corpus(source, output):
    def matching(path):
        return path.name.lower().startswith(("bitwright", "bw")) and not path.is_symlink()

    inputs = [source] if matching(source) else sorted(filter(matching, source.iterdir()))
    if any(output.resolve().is_relative_to(path.resolve()) for path in inputs):
        raise ValueError("choose a separate output directory")
    output.mkdir(parents=True, exist_ok=True)
    counts = Counter()
    for path in inputs:
        for raw in documents(path):
            result = normalize(raw)
            if result is None:
                continue
            counts["read"] += 1
            kind, data = result
            if data is None:
                counts["address"] += 1
                continue
            dest = output / f"{kind}_{sha256(data).hexdigest()[:16]}.txt"
            try:
                with dest.open("xb") as file:
                    file.write(data)
            except FileExistsError:
                if dest.is_symlink() or dest.read_bytes() != data:
                    raise ValueError("output name collision") from None
                counts["duplicate"] += 1
            else:
                counts["written"] += 1
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    totals = import_corpus(args.source, args.output)
    print(" ".join(f"{key}={totals[key]}" for key in ("read", "address", "duplicate", "written")))
