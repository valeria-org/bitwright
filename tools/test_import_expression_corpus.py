"""Synthetic cases for the anonymous expression importer."""
from io import BytesIO
from pathlib import Path
import re
import tarfile
from tempfile import TemporaryDirectory
import unittest

from import_expression_corpus import import_corpus, normalize


class ExpressionImportTests(unittest.TestCase):
    def test_bundled_cases_are_anonymous_and_distinct(self):
        fixtures = Path(__file__).resolve().parents[1] / "bitwright/tests/questions/obfuscated"
        seen = set()
        for path in fixtures.glob("*.txt"):
            with self.subTest(case=path.name):
                self.assertRegex(path.stem, r"^(predicate|word)_[a-z_]+$")
                text = path.read_text(encoding="ascii")
                # Restore numbered inputs just for the round trip. A header,
                # identifying label, noncanonical alias or excluded literal
                # must not survive as a bundled case.
                numbered = re.sub(r"\bx(\d+)\b", r"#\1", text)
                self.assertEqual(normalize(numbered.encode()), ("word", text.encode()))
                self.assertNotIn(text, seen)
                seen.add(text)
        self.assertTrue(seen)

    def test_predicate_shares_aliases_with_multiline_assumptions(self):
        raw = (b"# source: private label\r\n#ROOT let %0 = #90:32 & 7;\r\n"
               b"%0 == #9:32\r\n#A let %0 = #9:32 + #37:32;\r\n"
               b"%0 != #90:32\r\n#A #37:32 == 1\r\n#END\r\n")
        self.assertEqual(normalize(raw), (
            "predicate",
            b"## root 0\nlet %0 = x0:32 & 7;\n%0 == x1:32\n"
            b"## assume == 0x1\nlet %0 = x1:32 + x2:32;\n%0 != x0:32\n"
            b"## assume == 0x1\nx2:32 == 1\n",
        ))

    def test_word_root_first_even_when_facts_precede_it(self):
        raw = (b"## assume == 0x0\n#71:8 == 3\n## left (prior result)\n#400:8\n"
               b"## root 0\n#99:8 + #71:8\n## assume == 0x1\n#99:8 != 0\n")
        self.assertEqual(normalize(raw), (
            "word", b"## root 0\nx0:8 + x1:8\n## assume == 0x0\nx1:8 == 3\n"
                    b"## assume == 0x1\nx0:8 != 0\n",
        ))

    def test_address_like_literals_exclude_the_whole_question(self):
        for value in ((5 << 30) + 27, (1 << 64) - (1 << 46) + 17):
            for n in (value, -value, (1 << 64) - value):
                for literal in (str(n), hex(n)):
                    raw = f"#ROOT #1:64 != 0\n#A #1:64 == {literal}\n#END"
                    self.assertEqual(normalize(raw.encode()), ("predicate", None))
        # A numbered input is a symbol even when its ID looks like a literal.
        self.assertEqual(normalize(f"## root 0\n#{value}:64 * 0x13".encode()),
                         ("word", b"## root 0\nx0:64 * 0x13\n"))

    def test_keep_bit_selectors_and_masks(self):
        for value in (1 << 36, (1 << 35) - 1, (1 << 36) - 1, 0xFFFFFFFF00000000):
            raw = f"## root 0\n#1:64 & {value:#x}".encode()
            self.assertEqual(normalize(raw), ("word", raw.replace(b"#1", b"x0") + b"\n"))

    def test_reject_ambiguous_or_unrecognized_content(self):
        self.assertIsNone(normalize(b"ordinary notes"))
        for raw in (b"#ROOT 1", b"#ROOT 1\n#A \n#END", b"## root 0\n",
                    b"#Q preds=1\n#ROOT 1\n#END", b"#A 1\n#ROOT 1\n#END",
                    b"## root 0\n0\n## root 0\n1", b"## root 0\n1\n## assume == 0x2\n0",
                    b"## root 0\nprivate_symbol:64", b"#ROOT #9:8 // label\n#END"):
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                normalize(raw)

    def test_folder_and_archive_deduplicate_without_copying_metadata(self):
        with TemporaryDirectory() as temp:
            base = Path(temp)
            source = base / "input"
            folder = source / "BW-example"
            folder.mkdir(parents=True)
            raw = b"# metadata\n#ROOT #9:8 == 7\n#END\n"
            (folder / "example.txt").write_bytes(raw)
            (source / "unrelated.txt").write_bytes(b"#ROOT nope")
            with tarfile.open(source / "bitwright-example.tgz", "w:gz") as archive:
                for name, data in [("nested/question.txt", raw.replace(b"#9", b"#75")),
                                   ("ignored.py", b"#ROOT nope")]:
                    info = tarfile.TarInfo(name)
                    info.size = len(data)
                    archive.addfile(info, BytesIO(data))
            out = base / "output"
            self.assertEqual(import_corpus(source, out), {"read": 2, "duplicate": 1, "written": 1})
            saved, = out.iterdir()
            self.assertRegex(saved.name, r"^predicate_[0-9a-f]{16}\.txt$")
            self.assertEqual(saved.read_bytes(), b"## root 0\nx0:8 == 7\n")
            self.assertEqual(import_corpus(folder, out), {"read": 1, "duplicate": 1})
            self.assertEqual((folder / "example.txt").read_bytes(), raw)


if __name__ == "__main__":
    unittest.main()
