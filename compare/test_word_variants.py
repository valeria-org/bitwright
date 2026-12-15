"""Offline checks for the measured word panel. No solver required."""
import tempfile
import unittest
from pathlib import Path

from word_extensions_report import report
from word_predicates_persistent import request
from word_variants import export


class WordVariants(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.directory = Path(tmp.name)
        (self.directory / "inputs").mkdir()
        for name, data in export().items():
            (self.directory / name).write_bytes(data)

    def test_paired_inventory_and_scoped_framing(self):
        rows = (self.directory / "manifest.tsv").read_text().splitlines()
        self.assertEqual(rows[0], "case\tgroup\texpected")
        expected = [f"fresh-{family}-{w}-{status}\t{family}\t{status}"
                    for family in ("parity", "valuation", "slopes", "owner", "powered")
                    for w in (7, 19, 37, 97) for status in ("unsat", "sat")]
        self.assertEqual(rows[1:], expected)
        frames = {request(path) for path in (self.directory / "inputs").glob("*.smt2")}
        self.assertEqual(len(frames), 40)

    def test_report_rejects_relabelled_cases_even_with_the_same_counts(self):
        path = self.directory / "manifest.tsv"
        rows = path.read_text().splitlines()
        rows[1] = rows[1].removesuffix("unsat") + "sat"
        rows[2] = rows[2].removesuffix("sat") + "unsat"
        path.write_text("\n".join(rows) + "\n")
        with self.assertRaisesRegex(ValueError, "variant manifest"):
            report(self.directory, 3, 1000, None, variants=True)
