#!/usr/bin/env python3
"""Exercise fail-closed verification against damaged audit transcripts."""
import copy
import json
import pathlib
import tempfile
import unittest

from verify_audit import ROOT, AUDIT, compare, read_records


class AuditGateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = [json.loads(line.split("REFERENCE_AUDIT ", 1)[1])
                    for line in (ROOT / "receipts/logs/common-build.log").read_text().splitlines()
                    if "REFERENCE_AUDIT " in line]
        cls.baseline = json.loads((AUDIT / "statements.json").read_text())

    def read(self, rows):
        with tempfile.TemporaryDirectory(dir=ROOT / ".cache") as directory:
            path = pathlib.Path(directory) / "audit.log"
            path.write_text("\n".join("REFERENCE_AUDIT " + json.dumps(r) for r in rows))
            return read_records(path, True)

    def test_missing(self):
        with self.assertRaises(RuntimeError):
            self.read(self.rows[:-1])

    def test_duplicate(self):
        with self.assertRaises(RuntimeError):
            self.read(self.rows + [self.rows[0]])

    def test_unexpected_axiom(self):
        rows = copy.deepcopy(self.rows)
        next(r for r in rows if r["name"] == "Ethereum.EVM.step_not")["axioms"].append("unexpected")
        with self.assertRaises(RuntimeError):
            self.read(rows)

    def test_sorry_even_observational(self):
        rows = copy.deepcopy(self.rows)
        next(r for r in rows if r["name"] == "not_as_xor")["axioms"].append("sorryAx")
        with self.assertRaises(RuntimeError):
            self.read(rows)

    def test_malformed(self):
        rows = copy.deepcopy(self.rows)
        next(r for r in rows if r["name"] == "not_as_xor_lemma")["axioms"] = "propext"
        with self.assertRaises(RuntimeError):
            self.read(rows)

    def test_changed_statement(self):
        rows = copy.deepcopy(self.rows)
        next(r for r in rows if r["name"] == "not_expansion_equiv")["type"] = ["sort", ["zero"]]
        with self.assertRaises(RuntimeError):
            compare(self.baseline, self.read(rows))

    def test_valid(self):
        compare(self.baseline, self.read(self.rows))


if __name__ == "__main__":
    unittest.main()

