"""Regression checks for the release utilities. No symbolic packages."""
from itertools import product
from pathlib import Path
import random
import tempfile
import unittest

import verify
from cnf import satisfiable
from rebuild import audit


class Checks(unittest.TestCase):
    def test_compare_truth_tables(self):
        rng = random.Random(209212)
        for n in range(3, 8):
            for _ in range(100):
                clauses = [
                    tuple(x * rng.choice((-1, 1))
                          for x in rng.sample(range(1, n+1), rng.choice((2, 3))))
                    for _ in range(rng.randrange(1, 32))
                ]
                ans = any(all(any(a[abs(x)-1] == (x > 0) for x in row)
                              for row in clauses)
                          for a in product((False, True), repeat=n))
                self.assertEqual(satisfiable(clauses)[0], ans, clauses)

    def test_tamper(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp).resolve()
            f = d / "proof"
            f.write_bytes(b"example")
            signed = verify.digest(f) + "  proof\n"
            (d / "SHA256SUMS").write_text(signed)
            self.assertEqual(verify.manifest(d), {"proof"})
            f.write_bytes(b"changed")
            with self.assertRaises(ValueError):
                verify.manifest(d)
            f.write_bytes(b"example")
            (d / "SHA256SUMS").write_text(signed + signed)
            with self.assertRaises(ValueError):
                verify.manifest(d)

    def test_reject_new_axiom(self):
        line = "#print axioms test\n"
        self.assertEqual(len(audit("'test' depends on axioms: [propext]", line)), 1)
        for bad in ("", "'test' depends on axioms: [propext, sorryAx]",
                    "'test' depends on axioms: [unproved]"):
            with self.assertRaises(ValueError):
                audit(bad, line)


if __name__ == "__main__":
    unittest.main()
