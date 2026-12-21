"""Check the archived witnesses without trusting scores in their input JSON."""
import json
from pathlib import Path
import unittest

import verify_k66
from search.support_counts import counts

BASE = Path(__file__).resolve().parents[1] / "results"


def read(filename):
    return json.loads((BASE / filename).read_text(encoding="utf-8-sig"))


class ArchivedCertificates(unittest.TestCase):
    def test_starters(self):
        for stem, shifts, aut in (("k66_orbit16", [13, 26], 195),
                                  ("k66_translation27", [3, 6, 7, 15, 20], 65),
                                  ("k66_translation28", [7, 23, 28, 29], 65)):
            with self.subTest(stem=stem):
                data = read(stem + ".json")
                fresh = verify_k66.verify({"starter": data["starter"]})
                self.assertEqual(fresh["bad_shifts"], shifts)
                self.assertEqual(fresh["automorphisms"]["order"], aut)
                self.assertEqual(fresh["train"]["vertices"], 139425)
                self.assertEqual(fresh["hamiltonian_pairs"], 2080 - 65 * len(shifts))
                self.assertEqual(fresh["edge_count"], 2145)
                self.assertEqual(fresh["factor_count"], 65)
                self.assertFalse(fresh["perfect"])
                self.assertEqual(json.loads(json.dumps(fresh)), read(stem + ".report.json"))
                path = BASE / (stem + ".mates.txt")
                if path.exists():
                    mate = [0] + list(map(int, path.read_text(encoding="ascii").split()))
                    self.assertEqual(len(mate), 65)
                    for x, y in data["starter"]:
                        self.assertEqual((mate[x], mate[y]), (y, x))

    def test_quaternion(self):
        fresh = verify_k66.verify(read("k18_quaternion.json"), order=18)
        self.assertEqual(fresh["hamiltonian_pairs"], 136)
        self.assertTrue(fresh["perfect"])
        self.assertEqual(fresh["automorphisms"]["order"], 16)

    def test_support_counts(self):
        expected = read("support_counts.json")
        for key, repair in (("pattern", False), ("repair", True)):
            self.assertEqual({str(k): v for k, v in counts(repair).items()}, expected[key])


if __name__ == "__main__":
    unittest.main()
