"""Exercise the independent certificate encoder and its stable examples."""
import json
from pathlib import Path
import unittest

from make_certificate import certificate, tables

ROOT = Path(__file__).resolve().parent


def load(name):
    return json.loads((ROOT / name).read_text(encoding="utf-8-sig"))


class GeneratorTest(unittest.TestCase):
    def test_known_families(self):
        for n, expected in ((4, 3), (6, 10), (10, 27), (68, 2211)):
            with self.subTest(n=n):
                _, count, total = certificate(load(f"examples/k{n}.json"), n, True)
                self.assertEqual(count, expected)
                self.assertEqual(total, (n - 1) * (n - 2) // 2)

    def test_imperfect_requires_opt_in(self):
        with self.assertRaisesRegex(ValueError, "disconnected pair"):
            certificate(load("examples/k10.json"), 10, False)

    def test_bad_input(self):
        valid = load("examples/k4.json")
        for edge in ([0, 0], [True, 1], [-1, 3], [0, 4], [2, 3], [1]):
            with self.subTest(edge=edge):
                data = {"factors": [[edge, [2, 3]], *valid["factors"][1:]]}
                with self.assertRaises(ValueError):
                    tables(data, 4)

    def test_k66_frozen_certificate(self):
        data = load("../results/k66_orbit16.json")
        # Search logs are untrusted. They do not influence the generated proof.
        data["good_shifts"] = 32
        data["bad_shifts"] = []
        source, count, total = certificate(data, 66, True)
        self.assertEqual((count, total), (1950, 2080))
        self.assertEqual(source, (ROOT / "NearK66.lean").read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
