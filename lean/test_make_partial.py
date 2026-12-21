"""Positive and negative regression cases for compatible prefix encoding."""
import json
from pathlib import Path
import unittest

from make_partial import partial_certificate, selection

ROOT = Path(__file__).resolve().parent


def load(file):
    return json.loads((ROOT / file).read_text(encoding="utf-8-sig"))


class PrefixTests(unittest.TestCase):
    def test_frozen_prefix(self):
        data = load("examples/k10.json")
        text = partial_certificate(data, 10, 3)
        self.assertEqual(text, (ROOT / "PartialRegression.lean").read_text(encoding="utf-8"))
        with self.assertRaisesRegex(ValueError, "disconnected pair"):
            partial_certificate(data, 10, 4)

    def test_size_and_selection(self):
        data = load("examples/k6.json")
        self.assertIn("HasPartialP1F 6 0", partial_certificate(data, 6, 0))
        self.assertIn("HasP1F 6", partial_certificate(data, 6, 5))
        for k in (-1, 6, True):
            with self.assertRaises(ValueError):
                partial_certificate(data, 6, k)
        for bad in ("0-5", "1,1", "2-3,3", "-1", "2-1", "2,"):
            with self.assertRaises(ValueError):
                selection(bad, 6)

    def test_partition_checks_unselected_rows(self):
        data = load("examples/k4.json")
        data["factors"][-1] = data["factors"][0]
        with self.assertRaisesRegex(ValueError, "two factors"):
            partial_certificate(data, 4, 1)

    def test_both_compatible_families(self):
        data = load("../results/round2/two_both.json")
        data["good_pairs"] = 2080
        for spec in ["0-31,64", "32-64"]:
            source = partial_certificate(data, 66, indices=selection(spec, 66))
            self.assertIn("HasPartialP1F 66 33", source)
        with self.assertRaisesRegex(ValueError, "disconnected pair"):
            partial_certificate(data, 66, 65)


if __name__ == "__main__":
    unittest.main()
