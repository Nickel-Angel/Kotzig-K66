"""Run from the project root with python -B -m unittest discover -s tests."""

from itertools import combinations, permutations, product
import json
from pathlib import Path
import subprocess
import sys
import unittest

import verify_k66 as v


def patterned(n):
    return {"starter": [[i, n - 1 - i] for i in range(1, n // 2)]}


def rigid_k16():
    # Gill & Wanless, arXiv:1905.07535 §4, rigid example with t_0=598.
    # Pairs encoded as adjacent hexadecimal digits, vertices a..p = 0..15.
    raw = """
        0123456789abcdef 021436597b8daecf 031c2f485b6e7a9d 04132b5e687c9fad 05192d3a4b6c7f8e
        061b29374a5d8fce 071f2e3d495a6b8c 0817253e4c6d9baf 0916243c578abedf 0a18263f4e5c79bd
        0b1e2c394f586a7d 0c1a27354d6f8b9e 0d152a38467e9cbf 0e1d283b475f69ac 0f123456789abcde
    """
    rows = [[int(ch, 16) for ch in s] for s in raw.split()]
    return {"factors": [list(zip(row[::2], row[1::2])) for row in rows]}


class CandidateTests(unittest.TestCase):
    def test_malformed(self):
        for malformed in [
            None, [], {}, {"starter": [], "factors": []},
            {"order": 6, **patterned(8)}, {"starter": [[1, 3]]},
            {"starter": [[1, 2], [3, 4], [5, 6]]},  # repeated differences
            {"starter": [[1, 6], [2, 5], [3, 5]]},
            {"starter": [[1, 6], [2, 5], [3, 3]]},
            {"starter": [[1, 6], [2, 5], [3, 7]]},
            {"starter": [[1, 6], [2, 5], [3, 0]]},
            {"starter": [[True, 6], [2, 5], [3, 4]]},
            {"starter": [[1.0, 6], [2, 5], [3, 4]]},
            {"starter": [[1, 6], [2, 5], [3, 4, 5]]},
            {"factors": [[(0, 1), (2, 3), (4, 5), (6, 7)]] * 7},
            {"factors": [[(0, 1)]] * 7}, {"factors": []},
        ]:
            with self.subTest(data=malformed), self.assertRaises(ValueError):
                v.verify(malformed, 8)
        for n in (2, 5, -4, 8.0, True):
            with self.subTest(n=n), self.assertRaises(ValueError):
                v.verify(patterned(8), n)

    def test_patterned_k66(self):
        # Report scores must not be copied from search metadata.
        report = v.verify({**patterned(66), "good_shifts": 32, "bad_shifts": []})
        self.assertFalse(report["perfect"])
        self.assertEqual(report["factor_count"], 65)
        self.assertEqual(report["edge_count"], 2145)
        self.assertEqual(report["pair_count"], 2080)
        self.assertEqual(report["hamiltonian_pairs"], 1560)
        self.assertEqual(report["failed_pair_count"], 520)
        self.assertEqual(report["good_shifts"], 24)
        self.assertEqual(report["bad_shifts"], [5, 10, 13, 15, 20, 25, 26, 30])
        self.assertEqual(report["shift_cycle_types"][12], (6,) + (10,) * 6)
        failures = {(row["i"], row["j"]): row["cycles"] for row in report["failed_pairs"]}
        self.assertEqual(len(failures), 520)
        for i, j in combinations(range(65), 2):
            diff = j - i
            if diff % 5 == 0:
                self.assertEqual(failures[i, j], (14, 26, 26))
            elif diff % 13 == 0:
                self.assertEqual(failures[i, j], (6,) + (10,) * 6)
            else:
                self.assertNotIn((i, j), failures)
        self.assertEqual(report["automorphisms"]["order"], 65 * 48)
        train = report["train"]
        self.assertEqual(train["vertices"], 139425)
        self.assertEqual(train["indegree"], [3900, 131625, 3900])
        self.assertEqual(sum(train["distance_to_cycle"]), train["vertices"])

    def test_article_k16_rigid(self):
        original = rigid_k16()
        report = v.verify(original, 16, include_train_certificate=True)
        self.assertTrue(report["perfect"])
        self.assertEqual(report["hamiltonian_pairs"], 105)
        self.assertEqual(report["automorphisms"]["order"], 1)
        self.assertEqual(report["train"]["indegree"], [598, 748, 332, 102, 18, 2])

        def perm(x):
            return (11 * x + 9) % 16

        relabelled = {"factors": [[(perm(b), perm(a)) for a, b in reversed(f)]
                                  for f in reversed(original["factors"])]}
        other = v.verify(relabelled, 16, include_train_certificate=True)
        self.assertEqual(report["train"], other["train"])

    def test_article_k16_two_factor_orbits(self):
        # Gill & Wanless, arXiv:1905.07535, equation (2) and the fixed factor.
        rows = ["abcgdoemfihpjlkn", "acbkdjeifpglhomn"]

        def develop(s, shift):
            row = [ord(c) - ord("a") for c in s]
            vertices = [x // 7 * 7 + (x + shift) % 7 if x < 14 else x for x in row]
            return list(zip(vertices[::2], vertices[1::2]))

        factors = [develop(s, t) for s in rows for t in range(7)]
        factors.append(develop("ahbicjdkelfmgnop", 0))
        report = v.verify({"factors": factors}, 16)
        self.assertTrue(report["perfect"])
        self.assertEqual(report["automorphisms"]["order"], 7)

    def test_cli_status(self):
        script = Path(v.__file__).resolve()
        for n, text, code in [
            (8, json.dumps(patterned(8)), 0),
            (10, json.dumps(patterned(10)), 1),
            (8, '{"starter": [], "starter": [[1,6],[2,5],[3,4]]}', 2),
            (8, "bad JSON", 2),
        ]:
            with self.subTest(n=n, text=text):
                run = subprocess.run(
                    [sys.executable, "-B", str(script), "-", "--order", str(n),
                     "--summary", "--checks-only"],
                    input=text, capture_output=True, text=True, check=False,
                )
                self.assertEqual(run.returncode, code, run.stderr)
                report = json.loads(run.stderr if code == 2 else run.stdout)
                self.assertEqual(report["perfect"], code == 0)
                self.assertNotIn("automorphisms", report)
                self.assertNotIn("failed_pairs", report)


class InvariantTests(unittest.TestCase):
    def test_aut_by_all_vertex_permutations(self):
        # K6 has automorphisms that move the distinguished vertex.
        mate, color = v.build_tables(patterned(6), 6)
        expected = set()
        for p in permutations(range(6)):
            if all(len({color[p[x]][p[row[x]]] for x in range(6)}) == 1 for row in mate):
                expected.add(p)
        self.assertEqual(len(expected), 120)
        report = v.verify(patterned(6), 6, include_elements=True)
        self.assertEqual(set(report["automorphisms"]["elements"]), expected)

    def test_no_hamilton_pair(self):
        # Every union in the elementary abelian translation example is 4+4.
        factors = [[(x, x ^ d) for x in range(8) if x < (x ^ d)] for d in range(1, 8)]
        report = v.verify({"factors": factors}, 8)
        self.assertEqual(report["hamiltonian_pairs"], 0)
        self.assertEqual(report["cycle_types"], [{"cycles": (4, 4), "count": 21}])
        self.assertEqual(report["automorphisms"]["order"], 8 * 7 * 6 * 4)

    def test_least_rotation(self):
        for n in range(1, 8):
            for s in product(range(3), repeat=n):
                self.assertEqual(v._least_rotation(s), min(s[i:] + s[:i] for i in range(n)))

    def test_train_canonical_form_against_brute_force(self):
        # All four-vertex functional digraphs, with or without loops.
        mapping = {}
        for f in product(range(4), repeat=4):
            brute = min(tuple(p[f[p.index(x)]] for x in range(4))
                        for p in permutations(range(4)))
            exact = json.dumps(v._functional_graph(f, True)["certificate"])
            self.assertEqual(mapping.setdefault(brute, exact), exact)
        self.assertEqual(len(set(mapping.values())), len(mapping))


if __name__ == "__main__":
    unittest.main()
