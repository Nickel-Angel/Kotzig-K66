"""The rank formula is tested against explicit edges, including all 31 shifts."""
import json
import unittest
from itertools import permutations
from pathlib import Path
from random import Random
from search.lift_rank import model, kernel, evaluate, solve, replay
from verify_k66 import build_tables

ROOT = Path(__file__).resolve().parents[1]


def full_mate(path, mask):
    m = len(path)
    used = set()
    a = m
    f = [None]*(2*m+2)
    f[0], f[2*m] = 2*m, 0
    for x, y in zip(path, path[1:]):
        d = min(abs(x-y), m-abs(x-y))
        if 2*d == m:
            # The equidistant choice is indexed by the two entry sheets.
            b = y + m*((a//m) ^ ((mask >> (d-2)) & 1))
        else:
            high = ((mask >> (d-2)) & 1 if d > 1 else 0) ^ (d in used)
            target = m-d if high else d
            b, = [u for u in (y, y+m) if min(abs(a-u), 2*m-abs(a-u)) == target]
        used.add(d)
        f[a], f[b] = b, a
        a = (b + m) % (2*m)
    f[a], f[-1] = 2*m+1, a
    return f


def components(f, d):
    n = len(f)-2
    def tr(x, t):
        return (x+t) % n if x < n else x
    unseen = set(range(n+2))
    count = 0
    while unseen:
        count += 1
        x = next(iter(unseen))
        while x in unseen:
            unseen.remove(x)
            unseen.remove(f[x])
            x = tr(f[tr(f[x], -d)], d)
    return count


def rank_components(mats, d, m, mask):
    a, b = mats[min(d, m-d)]
    return 1 + sum(1 for _ in kernel(evaluate(a, b, mask, int(2*d > m))))


class RankTests(unittest.TestCase):
    def test_all_small_paths(self):
        for m in (4, 6, 8):
            for tail in permutations(range(1, m)):
                path = [0, *tail]
                try:
                    k, _, matrices = model(path)
                except ValueError:
                    continue
                valid = []
                for mask in range(1 << k):
                    f = full_mate(path, mask)
                    counts = [components(f, d) for d in range(1, m)]
                    self.assertEqual(counts, [rank_components(matrices, d, m, mask)
                                              for d in range(1, m)])
                    if all(v == 1 for v in counts):
                        valid.append(mask)
                report = replay(solve(path))
                if valid:
                    self.assertIn(report["solution_mask"], valid)
                else:
                    self.assertEqual(report["excluded_lifts"], 1 << k)

    def test_66(self):
        rng = Random(663)
        for name in ("lift_rank.json", "lift_rank_walecki.json"):
            proof = json.loads((ROOT/"results"/name).read_text())
            path = proof["path"]
            k, _, matrices = model(path)
            self.assertEqual(replay(proof)["excluded_lifts"], 32768)
            for mask in [0, 15375, *rng.sample(range(1 << k), 100)]:
                f = full_mate(path, mask)
                for d in range(1, 32):
                    self.assertEqual(components(f, d), rank_components(matrices, d, 32, mask))
                if name == "lift_rank_walecki.json":
                    self.assertEqual(components(f, 16), 16)
            proof["cuts"].pop()
            with self.assertRaises(ValueError):
                replay(proof)

    def test_rust_example(self):
        obj = json.loads((ROOT/"results"/"even_rank_example.json").read_text())
        mate, _ = build_tables(obj)
        self.assertEqual(mate[0], full_mate(obj["path"], obj["lift_mask"]))


if __name__ == "__main__":
    unittest.main()
