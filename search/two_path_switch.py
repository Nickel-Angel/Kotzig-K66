"""One or two rounds of equivariant inter-row component exchanges."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys

if __package__:
    from .two_path_audit import audit
else:
    from two_path_audit import audit
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify_k66 import build_tables, verify


class Exchange:
    def __init__(self, data):
        self.initial = audit(data)["hamiltonian_pairs"]
        self.n = data["order"]
        self.q = q = (self.n-2)//2
        self.m = m = q//2
        rows, _ = build_tables(data, self.n)
        self.base = bytes(rows[0]), bytes(rows[q])
        self.anchor = bytes(rows[-1])

        def shift(x, d):
            if x >= 2*q:
                return x
            j = (x % m + (x//q)*m + d) % q
            return x % q//m*m + j % m + j//m*q
        self.tables = [bytes(shift(x, d) for x in range(256)) for d in range(q)]

    def translate(self, f, d):
        moved = f.translate(self.tables[d % self.q])
        return bytes(map(moved.__getitem__, self.tables[-d % self.q][:self.n]))

    def hamiltonian(self, f, h):
        x = self.n - 2
        for step in range(1, self.q+2):
            x = h[f[x]]
            if x == self.n-2:
                return step == self.q+1
        raise ValueError("invalid matchings")

    def score(self, a, b):
        # M and antipodal shifts require explicit tests after an exchange.
        compatible = sum(self.hamiltonian(row, self.anchor) for row in (a, b))
        ordinary = sum(self.hamiltonian(row, self.translate(row, d))
                       for row in (a, b) for d in range(1, self.m))
        cross = sum(self.hamiltonian(a, self.translate(b, d)) for d in range(self.q))
        antipodal = sum(self.hamiltonian(row, self.translate(row, self.m)) for row in (a, b))
        return compatible, self.q*(compatible+ordinary+cross) + self.m*antipodal

    def cycles(self, a, b):
        seen = set()
        for root in (self.n-2, *range(self.n-2), self.n-1):
            if root in seen:
                continue
            part = []
            x = root
            while x not in seen:
                part.extend((x, a[x]))
                seen.update((x, a[x]))
                x = b[a[x]]
            yield part

    def neighbours(self, a, b):
        for d in range(self.q):
            h = self.translate(b, d)
            # Exactly one of two complementary exchanges keeps A fixed.
            parts = list(self.cycles(a, h))[1:]
            for mask in range(1, 1 << len(parts)):
                f, k = bytearray(a), bytearray(h)
                for i, part in enumerate(parts):
                    if mask >> i & 1:
                        for x in part:
                            f[x], k[x] = k[x], f[x]
                yield (d, mask), (bytes(f), self.translate(bytes(k), -d))

    def expand(self, a, b):
        rows = [self.translate(row, d) for row in (a, b) for d in range(self.q)]
        return {"order": self.n,
                "factors": [[[x, y] for x, y in enumerate(f) if x < y]
                            for f in [*rows, self.anchor]]}

    def search(self, depth, check_every):
        if self.score(*self.base)[1] != self.initial:
            raise ValueError("initial score mismatch")
        seen, frontier = {self.base}, [(self.base, [])]
        result = {"initial": self.initial, "layers": [], "verified": 0}
        for level in range(1, depth+1):
            next_frontier = []
            histogram = Counter()
            best, best_both = -1, -1
            best_path = []
            for pair, path in frontier:
                for step, new in self.neighbours(*pair):
                    if new in seen:
                        continue
                    seen.add(new)
                    compatible, score = self.score(*new)
                    histogram[compatible] += 1
                    if check_every and (len(seen)-2) % check_every == 0:
                        actual = verify(self.expand(*new), self.n, invariants=False)
                        if score != actual["hamiltonian_pairs"]:
                            raise ValueError("score mismatch")
                        result["verified"] += 1
                    if score > best:
                        best = score
                        best_path = path + [step]
                    if compatible == 2:
                        best_both = max(best_both, score)
                    next_frontier.append((new, path+[step]))
            result["layers"].append({"distance": level, "new_pairs": len(next_frontier),
                                     "compatible_with_M": dict(sorted(histogram.items())),
                                     "best": None if best < 0 else best,
                                     "best_path": best_path,
                                     "best_both_M": None if best_both < 0 else best_both})
            frontier = next_frontier
        return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--depth", type=int, choices=(1, 2), default=2)
    parser.add_argument("--check-every", type=int, default=0,
                        help="verify every kth new labeled pair independently (0 disables)")
    args = parser.parse_args()
    if args.check_every < 0:
        parser.error("--check-every cannot be negative")
    instance = Exchange(json.loads(args.candidate.read_text(encoding="utf-8-sig")))
    print(json.dumps(instance.search(args.depth, args.check_every)))
