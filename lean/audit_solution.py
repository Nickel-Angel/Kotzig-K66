"""Independent audit of the published K66 witness.

Read the Lean literals, reconstruct Q32 by 2x2 matrices over F17, and test
the explicit edges and all pairs. No imports from the search or generators.
"""
import ast
from collections import deque
from itertools import combinations
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent


def check(condition, message):
    if not condition:
        raise ValueError(message)


def product(x, y):
    a, b, c, d = x
    u, v, w, z = y
    return ((a*u+b*w) % 17, (a*v+b*z) % 17, (c*u+d*w) % 17, (c*v+d*z) % 17)


def representation():
    # 3 has order 16 modulo 17, and 6 is its inverse.
    one, a, b = (1, 0, 0, 1), (3, 0, 0, 6), (0, 16, 1, 0)
    powers = [one]
    for _ in range(16):
        powers.append(product(powers[-1], a))
    check(len(set(powers)) == 16 and powers[16] == one, "wrong order of a")
    check(product(b, b) == powers[8] and product(b, a) == product(powers[15], b),
          "wrong generator relations")
    reflex = [product(x, b) for x in powers[:16]]
    elements = powers[:8] + reflex[:8] + powers[8:16] + reflex[8:]
    check(len(set(elements)) == 32, "matrix representation is not faithful")
    label = {x: i for i, x in enumerate(elements)}
    action = [[label[product(t, x)] for x in elements] for t in elements]
    for t, image in enumerate(action):
        check(sorted(image) == list(range(32)), "not a permutation")
        i, j = t % 8 + 8*(t // 16), (t // 8) % 2
        exponent = (i+8 if j else -i) % 16
        inverse = exponent % 8 + 8*j + 16*(exponent // 8)
        check(image[inverse] == action[inverse][t] == 0, "wrong inverse label")
    return action


def literal(text, name):
    match = re.search(r"\b" + name + r"\s*(?::\s*(?:Base|List Nat)\s*)?:=\s*(\[[^]]*\])", text)
    check(match is not None, f"missing {name}")
    return ast.literal_eval(match.group(1))


def load_lean():
    small = (ROOT / "Solution66Compact.lean").read_text(encoding="utf-8-sig")
    check("def group : Kind := .quaternion" in small, "unexpected group")
    bases = [literal(small, name) for name in ("p", "q")]
    full = (ROOT / "Solution66.lean").read_text(encoding="utf-8-sig")
    mates = [x.to_bytes(66, "little") for x in literal(full, "mates")]
    colours = [x.to_bytes(66, "little") for x in literal(full, "colours")]
    check(len(mates) == 65 and len(colours) == 66, "incorrect table dimensions")
    ranks = []
    refs = re.search(r"\branks\s*:=\s*\[([^]]*)\]", full)
    check(refs and refs.group(1).replace(",", " ").split() == [f"ranks{i}" for i in range(65)],
          "unexpected rank row references")
    for i in range(65):
        row = [x.to_bytes(66, "little") for x in literal(full, "ranks"+str(i))]
        check(len(row) == i, f"incorrect rank row {i}")
        ranks.append(row)
    return bases, mates, colours, ranks


def norm(edges):
    return sorted(tuple(sorted(pair)) for pair in edges)


def audit():
    action = representation()
    bases, mates, colours, ranks = load_lean()
    compact = json.loads((ROOT.parent / "results/k66_solution.compact.json").read_text(encoding="utf-8-sig"))
    full = json.loads((ROOT.parent / "results/k66_solution.json").read_text(encoding="utf-8-sig"))
    check(compact["order"] == full["order"] == 66 and compact["family"] == "Q32xC2",
          "unexpected metadata")
    check(list(map(norm, bases)) == list(map(norm, compact["bases"])), "base lists differ")
    factors = []
    for base in bases:
        check(sorted(x for edge in base for x in edge) == list(range(66)), "invalid base")
        for image in action:
            permutation = image + [32+x for x in image] + [64, 65]
            factors.append(norm((permutation[x], permutation[y]) for x, y in base))
    factors.append(norm([(64, 65)] + [(x, x+16) for x in [*range(16), *range(32, 48)]]))
    check(factors == list(map(norm, full["factors"])), "developed JSON differs")
    check(sorted(edge for row in factors for edge in row) == list(combinations(range(66), 2)),
          "incorrect edge multiset")
    # A commuting extra involution exchanges the two copies and both poles.
    flip = [*range(32, 64), *range(32), 65, 64]
    for i, row in enumerate(factors):
        check(sorted(x for edge in row for x in edge) == list(range(66)), "not a perfect matching")
        target = i ^ 16 if 32 <= i < 64 else i
        check(norm((flip[x], flip[y]) for x, y in row) == factors[target], "wrong extra involution")
        for x, y in row:
            check(mates[i][x] == y and mates[i][y] == x, "mate mismatch")
            check(colours[x][y] == colours[y][x] == i, "colour mismatch")
    pairs = 0
    for j, i in combinations(range(65), 2):
        f, h = mates[i], mates[j]
        path, x = [], 0
        for step in range(66):
            path.append(x)
            x = (f if step % 2 == 0 else h)[x]
        check(x == 0 and sorted(path) == list(range(66)), f"bad tour {i},{j}")
        dist, queue = [None]*66, deque([0])
        dist[0] = 0
        while queue:
            x = queue.popleft()
            for y in (f[x], h[x]):
                if dist[y] is None:
                    dist[y] = dist[x]+1
                    queue.append(y)
        check(bytes(dist) == ranks[i][j], f"rank mismatch {i},{j}")
        pairs += 1
    return {"matrix_group_order": len(action), "bases": len(bases), "factors": len(factors),
            "edges": sum(map(len, factors)), "mate_entries": 65*66, "tours": pairs,
            "rank_entries": pairs*66, "extra_involution": True}


if __name__ == "__main__":
    print(json.dumps(audit()))
