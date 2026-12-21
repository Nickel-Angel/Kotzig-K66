"""Rebuild and check the K66 P1F from two K34 quotient rows and five crossing labels.

No input is needed. --catalogue reads the two rows from the Q32 search catalogue
instead, and --check compares the full result with a previously exported solution.
"""
import argparse
from itertools import combinations
import json
from pathlib import Path

# K34 has group vertices 0..31 and poles 32,33. Both rows contain 0-32 and 18-33.
U = [(1,20),(2,28),(3,6),(4,24),(5,11),(7,12),(8,25),(9,31),
     (10,30),(13,22),(14,21),(15,29),(16,17),(19,27),(23,26)]
V = [(1,23),(2,10),(3,6),(4,31),(5,17),(7,25),(8,9),(11,21),
     (12,30),(13,28),(14,27),(15,22),(16,29),(19,26),(20,24)]
CROSS = {1, 2, 3, 10, 15}


def mul(x, y):
    """Left multiplication in Q32. Code i+8*j+16*s means a^(i+8*s) b^j."""
    a, b = x % 8 + x // 16 * 8, (x // 8) % 2
    c, d = y % 8 + y // 16 * 8, (y // 8) % 2
    t = (a + (-1)**b * c + 8 * b * d) % 16
    return t % 8 + 8 * (b ^ d) + 16 * (t // 8)


def label(i, j):
    inv = next(g for g in range(32) if mul(g, i) == 0)
    d = mul(inv, j) % 16
    return d if d >= 8 else min(d, 8 - d)


def catalogue_rows(path):
    data = json.loads(path.read_text(encoding="utf-8-sig"))
    if data["group"] != "Q32":
        raise ValueError("expected a Q32 catalogue")
    rows = []
    for index, swap in [(7, False), (73, True)]:
        f = data["seeds"][index]
        t = next(g for g in range(32) if mul(g, f[32 + swap]) == 0)
        if mul(t, f[33 - swap]) != 18:
            raise ValueError("wrong pole partner")
        row = [tuple(sorted((mul(t, i), mul(t, j))))
               for i, j in enumerate(f) if i < j < 32]
        rows.append(sorted(row))
    if rows != [U, V]:
        raise ValueError("quotient rows do not match the compact construction")
    return rows


def lift(row, second):
    def point(i, side):
        if second:
            return (i ^ 16) if side else 32 + i
        return 32 * side + i

    f = [(64, point(0, 0)), (65, point(0, 1)), (point(18, 0), point(18, 1))]
    for i, j in row:
        cross = (label(i, j) in CROSS) ^ second
        f.extend((point(i, s), point(j, s ^ cross)) for s in range(2))
    return f


def build(rows):
    factors = []
    for second, row in enumerate(rows):
        base = lift(row, second)
        for g in range(32):
            def move(x):
                return x if x >= 64 else x // 32 * 32 + mul(g, x % 32)
            factors.append(sorted(sorted((move(x), move(y))) for x, y in base))
    factors.append([[x, x ^ 16] for x in range(64) if x < (x ^ 16)] + [[64, 65]])
    return factors


def verify(factors):
    seen = set()
    mate = []
    if len(factors) != 65:
        raise ValueError("wrong number of rows")
    for f in factors:
        if sorted(x for e in f for x in e) != list(range(66)):
            raise ValueError("row is not a perfect matching")
        m = [0] * 66
        for x, y in f:
            m[x], m[y] = y, x
            seen.add(tuple(sorted((x, y))))
        mate.append(m)
    if len(seen) != 2145:
        raise ValueError("edge partition failed")
    for i, j in combinations(range(65), 2):
        x, cycle = 0, set()
        for k in range(66):
            cycle.add(x)
            x = mate[j if k % 2 else i][x]
        if x or len(cycle) != 66:
            raise ValueError(f"failed pair {i} {j}")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--catalogue", type=Path)
    cli.add_argument("--check", type=Path)
    args = cli.parse_args()
    rows = catalogue_rows(args.catalogue) if args.catalogue else [U, V]
    factors = build(rows)
    verify(factors)
    labels = [1, 2, 3, 4, *range(8, 16)]
    mask = sum(1 << i for i, d in enumerate(labels) if d in CROSS)
    data = dict(order=66, family="Q32xC2", seeds=[7, 73], orientations=[0, 128],
                mask=mask, good_pairs=2080, factors=factors)
    if args.check:
        reference = json.loads(args.check.read_text(encoding="utf-8-sig"))
        if reference != data:
            raise ValueError("exported data disagree")
        print("K66 verified: 65 matchings, 2145 distinct edges, 2080 Hamiltonian pairs. Exact JSON match.")
    else:
        print(json.dumps(data, separators=(",", ":")))

