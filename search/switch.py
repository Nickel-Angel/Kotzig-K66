"""Exhaust all one- and two-step vertex/factor switches at k66_orbit16."""

from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations
import json
from operator import xor
from pathlib import Path
import sys
from time import process_time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from verify_k66 import build_tables, verify

V = range(66)
F = range(65)
PAIRS = list(combinations(F, 2))
INC = [sum(1 << k for k, pair in enumerate(PAIRS) if f in pair) for f in F]
TARGET = 1950


def as_data(rows):
    return {"order": 66, "factors": [[(x, y) for x, y in enumerate(row) if x < y]
                                      for row in rows]}


def apply(rows, move):
    kind, a, b, support = move
    out = [list(row) for row in rows]
    if kind == "V":
        for i in support:
            r = out[i]
            r[a], r[b] = r[b], r[a]
            r[r[a]], r[r[b]] = a, b
    else:
        for x in support:
            out[a][x], out[b][x] = out[b][x], out[a][x]
    return out


def cycles(a, b):
    used = [False] * 66
    for start in V:
        if used[start]:
            continue
        x, path = start, []
        while not used[x]:
            y = a[x]
            path.extend((x, y))
            used[x] = used[y] = True
            x = b[y]
        yield tuple(path)


def ham(a, b):
    x = 0
    for step in range(1, 34):
        x = b[a[x]]
        if not x:
            return step == 33
    raise AssertionError("invalid pair")


def choices(parts):
    # Exclude the first component to identify complementary switches.
    for k in range(1, len(parts)):
        for selected in combinations(parts[1:], k):
            yield sum(selected, ())


def row_cycles(rows, color, a, b):
    perm = {i: color[b][r[a]] for i, r in enumerate(rows) if r[a] != b}
    while perm:
        i, part = next(iter(perm)), []
        while i in perm:
            part.append(i)
            i = perm.pop(i)
        yield tuple(part)


def orbit_size(a, b):
    """Zero off the representative, else size under translations and x -> 16x."""
    if a:
        return 0
    if b == 65:
        return 65
    ds = {min(x, 65 - x) for x in (b * u % 65 for u in (1, 16, 61))}
    return 65 * len(ds) if b == min(ds) else 0


def neighbors(rows, score, first=False):
    color = [[-1] * 66 for _ in V]
    for i, row in enumerate(rows):
        for x, y in enumerate(row):
            color[x][y] = i
    one, two = 0, 0
    mark, degree, bad = [0] * 66, [0] * 65, []
    for k, (i, j) in enumerate(PAIRS):
        parts = list(cycles(rows[i], rows[j]))
        flag = 1 << k
        if len(parts) == 1:
            degree[i] += 1
            degree[j] += 1
            one |= flag
            marked = parts[0][::2]  # odd/even partition of the Hamiltonian cycle
        else:
            bad.append((i, j, parts))
            if len(parts) != 2:
                continue
            two |= flag
            marked = parts[0]  # component partition
        for x in marked:
            mark[x] |= flag
    assert score == one.bit_count()

    for a, b in combinations(V, 2):
        weight = orbit_size(a, b) if first else 1
        if not weight:
            continue
        diff = mark[a] ^ mark[b]
        gain, loss = diff & two, ~diff & one
        for support in choices(list(row_cycles(rows, color, a, b))):
            cut = reduce(xor, (INC[i] for i in support))
            total = score + (gain & cut).bit_count() - (loss & cut).bit_count()
            yield ("V", a, b, support), total, weight

    for i, j, parts in bad:
        weight = orbit_size(i, j) if first else 1
        if not weight:
            continue
        for support in choices(parts):
            a, b = rows[i].copy(), rows[j].copy()
            for x in support:
                a[x], b[x] = b[x], a[x]
            total = score - degree[i] - degree[j]
            for f in F:
                if f != i and f != j:
                    total += ham(a, rows[f]) + ham(b, rows[f])
            yield ("F", i, j, support), total, weight


def check(rows, score):
    assert verify(as_data(rows), invariants=False)["hamiltonian_pairs"] == score


def main():
    start = process_time()
    data = json.loads((ROOT / "results/k66_orbit16.json").read_text())
    rows, _ = build_tables(data)
    check(rows, TARGET)
    # Check that the stated automorphisms really act on this particular input.
    for t, u in [(1, 1), (0, 16)]:
        p = [(u * x + t) % 65 for x in F] + [65]
        assert all(rows[p[i]][p[x]] == p[rows[i][x]] for i in F for x in V)
    hist, trials, witnesses = defaultdict(Counter), Counter(), {}
    maxima = defaultdict(lambda: -1)

    def record(path, score, weight, parent):
        kind = "".join(move[0] for move in path)
        hist[kind][score] += weight
        trials[kind] += 1
        if score > maxima[kind]:
            check(apply(parent, path[-1]), score)
            maxima[kind] = score
            witnesses[kind] = path

    for first, s1, weight in neighbors(rows, TARGET, first=True):
        changed = apply(rows, first)
        check(changed, s1)
        record([first], s1, weight, rows)
        for second, s2, _ in neighbors(changed, s1):
            if s2 == TARGET and first[:3] == second[:3] and set(first[3]) == set(second[3]):
                assert apply(changed, second) == rows
                continue  # omit literal immediate inverses
            record([first, second], s2, weight, changed)
        if process_time() - start > 210:
            raise TimeoutError("CPU limit reached, no full result written")
    summary = {}
    for kind, counts in sorted(hist.items()):
        summary[kind] = dict(trials=trials[kind], paths=sum(counts.values()),
                             minimum=min(counts), maximum=max(counts),
                             ties=counts[TARGET], improvements=sum(
                                 n for s, n in counts.items() if s > TARGET),
                             best_path=witnesses[kind])
    print(json.dumps(summary, separators=(",", ":")))
    print(f"CPU seconds {process_time()-start:.2f}", file=sys.stderr)


if __name__ == "__main__":
    main()
