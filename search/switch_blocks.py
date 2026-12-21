"""Simultaneous arbitrary recoloring of all 13 internal six-point blocks."""

import json
from switch import ROOT, V, build_tables, ham


def matchings(points):
    if not points:
        yield frozenset()
        return
    a, *tail = points
    for b in tail:
        for rest in matchings([x for x in tail if x != b]):
            yield rest | {(a, b)}


def options(r, rows):
    factors = list(range(r, 65, 13))
    edges = list(matchings(factors + [65]))
    assert len(edges) == 15
    variants, original = [], []
    for f in factors:
        choices = []
        for matching in edges:
            a = rows[f].copy()
            for x, y in matching:
                a[x], a[y] = y, x
            choices.append(a)
        original.append(choices.index(rows[f]))
        variants.append(choices)

    def extend(prefix, used):
        if len(prefix) == 5:
            yield prefix
            return
        for k, matching in enumerate(edges):
            if not used & matching:
                yield from extend(prefix + (k,), used | matching)

    states = list(extend((), frozenset()))
    assert len(states) == 720
    return variants, states, states.index(tuple(original))


def main():
    rows, _ = build_tables(json.loads((ROOT / "results/k66_orbit16.json").read_text()))
    shift = [(x + 1) % 65 if x != 65 else 65 for x in V]
    assert all(rows[shift[i]][shift[x]] == shift[rows[i][x]] for i in range(65) for x in V)
    for i, row in enumerate(rows):
        block = {65, *range(i % 13, 65, 13)}
        assert {row[x] for x in block} == block
        assert all(ham(row, rows[j]) == (i % 13 != j % 13) for j in range(i))

    a, left, base_a = options(0, rows)
    b, right, base_b = options(1, rows)
    mask = {(j, y): sum(1 << k for k, s in enumerate(right) if s[j] == y)
            for j in range(5) for y in range(15)}
    allowed = {(i, x, j): sum(mask[j, y] for y in range(15) if ham(a[i][x], b[j][y]))
               for i in range(5) for x in range(15) for j in range(5)}
    valid = []
    for k, state in enumerate(left):
        candidates = (1 << len(right)) - 1
        for i, x in enumerate(state):
            for j in range(5):
                candidates &= allowed[i, x, j]
        if candidates:
            valid.append((k, candidates))
    assert len(valid) == 1 and valid[0][0] == base_a
    assert valid[0][1] & (1 << base_b)
    print(json.dumps(dict(block_options=len(left), assignments=len(left)**13,
                          adjacent_pairs=len(left)*len(right),
                          compatible_pairs=valid[0][1].bit_count(),
                          allowed_left_states=len(valid), left_must_be_original=True)))


if __name__ == "__main__":
    main()
