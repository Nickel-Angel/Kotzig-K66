"""Threshold search over every recoloring supported at three vertices."""

from itertools import combinations, permutations
from time import process_time
import json
import sys

from switch import ROOT, F, V, PAIRS, TARGET, as_data, build_tables, ham, verify

PERMS = list(permutations(range(3)))
# Relative image of a factor with permutation p if its partner uses q.
REL = [[PERMS.index(tuple(q.index(x) for x in p)) for q in PERMS] for p in PERMS]


def triple_orbits():
    seen = set()
    for triple in combinations(V, 3):
        if triple not in seen:
            orbit = {tuple(sorted((u*x+t) % 65 if x != 65 else 65 for x in triple))
                     for t in F for u in (1, 16, 61)}
            seen.update(orbit)
            yield triple, len(orbit)


def solve(triple, rows, color, deadline):
    # Fix the colors of the three internal edges by a common relabeling of T.
    fixed = {color[x][y] for x, y in combinations(triple, 2)}
    free = sorted(set(F) - fixed)
    table = []
    for p in PERMS:
        perm = list(V)
        for i, x in enumerate(triple):
            perm[x] = triple[p[i]]
        image = [row.copy() for row in rows]
        for i in F:
            for x in triple:
                y = rows[i][x]
                image[i][perm[x]], image[i][perm[y]] = perm[y], perm[x]
        table.append(image)

    # Bit 6*i+p codes choice p in factor i. Hard incompatibility is a repeated
    # edge. Soft incompatibility is loss of a previously Hamiltonian pair.
    forbidden, loss = [0] * 390, [0] * 390
    for i, j in PAIRS:
        b = rows[j]
        good = ham(rows[i], b)
        kinds = [None]
        for k in range(1, 6):
            a = table[k][i]
            kinds.append(forbidden if any(a[x] == b[x] for x in triple)
                         else loss if good and not ham(a, b) else None)
        for p, rel in enumerate(REL):
            for q, k in enumerate(rel):
                dest = kinds[k]
                if dest is not None:
                    x, y = 6*i+p, 6*j+q
                    dest[x] |= 1 << y
                    dest[y] |= 1 << x

    # Each touched bad K5 has at most three distinct images of its closed
    # six-set, so even the best split (2,2,1) leaves two failed pairs.
    bound = 8 * sum(0 < sum(x == 65 or x % 13 == r for x in triple) < 3
                    for r in range(13))
    nodes = leaves = ties = unchanged = 0

    def visit(assigned, remaining, budget):
        nonlocal nodes, leaves, ties, unchanged
        nodes += 1
        if nodes % 1024 == 0 and process_time() > deadline:
            raise TimeoutError("CPU limit exceeded")
        if not remaining:
            leaves += 1
            out = [table[((assigned >> (6*i)) & 63).bit_length()-1][i] for i in F]
            score = verify(as_data(out), invariants=False)["hamiltonian_pairs"]
            ties += score == TARGET
            unchanged += out == rows
            if score > TARGET:
                (ROOT / "results/switch_better.json").write_text(json.dumps(as_data(out)))
                raise RuntimeError(f"strict improvement at {triple}: {score}")
            return
        best = (7, 0)
        unavoidable = 0
        for i in remaining:
            costs = [((loss[x] & assigned).bit_count(), x) for x in range(6*i, 6*i+6)
                     if not forbidden[x] & assigned]
            if not costs:
                return
            costs.sort()
            unavoidable += costs[0][0]
            if unavoidable > budget:
                return
            rank = (len(costs), costs[0][0] - costs[-1][0])
            if rank < best:
                best, branch, domain = rank, i, costs
        tail = [i for i in remaining if i != branch]
        for cost, x in domain:
            if unavoidable + cost - domain[0][0] > budget:
                break
            visit(assigned | (1 << x), tail, budget - cost)

    visit(sum(1 << (6*i) for i in fixed), free, bound)
    assert unchanged == 1
    return nodes, leaves, ties


def main():
    start = process_time()
    rows, color = build_tables(json.loads((ROOT / "results/k66_orbit16.json").read_text()))
    for i, j in PAIRS:
        assert ham(rows[i], rows[j]) == (i % 13 != j % 13)
    for i in F:
        block = {65, *range(i % 13, 65, 13)}
        assert {rows[i][x] for x in block} == block
    for t, u in [(1, 1), (0, 16)]:
        p = [(u*x+t) % 65 for x in F] + [65]
        assert all(rows[p[i]][p[x]] == p[rows[i][x]] for i in F for x in V)
    by_type = {}
    for triple, count in triple_orbits():
        nodes, leaves, ties = solve(triple, rows, color, start + 90)
        key = "pole" if 65 in triple else "finite"
        info = by_type.setdefault(key, dict(triples=0, representatives=0, nodes=0, leaves=0,
                                             nontrivial_ties=0))
        info["triples"] += count
        info["representatives"] += 1
        info["nodes"] += nodes
        info["leaves"] += leaves
        info["nontrivial_ties"] += ties - 1
    assert sum(info["triples"] for info in by_type.values()) == 45760
    print(json.dumps(by_type))
    print(f"CPU seconds {process_time()-start:.2f}", file=sys.stderr)


if __name__ == "__main__":
    main()
