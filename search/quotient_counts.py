"""State counts for the two additive quotients of Z_65. Standard library only."""
import json
from collections import Counter
from itertools import combinations
from math import comb, factorial, prod


def compositions(total, parts):
    for cuts in combinations(range(1, total + parts), parts - 1):
        ticks = (0,) + cuts + (total + parts,)
        yield tuple(b - a - 1 for a, b in zip(ticks, ticks[1:]))


def quotient(m):
    h = 65 // m
    k = (m - 1) // 2
    d = [h // 2] + [h] * k
    sizes = [h - 1] + [h] * (m - 1)
    mask_count = min((abs(32 - 2 * n), n) for n in range(1, 17)
                     if any(sum(chunk) == n for t in range(1, k + 1)
                            for chunk in combinations(d, t)))[1]
    groups = Counter()
    for x, y in combinations(range(1, 65), 2):
        r = (y - x) % m
        a, b = (x, y) if r <= k else (y, x)
        groups[(min(r, (-r) % m), a % m)] += 1
    assert sum(groups.values()) == 2016
    counts = [comb(c + m - 1, m - 1) for c in d]
    result = dict(index=m, subgroup=h, sizes=sizes, targets=d,
                  cell_size_histogram=dict(Counter(groups.values())),
                  raw_projection_count=prod(counts), half_edges=mask_count,
                  endpoint_mask_bound=comb(64, 2 * mask_count),
                  half_row_bound=63**mask_count,
                  after_solving_last_layer_bound=prod(counts[:-1]))
    # For m=5 solve x_t+x_{t-2}=b_t around the odd cycle. The last
    # layer is forced rationally. Test integrality and nonnegativity.
    if m == 5:
        tables, max_masks, total_masks = 0, 0, 0
        first = list(compositions(h, m))
        for loops in compositions(h // 2, m):
            rem = [s - 2 * n for s, n in zip(sizes, loops)]
            for ones in first:
                need = [ones[t] + ones[t-1] for t in range(m)]
                b = [r - n for r, n in zip(rem, need)]
                if min(b) < 0:
                    continue
                # 2 x_t = b_t - b_{t-2} + ... + b_{t-8}
                xx = [b[t] - b[t-2] + b[t-4] - b[(t-6) % m] + b[(t-8) % m]
                      for t in range(m)]
                if min(xx) < 0 or any(z % 2 for z in xx):
                    continue
                assert sum(xx) == 2 * h
                tables += 1
                masks = prod(comb(s, n) for s, n in zip(sizes, need))
                max_masks = max(max_masks, masks)
                total_masks += masks
        result.update(degree_feasible_tables=tables, max_masks_per_table=max_masks,
                      sum_mask_bounds=total_masks)
    return result


def conflict_graph():
    rows = [(x, y, min(y-x, 65-(y-x))) for x, y in combinations(range(1, 65), 2)]
    degrees = [0]*len(rows)
    for i, (a,b,d) in enumerate(rows):
        for j in range(i):
            x,y,e = rows[j]
            if d == e or x in (a,b) or y in (a,b):
                degrees[i] += 1
                degrees[j] += 1
    return dict(rows=len(rows), edges=sum(degrees)//2, degree_histogram=dict(Counter(degrees)))


def main():
    # Conditional probability for a uniformly random matching against one
    # fixed matching, given edge-disjointness (inclusion-exclusion).
    matchings = [prod(range(1, 2*n, 2)) for n in range(34)]
    disjoint = sum((-1)**i * comb(33,i) * matchings[33-i] for i in range(34))
    ham = 2**32 * factorial(32)
    p = ham / disjoint
    print(json.dumps(dict(quotients=[quotient(5), quotient(13)], conflict_graph=conflict_graph(),
                          starter_upper_bound=matchings[32],
                          disjoint_matchings=disjoint, hamiltonian_matchings=ham,
                          conditional_p=p, independent_heuristic=p**32), indent=2))


if __name__ == "__main__":
    main()
