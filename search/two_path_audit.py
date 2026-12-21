"""Recover a two-path witness from the actual matchings and audit all counts."""
from collections import Counter
import argparse
import json
from pathlib import Path
import sys

if __package__:
    from .lift_rank import kernel
else:
    from lift_rank import kernel
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify_k66 import build_tables, cycle_type


def require(condition, message):
    if not condition:
        raise ValueError(message)


def audit(data):
    n = data["order"]
    require(10 <= n <= 66 and n % 8 == 2, "unsupported order")
    m = (n - 2) // 4
    q = 2 * m
    mate, _ = build_tables(data, n)
    A, B = 2 * q, 2 * q + 1

    def point(v):
        return v % q // m, v % m + (v // q) * m

    def shift(v, d):
        if v >= A:
            return v
        c, i = point(v)
        j = (i + d) % q
        return c*m + j % m + j // m*q

    require(mate[-1] == [(x+q) % A for x in range(A)] + [B, A], "wrong M")
    for start in (0, q):
        for d in range(q):
            require(all(mate[start+d][shift(x, d)] == shift(y, d)
                        for x, y in enumerate(mate[start])), "incorrect translated row")

    # Contract M directly, keeping the entering sheet and predecessor sets.
    def project(row):
        x = row[A]
        seen = 0
        path, sheets, before = [], [0]*q, [0]*q
        while x != B:
            u = x % q
            require(x < A and not (seen >> u & 1), "repeated projected point")
            path.append(u)
            sheets[u] = x // q
            before[u] = seen
            seen |= 1 << u
            x = row[mate[-1][x]]
        require(len(path) == q, "a path did not span the projection")
        return path, sheets, before

    projected = list(map(project, mate[:-1]))
    labels = [Counter(), Counter()]
    recovered = {}
    for r in range(2):
        path, sheets, _ = projected[r*q]
        require(path[0] == r*m and path == data["paths"][r], "path mismatch")
        for u, v in zip(path, path[1:]):
            x, y = u+(1-sheets[u])*q, v+sheets[v]*q
            (c, a), (e, b) = point(x), point(y)
            if c == e:
                dist = min((a-b) % q, (b-a) % q)
                d = min(dist, m-dist)
                key = m+c*(m//2)+d-1
                high = ((x//q) ^ (y//q)) if 2*d == m else int(d != dist)
            else:
                delta = ((b-a) if c == 0 else (a-b)) % q
                key, high = delta % m, delta // m
            bit = high ^ int(key in recovered)
            require(recovered.setdefault(key, bit) == bit, "inconsistent lift assignment")
            labels[r][key] += 1
    quotas = Counter({d: 1 if d in (3*m//2-1, 2*m-1) else 2 for d in range(q)})
    require(labels[0]+labels[1] == quotas, "invalid distance quotas")
    mask = sum(v << d for d, v in recovered.items())
    require(mask == data["mask"], "mask mismatch")

    # Compare the rank identity with the lengths of the actual cycles,
    # including the two automatically successful antipodal comparisons.
    ranks_checked = 0
    ordinary = []
    for a, b, ds in [(0, 0, range(1, m+1)), (q, q, range(1, m+1)),
                     (0, q, range(q))]:
        good = []
        _, s, p = projected[a]
        for d in ds:
            _, t, h = projected[b+d]
            rows = [p[u] ^ h[u] ^ ((s[u] ^ t[u]) << u) for u in range(q)]
            expected = 1 + sum(1 for _ in kernel(rows))
            actual = cycle_type(mate[a], mate[b+d])
            require(expected == len(actual), "nullity/cycle count mismatch")
            ranks_checked += 1
            if actual == (n,):
                good.append(d)
        ordinary.append(good)
    good_counts = Counter()
    for i, first in enumerate(mate):
        for k in range(i+1, len(mate)):
            if cycle_type(first, mate[k]) == (n,):
                good_counts["M" if k == 2*q else "cross" if i < q <= k else
                            "first" if i < q else "second"] += 1
    total = sum(good_counts.values())
    require(good_counts["M"] == 2*q and m in ordinary[0] and m in ordinary[1],
            "automatic pairs failed")
    require(total == data["good_pairs"] == q*(1+sum(map(len, ordinary))),
            "shift score mismatch")
    families = [good_counts[key] + q for key in ("first", "second")]
    summary = {"order": n, "hamiltonian_pairs": total,
               "family_pairs_including_M": families, "family_pair_target": q*(q+1)//2,
               "cross_pairs": good_counts["cross"], "rank_checks": ranks_checked,
               "shared": sorted(labels[0].keys() & labels[1].keys()),
               "good_shifts": ordinary}
    # Each failed cross shift is a matching of q forbidden colour pairs.
    if max(families) == q*(q+1)//2 and len(ordinary[2]) < q:
        summary["maximum_pairwise_hamiltonian_subfamily"] = q+1
    return summary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    print(json.dumps(audit(json.loads(args.candidate.read_text(encoding="utf-8-sig")))))
