"""Independent audit of the small even-starter catalogue and of a lifted pair."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import verify_k66 as verify


def transport(row, p):
    out = [-1] * len(row)
    for i, j in enumerate(row):
        out[p[i]] = p[j]
    return tuple(out)


def edges(row):
    return [(i, j) for i, j in enumerate(row) if i < j]


def tables(tag):
    q = int(tag[1:])
    r = q // 4
    if tag[0] == "C":
        mult = [[(i + j) % q for j in range(q)] for i in range(q)]
        autos = [[(i * u) % q for i in range(q)] for u in range(1, q, 2)]
    else:
        assert tag[0] == "Q" and q in (16, 32)
        # Signed rotations (sign of the representative is the central bit).
        rep = [(i % r + r * (i // (2 * r)), (i // r) % 2) for i in range(q)]
        ix = {p: i for i, p in enumerate(rep)}
        mult = [[ix[((a + (-1)**b * c + b*d*r) % (2*r), b ^ d)]
                 for c, d in rep] for a, b in rep]
        autos = [[ix[((u * a + v * b) % (2*r), b)] for a, b in rep]
                 for u in range(1, 2*r, 2) for v in range(2*r)]
    inv = [row.index(0) for row in mult]
    assert all(tuple(mult[i][j] for j in range(q)) == tuple(j ^ (q // 2) for j in range(q))
               for i in [q // 2])
    for a in autos:
        assert sorted(a) == list(range(q))
        assert all(a[mult[i][j]] == mult[a[i]][a[j]] for i in range(q) for j in range(q))
    return mult, inv, autos


def all_orientations(seed, mult, inv, autos):
    q = len(mult)
    for rev in range(2):
        t = mult[inv[seed[q + rev]]]
        for a in autos:
            yield transport(seed, [a[t[i]] for i in range(q)] + [q + rev, q + 1 - rev])


def audit(data):
    assert data["done"] == data["prefixes"]
    tag, seeds = data["group"], data["seeds"]
    mult, inv, autos = tables(tag)
    q = len(mult)
    orbit_sizes = Counter()
    distinct = set()
    for seed in seeds:
        assert seed[q] == 0
        rows = [edges(transport(seed, perm + [q, q + 1])) for perm in mult]
        rows.append([(q, q + 1)] + [(i, i + q//2) for i in range(q//2)])
        mate, _ = verify.build_tables(dict(factors=rows), q + 2)
        assert all(verify.cycle_type(a, b) == (q + 2,) for a, b in combinations(mate, 2))
        orbit = set(all_orientations(seed, mult, inv, autos))
        assert not distinct.intersection(orbit)
        distinct.update(orbit)
        orbit_sizes[len(orbit)] += 1
    return dict(group=tag, seeds=len(seeds), oriented_seeds=len(distinct),
                orbit_size_histogram=orbit_sizes, hamiltonian_pairs_per_seed=q*(q+1)//2)


def quotient(rows, q, second):
    h = q + (q // 2 if second else 0)
    perm = [i ^ h for i in range(2*q)] + [2*q+1, 2*q]
    fixed = [f for f in rows if transport(f, perm) == tuple(f)]
    assert len(fixed) == q + 1
    pairs = [(q+i, i ^ (q//2)) if second else (i, q+i) for i in range(q)]
    pairs.append((2*q, 2*q+1))
    where = {x: i for i, p in enumerate(pairs) for x in p}
    projected = []
    for row in fixed:
        part = set()
        for x, y in edges(row):
            a, b = where[x], where[y]
            part.add(tuple(sorted((a, b) if a != b else (a, q+1))))
        projected.append(sorted(part))
    mate, _ = verify.build_tables(dict(factors=projected), q + 2)
    assert all(verify.cycle_type(a, b) == (q + 2,) for a, b in combinations(mate, 2))
    return fixed, mate


def confirm(data, example):
    mult, inv, autos = tables(data["group"])
    q = len(mult)
    n = 2*q+2
    rows, _ = verify.build_tables(example, n)
    count = sum(verify.cycle_type(a,b)==(n,) for a,b in combinations(rows, 2))
    assert count == example["good_pairs"]
    recipes = []
    labels = sorted({min(i % (q//2), inv[i] % (q//2)) for i in range(1, q//2)})
    word = [None] * len(labels)
    for second in range(2):
        fixed, small = quotient(rows, q, second)
        assert fixed[:-1] == rows[second*q:(second+1)*q] and fixed[-1] == rows[-1]
        ref = example["seeds"][second]
        variants = list(all_orientations(data["seeds"][ref], mult, inv, autos))
        assert variants[example["orientations"][second]] == tuple(small[0])
        for i in range(q):
            trans = mult[i] + [v+q for v in mult[i]] + [2*q, 2*q+1]
            assert transport(fixed[0], trans) == tuple(fixed[i])
        for i, j in edges(small[0]):
            if j >= q:
                continue
            d = mult[inv[i]][j]
            b = labels.index(min(d % (q//2), inv[d] % (q//2)))
            # In the second quotient the selected layer bit is complemented.
            mark = fixed[0][i + second*q] // q
            assert word[b] in (None, mark)
            word[b] = mark
        recipes.append(dict(catalogue_index=ref, quotient_hamiltonian_pairs=q*(q+1)//2))
    assert all(x in (0, 1) for x in word)
    mask = sum(x << i for i,x in enumerate(word))
    assert mask == example["mask"]
    cross = [verify.cycle_type(rows[0], rows[q+i]) for i in range(q)]
    assert cross[:q//2] == cross[q//2:]
    assert count == q*(q+1) + q*cross.count((n,))
    return dict(group=data["group"]+"xC2", order=n, mask=mask, quotients=recipes,
                hamiltonian_pairs=count, cross_types=cross[:q//2], perfect=count == (n-1)*(n-2)//2)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("catalogue", type=Path)
    p.add_argument("sample", type=Path, nargs="?")
    args = p.parse_args()
    cat = json.loads(args.catalogue.read_text(encoding="utf-8-sig"))
    if args.sample:
        result = confirm(cat, json.loads(args.sample.read_text(encoding="utf-8-sig")))
    else:
        result = audit(cat)
    print(json.dumps(result))

