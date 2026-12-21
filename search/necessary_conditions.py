"""Independent tests of necessary conditions for cyclic-starter trades.

Run python -B search/necessary_conditions.py from the repository root.
A mask indexes unordered differences, including for the patterned starter.
Only the standard library is needed. No long search is started.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations
from math import comb, gcd
from pathlib import Path
from random import Random
import json

ROOT = Path(__file__).resolve().parents[1]


def norm(x, q):
    return min(x % q, (-x) % q)


def diff(x, y, q):
    return 1 << (norm(x - y, q) - 1)


def mate_table(q, edges):
    f = [None] * (q + 1)
    f[0], f[q] = q, 0
    ds = 0
    for x, y in edges:
        assert 0 < x < q and 0 < y < q and x != y
        assert f[x] is None and f[y] is None
        f[x], f[y] = y, x
        ds |= diff(x, y, q)
    assert None not in f and ds.bit_count() == q // 2
    return f


def patterned(q):
    return mate_table(q, [(x, q - x) for x in range(1, q // 2 + 1)])


def tr(x, d, q):
    return (x + d) % q if x < q else q


def translate(f, d):
    q = len(f) - 1
    return [tr(f[tr(x, -d, q)], d, q) for x in range(q + 1)]


def components(f, g):
    unseen = set(range(len(f)))
    while unseen:
        component = set()
        x = next(iter(unseen))
        while x in unseen:
            y = f[x]
            unseen.remove(x)
            unseen.remove(y)
            component.update((x, y))
            x = g[y]
        yield component


def labels(f):
    q = len(f) - 1
    return [diff(x, f[x], q) if 0 < x < q else 0 for x in range(q + 1)]


def required(f):
    """Each old proper component must contain an altered edge."""
    q = len(f) - 1
    label = labels(f)
    ans = set()
    for d in range(1, q // 2 + 1):
        for cc in components(f, translate(f, d)):
            if len(cc) == q + 1:
                continue
            mask = 0
            for x in cc:
                mask |= label[x] | label[tr(x, -d, q)]
            ans.add(mask)
    return ans


def light_info(q, p, support):
    """Return the light endpoint mask, zero-class occupancy, light count."""
    assert q % p == 0
    counts = Counter(norm(a, p) for a in range(1, q // 2 + 1)
                     if diff(a, q - a, q) & support)
    light = sum(1 << x for x in range(1, q)
                if x % p and counts[norm(x, p)] == 1 and diff(x, q - x, q) & support)
    return light, counts[0], light.bit_count() // 2


def profile_counts(q, p, k):
    """Exact number of labelled supports before/after the capacity inequality."""
    h, b = q // p, (p + 1) // 2
    ways = Counter({(0, 0, 0): 1})
    for _ in range(b - 1):
        nxt = Counter()
        for (m, singles, even), count in ways.items():
            for j in range(1, min(h, k - m) + 1):
                nxt[m + j, singles + (j == 1), even + (j % 2 == 0)] += count * comb(h, j)
        ways = nxt
    old = new = rank = 0
    for (m, singles, even), count in ways.items():
        a = k - m
        if not 1 <= a <= h // 2:
            continue
        old += count * comb(h // 2, a)
        if k >= singles + a + b - 1:
            new += count * comb(h // 2, a)
            lower = p - 1 - even + ((a + 1) // 2 if h == 5 else 0)
            if k >= lower:
                rank += count * comb(h // 2, a)
    return old, new, rank


def kernel(columns):
    """Dependencies of a list of binary columns, in a triangular basis."""
    pivots = {}
    for i, v in enumerate(columns):
        z = 1 << i
        while v:
            j = v.bit_length() - 1
            if j not in pivots:
                pivots[j] = v, z
                break
            row, src = pivots[j]
            v ^= row
            z ^= src
        else:
            yield z


def add_columns(columns, mask):
    out = 0
    while mask:
        out ^= columns[(mask & -mask).bit_length() - 1]
        mask &= mask - 1
    return out


def rank_components(f, d):
    """Number of alternating cycles obtained without tracing their edges.

    The word traverses the zero coset first. Opposite nonzero cosets are
    adjacent, the second in negative-reversed order of the first. Thus
    all surviving patterned chords are mutually noncrossing.
    """
    q = len(f) - 1
    p = gcd(q, d)
    h = q // p
    word = [j * d % q for j in range(1, h)]
    for r in range(1, p // 2 + 1):
        part = [(r + j * d) % q for j in range(h)]
        word.extend(part)
        word.extend(q - x for x in reversed(part))
    assert sorted(word) == list(range(1, q))
    label = labels(f)
    n = q // 2
    a, b = [0] * n, [0] * n
    active = old = 0
    for x in word:
        bit = label[x]
        i = bit.bit_length() - 1
        # Difference of active sets immediately before the two endpoints
        # counts exactly the interlacing chords, plus the chord itself.
        a[i] ^= active
        active ^= bit
        if x % p:
            b[i] ^= 1 << (x % p - 1)
        if f[x] == q - x:
            old |= bit
    assert active == 0
    assert all(a[i] & old == 1 << i for i in range(n) if old >> i & 1)
    u = list(kernel(b))
    rank_b = n - len(u)
    compressed = []
    for z in u:
        az = add_columns(a, z)
        compressed.append(sum(((az & v).bit_count() & 1) << j for j, v in enumerate(u)))
    return p - rank_b + len(list(kernel(compressed)))


def check_formula(f):
    q = len(f) - 1
    for d in range(1, q // 2 + 1):
        expected = sum(1 for _ in components(f, translate(f, d)))
        assert rank_components(f, d) == expected, (q, d, f)


def equality_examples():
    """Show that both extremal overlap profiles are feasible as starters."""
    data = json.loads((ROOT / "results/k66_orbit16.json").read_text())
    parent = {tuple(e) for e in data["starter"]}
    for removed, inserted in [
        ([(1, 24), (11, 32), (45, 55), (23, 37), (13, 52)],
         [(1, 52), (11, 37), (13, 23), (24, 45), (32, 55)]),
        ([(1, 24), (41, 49), (15, 40), (9, 62), (13, 52), (26, 39)],
         [(1, 9), (15, 41), (24, 49), (39, 62), (40, 52), (13, 26)]),
    ]:
        s = (parent - set(removed)) | set(inserted)
        f = mate_table(65, s)
        us = {tuple(sorted((16*x % 65, 16*y % 65))) for x, y in s}
        assert len(s & us) == 23 and len(parent - s) == len(removed)
        check_formula(f)
        good = sum(len(next(components(f, translate(f, d)))) == 66 for d in range(1, 33))
        print("overlap", len(s & us), "trade", len(removed), "good shifts", good)


# Independent checks for the 23-overlap boundary. No large search.
UNITS = tuple(x for x in range(1, 65) if gcd(x, 65) == 1)
V = tuple(x for x in range(1, 65) if x % 13 and x == min(x, x*16 % 65, x*61 % 65))


def vr(x):
    return min(x, x*16 % 65, x*61 % 65)


def fixed_transversals():
    """Count eight occupied three-point orbits, optionally with one marked phase each."""
    raw, marked = Counter(), Counter()
    for u in UNITS:
        unseen = set(V)
        a, b = [1] + [0]*8, [1] + [0]*8
        while unseen:
            first = min(unseen)
            x, n = first, 0
            while True:
                unseen.remove(vr(x))
                x = u*x % 65
                n += 1
                if vr(x) == first:
                    break
            for j in range(8, n - 1, -1):
                a[j] += a[j-n]
                if x == first:
                    b[j] += 3*b[j-n]
        raw[a[8]] += 1
        marked[b[8]] += 1
    for name, counts in (("V", raw), ("X", marked)):
        total = sum(x*n for x, n in counts.items())
        assert total % 48 == 0
        print(name, "orbits", total//48, "fixed histogram", dict(sorted(counts.items())))


def pairings(ids):
    if not ids:
        yield ()
    else:
        x = ids[0]
        for j in range(1, len(ids)):
            for rest in pairings(ids[1:j] + ids[j+1:]):
                yield ((x, ids[j]),) + rest


def boundary_sample(samples=4096):
    """Sample labelled X uniformly. Count successful joins, before any cycle pruning."""
    old = list(pairings(tuple(range(8))))
    fixed = {d: [] for d in (13, 26)}
    for a, b in combinations((13, 26, 39, 52), 2):
        remaining = sorted({13, 26, 39, 52} - {a, b})
        fixed[39 - norm(a - b, 65)].append((*remaining, a+b == 65))
    # A valid code for four edges has four distinct exact and orbit bits.
    masks = [0]*65
    for d in range(1, 65):
        if d % 13:
            masks[d] = (1 << norm(d, 65)) | (1 << (32 + min(vr(d), vr(65 - d))))
    stats = Counter()
    rng = Random(23065)
    for _ in range(samples):
        x = [v*rng.choice((1, 16, 61)) % 65 for v in rng.sample(V, 8)]
        if len(set(a % 13 for a in x)) == 8:
            continue
        stats["eligible_X"] += 1
        edge = {(i, j): masks[abs(x[i]-x[j])] for i, j in combinations(range(8), 2)}
        index = defaultdict(list)
        for a, b, c, d in old:
            code = edge[a] | edge[b] | edge[c] | edge[d]
            if code.bit_count() == 8:
                index[code].append((a, b, c, d))
        stats["old_matchings"] += sum(map(len, index.values()))
        hits = 0
        for (i, j), bit in edge.items():
            if bit:
                continue
            z = set(range(8)) - {i, j}
            for r, s in permutations(sorted(z), 2):
                a, b, c, d = sorted(z - {r, s})
                for u, v, symmetric in fixed[norm(x[i] - x[j], 65)]:
                    pre = masks[abs(x[r]-u)] | masks[abs(x[s]-v)]
                    for e, f in (((a,b), (c,d)), ((a,c), (b,d)), ((a,d), (b,c))):
                        code = pre | edge[e] | edge[f]
                        for matching in index.get(code, ()):
                            if e not in matching and f not in matching:
                                stats["trade5" if symmetric else "trade6"] += 1
                                hits += 1
        stats["X_with_join"] += int(hits > 0)
    print("uniform labelled X sample", samples, dict(stats))


def minimal(masks):
    out = []
    for v in sorted(masks, key=lambda m: (m.bit_count(), m)):
        if not any((u & v) == u for u in out):
            out.append(v)
    return tuple(out)


def route_filters(f):
    """For each possible replacement, precompute three families of cuts.

    odd11 uses just one copy of the new edge, truncated at 11 old edges.
    odd uses one copy and a proper path of arbitrary length. even uses both
    copies joined by two paths of even length, possibly zero.
    """
    q = len(f) - 1
    label = labels(f)
    rows = {(x, y): label[x] | label[y] | diff(x, y, q)
            for x, y in combinations(range(1, q), 2) if f[x] != y}
    odd11, odd, both = (defaultdict(set) for _ in range(3))
    for d in range(1, q):
        g = translate(f, d)
        paths = {}
        for x in range(1, q):
            v, m = x, 0
            for step in range(0, q - 1, 2):
                u = tr(v, -d, q)
                if 0 < u < q and not (m & (label[x] | label[u])):
                    paths[x, u] = (step, m)
                m |= label[u]
                v = g[v]
                pair = (x, v)
                if pair in rows and not (m & rows[pair]):
                    odd[pair].add(m)
                    if step + 1 <= 11:
                        odd11[pair].add(m)
                m |= label[v]
                v = f[v]
                if v == x:
                    break
        if d > q // 2:
            continue
        for (x, y), req in rows.items():
            for a, b in ((x, y), (y, x)):
                if (x, a) not in paths or (y, b) not in paths:
                    continue
                l, m = paths[x, a]
                r, n = paths[y, b]
                if l + r + 2 < q + 1 and not (req & (m | n)):
                    both[x, y].add(m | n)
    return {e: (v, minimal(odd11[e]), minimal(odd[e]), minimal(both[e]))
            for e, v in rows.items()}


def perfect(f):
    q = len(f) - 1
    return all(len(next(components(f, translate(f, d)))) == len(f)
               for d in range(1, q // 2 + 1))


def all_starters(q):
    def rec(vertices, ds, es):
        if not vertices:
            yield mate_table(q, es)
            return
        x = min(vertices)
        for y in vertices:
            if y == x:
                continue
            d = diff(x, y, q)
            if not ds & d:
                yield from rec(vertices - {x, y}, ds | d, es + [(x, y)])
    yield from rec(set(range(1, q)), 0, [])


def small_regression():
    for q in (7, 9, 11, 13, 15, 17):
        fs = list(all_starters(q))
        for f in fs:
            check_formula(f)
        n = 0
        for seed in (patterned(q), fs[len(fs) // 2]):
            rows = route_filters(seed)
            for f in fs:
                if not perfect(f):
                    continue
                n += 1
                changed = [(x, f[x]) for x in range(1, q) if x < f[x] and f[x] != seed[x]]
                support = sum(diff(x, y, q) for x, y in changed)
                for e in changed:
                    req, _, odd, both = rows[e]
                    assert req & support == req
                    assert all(mask & support for mask in (*odd, *both)), (q, e, support)
        print(f"q={q} starters={len(fs)} P1F={n//2} two seed checks passed")


def compare(seed, name, k=13, samples=256):
    q = len(seed) - 1
    check_formula(seed)
    required_masks = required(seed)
    rows = route_filters(seed)
    rng = Random(21314)
    stats = Counter()
    while stats["supports"] < samples:
        support = sum(1 << i for i in rng.sample(range(q // 2), k))
        if not all(support & m for m in required_masks):
            continue
        stats["supports"] += 1
        if name == "pattern":
            light = [light_info(q, p, support)[0] for p in (5, 13)]
        for (x, y), (req, odd11, odd, both) in rows.items():
            if support & req != req:
                continue
            stats["eligible"] += 1
            if any(not support & m for m in odd11):
                continue
            stats["after_odd11"] += 1
            via_both = any(not support & m for m in both)
            if name == "pattern":
                simple = any((v >> x) & (v >> y) & 1 for v in light)
                assert not simple or via_both
                stats["light_cuts"] += int(simple)
            if not via_both:
                stats["after_odd11_and_both"] += 1
            if any(not support & m for m in odd):
                continue
            stats["after_all_odd"] += 1
            if not via_both:
                stats["after_all"] += 1
    print(name, k, dict(stats))


if __name__ == "__main__":
    small_regression()
    equality_examples()
    fixed_transversals()
    boundary_sample()
    for k in range(7, 16):
        print("k", k, "p=13", profile_counts(65, 13, k), "p=5", profile_counts(65, 5, k))
    compare(patterned(65), "pattern")
    for name in ("k66_orbit16", "k66_translation28"):
        data = json.loads((ROOT / "results" / (name + ".json")).read_text())
        compare(mate_table(65, data["starter"]), name)
