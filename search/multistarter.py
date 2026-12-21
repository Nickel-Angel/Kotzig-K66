"""Restricted H-invariant K66 multi-starters. Only Python's standard library."""

from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse
from base64 import b64decode, b64encode
import hashlib
import json
import sys
from time import process_time, time
import zlib

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from verify_k66 import verify


def spec(seed, m):
    """Orient a difference consistently in the quotient, including loop labels."""
    raw = json.loads((ROOT / f"results/k66_{seed}.json").read_text())
    labels = {}
    for x, y in raw["starter"]:
        d = min((x-y) % 65, (y-x) % 65)
        if d % m > m // 2:
            d = 65 - d
        labels[d] = x if (y-x) % 65 == d else y
    assert len(labels) == 32
    return zip(*sorted(labels.items()))


def mate(starts, diffs):
    row = [0] * 65
    for x, d in zip(starts, diffs):
        y = (x+d) % 65
        assert x and y and not row[x] and not row[y]
        row[x], row[y] = y, x
    return bytes(row * 2)


def ham(a, b, d):
    """Compare A against B+d, starting at infinity, then 0. Never call for d=0."""
    x = 0
    for _ in range(32):
        y = b[x+65-d]
        if not y:
            return False
        x = a[y+d]
    return x == d


def all_factors(word):
    m = len(word)
    rows = []
    for t in range(65):
        a = word[t % m]
        rows.append([[t, 65]] + [[(x+t) % 65, (a[x]+t) % 65]
                                 for x in range(1, 65) if x < a[x]])
    return {"order": 66, "factors": rows}


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def lifts(residues, diffs, m, tick=None):
    """Exact cover of 64 vertices and all 32 oriented difference labels."""
    columns = [0] * 96
    rows, choices = [], []
    for i, (r, d) in enumerate(zip(residues, diffs)):
        for x in range(r, 65, m):
            y = (x+d) % 65
            if not x or not y:
                continue
            row = (1 << (x-1)) | (1 << (y-1)) | (1 << (64+i))
            for col in bits(row):
                columns[col] |= 1 << len(rows)
            rows.append(row)
            choices.append((i, x))
    clear = []
    for row in rows:
        a, b, c = bits(row)
        clear.append(~(columns[a] | columns[b] | columns[c]))
    start = [0] * 32
    pool = []
    leaves = nodes = 0

    def visit(pending, available):
        nonlocal leaves, nodes
        nodes += 1
        if tick and nodes % 8192 == 0:
            tick()
        if not pending:
            leaves += 1
            a = mate(start, diffs)
            if all(ham(a, a, d) for d in range(m, 33, m)):
                pool.append(a)
            return
        best = 999
        for col in bits(pending):
            options = columns[col] & available
            n = options.bit_count()
            if n < best:
                best, selected = n, options
                if n <= 1:
                    break
        for r in bits(selected):
            i, x = choices[r]
            start[i] = x
            visit(pending ^ rows[r], available & clear[r])

    visit((1 << 96)-1, (1 << len(rows))-1)
    return pool, dict(nodes=nodes, full=leaves, self_ok=len(pool))


def templates(diffs, original, m):
    """List all quotient assignments changing at most two projected starts."""
    out = [original]
    swaps = []
    # At a fixed label the endpoint pair determines its start since m is odd.
    for i, j in combinations(range(32), 2):
        a, b = original[i], original[j]
        u, v = diffs[i] % m, diffs[j] % m
        goal = sorted((a, (a+u) % m, b, (b+v) % m))
        for x in set(goal):
            if x == a:
                continue
            for y in set(goal):
                if y == b or sorted((x, (x+u) % m, y, (y+v) % m)) != goal:
                    continue
                assert u == v and (x, y) == (b, a)
                changed = list(original)
                changed[i], changed[j] = x, y
                out.append(tuple(changed))
                swaps.append((i, j, u))
    assert len(set(out)) == len(out)
    return out, swaps


def triples(diffs, original, m):
    """Change exactly three residue starts. Their sum is fixed modulo m."""
    for i, j, k in combinations(range(32), 3):
        u, v, w = (diffs[t] % m for t in (i, j, k))
        a, b, c = original[i], original[j], original[k]
        target = sorted([a, b, c, (a+u) % m, (b+v) % m, (c+w) % m])
        for x in sorted(set(target) - {a}):
            for y in sorted(set(target) - {b}):
                z = (a+b+c-x-y) % m
                if z != c and sorted([x, y, z, (x+u) % m, (y+v) % m, (z+w) % m]) == target:
                    out = list(original)
                    out[i], out[j], out[k] = x, y, z
                    yield tuple(out)


def changed_starts(diffs, original, m, size):
    """Independent enumeration by partitioning the freed quotient endpoints."""
    updated = list(original)
    counts = [0] * m

    def extend(support, depth):
        if depth == size:
            yield tuple(updated)
            return
        i = support[depth]
        for x in range(m):
            if not counts[x] or x == original[i]:
                continue
            counts[x] -= 1
            y = (x+diffs[i]) % m
            if counts[y]:
                counts[y] -= 1
                updated[i] = x
                yield from extend(support, depth+1)
                counts[y] += 1
            counts[x] += 1
        updated[i] = original[i]

    for support in combinations(range(32), size):
        counts = [0] * m
        for i in support:
            counts[original[i]] += 1
            counts[(original[i]+diffs[i]) % m] += 1
        yield from extend(support, 0)


def projection_counts():
    result = {}
    for seed in ("orbit16", "translation28"):
        diffs, starts = spec(seed, 13)
        origin = tuple(x % 13 for x in starts)
        info = {}
        for k in range(5):
            variants = list(changed_starts(diffs, origin, 13, k))
            assert len(variants) == len(set(variants))
            if k == 2:
                assert set(variants) == set(templates(diffs, origin, 13)[0][1:])
            if k == 3:
                assert set(variants) == set(triples(diffs, origin, 13))
            closed = sum(all(x == 0 for x, d in zip(residue, diffs) if d % 13 == 0)
                         for residue in variants)
            info[k] = dict(templates=len(variants), closed=closed, open=len(variants)-closed)
        result[seed] = info
    return result


def projected_cover(variants, alive, m, tick=None):
    """All surviving quotient words, with disjoint developed-edge orbits."""
    columns = [0] * (33*m)
    rows = []
    for t in range(m):
        for j in alive:
            row = [t] + [(i+1)*m+(t+x) % m for i, x in enumerate(variants[j])]
            for c in row:
                columns[c] |= 1 << len(rows)
            rows.append(row)
    masks, clear = [], []
    for row in rows:
        excluded = 0
        for c in row:
            excluded |= columns[c]
        clear.append(~excluded)
        masks.append(sum(1 << c for c in row))
    current, reps = [0]*m, []
    count = nodes = 0

    def visit(pending, available):
        nonlocal count, nodes
        nodes += 1
        if tick and nodes % 4096 == 0:
            tick()
        if not pending:
            count += 1
            if all(current <= current[k:]+current[:k] for k in range(1, m)):
                reps.append(tuple(current))
            return
        best = len(rows)+1
        # For the larger pass, branch only on the m position columns.
        # Every choice covers 33 disjoint slots, so covering m positions
        # without a repeated slot covers all 33m columns automatically.
        for c in bits(pending if not tick else pending & ((1 << m)-1)):
            opt = available & columns[c]
            n = opt.bit_count()
            if n < best:
                best, selected = n, opt
                if n <= 1:
                    break
        for r in bits(selected):
            current[rows[r][0]] = alive[r % len(alive)]
            visit(pending ^ masks[r], available & clear[r])

    visit((1 << len(columns))-1, (1 << len(rows))-1)
    assert count == sum(1 if len(set(w)) == 1 else m for w in reps)
    return reps, dict(nodes=nodes, words=count, representatives=len(reps))


def assignment_words(diffs, original, variants, swaps, m):
    """Exact cover in the quotient, grouped by quotient difference."""
    combined = [(0,) * m]
    stats = []
    for slope in range(m//2 + 1):
        labels = [i for i, d in enumerate(diffs) if d % m == slope]
        ids = [0] + [j for j, (_, _, u) in enumerate(swaps, 1) if u == slope]
        choices = [[(j, sum(1 << (m*k + (variants[j][label]+t) % m)
                             for k, label in enumerate(labels))) for j in ids]
                   for t in range(m)]
        current = [0] * m
        words = []

        def visit(free, used):
            if not free:
                words.append(tuple(current))
                return
            best = 1 + len(ids)
            for t in bits(free):
                valid = [(j, mask) for j, mask in choices[t] if not mask & used]
                if not valid:
                    return
                if len(valid) < best:
                    best, ix, selected = len(valid), t, valid
                    if best == 1:
                        break
            for j, mask in selected:
                current[ix] = j
                visit(free ^ (1 << ix), used | mask)

        visit((1 << m)-1, 0)
        stats.append(dict(slope=slope, options=len(ids), words=len(words),
                          supports=dict(Counter(sum(bool(j) for j in w) for w in words))))
        combined = [tuple(x or y for x, y in zip(w, z)) for w in combined for z in words
                    if not any(x and y for x, y in zip(w, z))]
    assert len(set(combined)) == len(combined)
    for word in combined:
        assert all(len({(variants[j][i]+t) % m for t, j in enumerate(word)}) == m
                   for i in range(len(original)))
    reps = [w for w in combined if all(w <= w[i:]+w[:i] for i in range(1, m))]
    return reps, dict(per_slope=stats, words=len(combined), representatives=len(reps))


def assemble(word, pools, m, next_rows, tick=None):
    """Build consecutive base factors. Every new one must pass all earlier rows."""
    depth_count = [0] * (m+1)
    current = []

    def visit():
        depth = len(current)
        depth_count[depth] += 1
        if tick and depth_count[depth] % 1024 == 0:
            tick()
        if depth == m:
            candidate = all_factors([pools[t][i] for t, i in zip(word, current)])
            assert verify(candidate, invariants=False)["perfect"]
            (ROOT / "results/multistarter_solution.json").write_text(json.dumps(candidate))
            raise RuntimeError("verified P1F found")
        tag = word[depth]
        choices = (next_rows(word[depth-1], current[-1], tag)
                   if depth else range(len(pools[tag])))
        for j in choices:
            b = pools[tag][j]
            if all(ham(pools[word[depth-gap]][current[depth-gap]], b, d)
                   for gap in range(2, depth+1) for d in range(gap, 65, m)):
                current.append(j)
                visit()
                current.pop()

    visit()
    return depth_count


def check_families(words, pools, m, tick=None):
    @lru_cache(maxsize=None)
    def next_rows(first, i, second):
        if tick:
            tick()
        a = pools[first][i]
        return tuple(j for j, b in enumerate(pools[second])
                     if all(ham(a, b, d) for d in range(1, 65, m)))

    tests = []
    for word in words:
        # Rotate to keep the first two domains small (without any reflection).
        seq = min((word[k:]+word[:k] for k in range(m)),
                  key=lambda w: [len(pools[i]) for i in w])
        counts = assemble(seq, pools, m, next_rows, tick)
        tests.append(dict(sequence=seq, prefixes=counts))
    return tests


def order_five(seed, radius):
    m = 13
    diffs, starts = spec(seed, m)
    original = tuple(x % m for x in starts)
    variants, swaps = templates(diffs, original, m)
    if radius == 3:
        variants.extend(triples(diffs, original, m))
    assert len(set(variants)) == len(variants)
    pools, profiles = [], []
    for index, residue in enumerate(variants):
        if all(x == 0 for x, d in zip(residue, diffs) if d % m == 0):
            pool, summary = [], dict(closed=True, nodes=0, full=0, self_ok=0)
        else:
            pool, summary = lifts(residue, diffs, m)
        pools.append(pool)
        profiles.append(dict(index=index, starts=residue, **summary))
        if index == 0 and seed == "translation28":
            assert mate(starts, diffs) in pool
        if index % 20 == 0:
            print("template", index, summary, file=sys.stderr, flush=True)
    assert len(set(row for pool in pools for row in pool)) == sum(map(len, pools))
    alive = [j for j, pool in enumerate(pools) if pool]
    live_words, live_info = projected_cover(variants, alive, m)
    if radius == 2:
        words, info = assignment_words(diffs, original, variants, swaps, m)
        assert sorted(live_words) == sorted(w for w in words if all(pools[j] for j in w))
    else:
        words, info = live_words, None
    print("live", len(alive), live_info, file=sys.stderr, flush=True)
    return dict(seed=seed, m=m, max_projected=radius, diffs=diffs, templates=profiles,
                quotient=info, live_quotient=live_info,
                tests=check_families(words, pools, m))


def local_pool(starts, diffs, m, k):
    """Change at most k actual edges, keeping all projected starts unchanged."""
    owner = [0] * 65
    for i, (x, d) in enumerate(zip(starts, diffs)):
        owner[x] = owner[(x+d) % 65] = 1 << i
    options = []
    for i, (old, d) in enumerate(zip(starts, diffs)):
        alternatives = []
        for t in range(m, 65, m):
            x = (old+t) % 65
            y = (x+d) % 65
            if x and y:
                alternatives.append((x, (1 << x) | (1 << y), owner[x] | owner[y]))
        options.append(alternatives)
    current = list(starts)
    pool, nodes = [], 0
    full, internal = Counter(), Counter()
    begin = process_time()

    def visit(done, required, fixed, used):
        nonlocal nodes
        nodes += 1
        if nodes & 65535 == 0 and process_time() - begin > 240:
            raise TimeoutError("local lift exploration hit its CPU limit")
        if not required:
            # No displaced old pair remains outstanding. All other pairs can
            # stay unchanged, or the next component starts at its least label.
            weight = done.bit_count()
            full[weight] += 1
            a = mate(current, diffs)
            if all(ham(a, a, d) for d in range(m, 33, m)):
                internal[weight] += 1
                pool.append(a)
            if weight + 2 > k:
                return
            for i in bits(((1 << 32)-1) ^ (done | fixed)):
                visit(done, 1 << i, fixed, used)
                fixed |= 1 << i
            return
        bit = required & -required
        i = bit.bit_length()-1
        done |= bit
        for x, mask, owners in options[i]:
            if mask & used or owners & fixed:
                continue
            need = (required | owners) & ~done
            if (done | need).bit_count() > k:
                continue
            current[i] = x
            visit(done, need, fixed, used | mask)
        current[i] = starts[i]

    visit(0, 0, 0, 0)
    assert len(pool) == len(set(pool))
    return pool, dict(nodes=nodes, full=dict(sorted(full.items())),
                      self_ok=dict(sorted(internal.items())))


def order_thirteen(k):
    m = 5
    result = {}
    for seed in ("orbit16", "translation28"):
        diffs, starts = spec(seed, m)
        pool, info = local_pool(starts, diffs, m, k)
        print(seed, info, file=sys.stderr, flush=True)
        tests = check_families([(0,) * m], [pool], m)
        result[seed] = dict(max_changed=k, **info, **tests[0])
    return result


def multiply_template(residue, diffs, u):
    """Image under x -> ux, reversing an edge if its canonical orientation changes."""
    out = [-1] * 32
    for r, d in zip(residue, diffs):
        new_d = (u*d) % 65
        if new_d in diffs:
            out[diffs.index(new_d)] = (u*r) % 13
        else:
            out[diffs.index(65-new_d)] = (u*(r+d)) % 13
    assert -1 not in out
    return tuple(out)


def multiply_row(row, u):
    new = bytearray(65)
    for x in range(65):
        new[(u*x) % 65] = (u*row[x]) % 65
    return bytes(new * 2)


def save(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, separators=(",", ":")), encoding="ascii")
    tmp.replace(path)


def orbit_run(prefix, radius, until):
    """Checkpoint one C3 template or one affine word at a time. No subprocesses."""
    prefix = Path(prefix)
    prefix.parent.mkdir(exist_ok=True, parents=True)
    statefile = Path(f"{prefix}.json")
    diffs, xs = spec("orbit16", 13)
    origin = tuple(x % 13 for x in xs)
    units = (1, 16, 61)
    assert multiply_template(origin, diffs, 16) == origin
    variants = sorted(v for k in range(radius+1)
                      for v in changed_starts(diffs, origin, 13, k)
                      if any(r for r, d in zip(v, diffs) if d % 13 == 0))
    lookup = {v: i for i, v in enumerate(variants)}
    action = {u: [lookup[multiply_template(v, diffs, u)] for v in variants] for u in units}
    reps = {}
    for i in range(len(variants)):
        rep = min(action[u][i] for u in units)
        reps.setdefault(rep, {})[i] = next(u for u in units if action[u][rep] == i)
    fingerprint = hashlib.sha256(json.dumps([diffs, variants]).encode()).hexdigest()
    config = dict(version=1, seed="orbit16", max_projected=radius, sha256=fingerprint,
                  open_templates=len(variants), template_reps=len(reps))
    if statefile.exists():
        state = json.loads(statefile.read_text(encoding="ascii"))
        if state["config"] != config:
            raise ValueError("checkpoint does not match current family")
    else:
        state = dict(config=config, stage="templates", profiles=[], tests=[])
        save(statefile, state)

    def tick():
        if time() >= until:
            raise TimeoutError("deadline reached")

    def store():
        save(statefile, state)

    def poolfile(i):
        return Path(f"{prefix}.row{i:04d}.json")

    try:
        active, images = [], {}
        for index, (rep, orbit) in enumerate(reps.items()):
            tick()
            if index == len(state["profiles"]):
                pool, stats = lifts(variants[rep], diffs, 13, tick)
                packed = zlib.compress(b"".join(row[:65] for row in pool))
                digest = hashlib.sha256(packed).hexdigest()
                save(poolfile(rep), dict(data=b64encode(packed).decode("ascii")))
                state["profiles"].append(dict(rep=rep, starts=variants[rep],
                                              weight=len(orbit), sha256=digest, **stats))
                store()
            item = state["profiles"][index]
            assert item["rep"] == rep and item["weight"] == len(orbit)
            if item["self_ok"]:
                active.extend(orbit)
                for i, u in orbit.items():
                    images[i] = (rep, u, item["sha256"], item["self_ok"])

        if "words" not in state:
            state["stage"] = "projection"
            store()
            rotations, info = projected_cover(variants, sorted(active), 13, tick)
            words = []
            for w in rotations:
                orbit = set()
                for u in units:
                    new = [0]*13
                    for i, tag in enumerate(w):
                        new[(u*i) % 13] = action[u][tag]
                    orbit.update(tuple(new[k:]+new[:k]) for k in range(13))
                if w == min(orbit):
                    words.append(dict(sequence=w, weight=len(orbit)))
            assert sum(w["weight"] for w in words) == info["words"]
            state.update(stage="compatibility", live_quotient=info, words=words)
            store()

        @lru_cache(maxsize=16)
        def pool_for(i):
            rep, u, digest, n = images[i]
            packed = b64decode(json.loads(poolfile(rep).read_text(encoding="ascii"))["data"])
            if hashlib.sha256(packed).hexdigest() != digest:
                raise ValueError(f"damaged template pool {rep}")
            raw = zlib.decompress(packed)
            assert len(raw) == 65*n
            return [multiply_row(raw[k:k+65], u) for k in range(0, len(raw), 65)]

        for item in state["words"][len(state["tests"]):]:
            tick()
            w = item["sequence"]
            pools = {tag: pool_for(tag) for tag in set(w)}
            result, = check_families([w], pools, 13, tick)
            state["tests"].append(result)
            store()
        state["stage"] = "complete"
        store()
    except TimeoutError:
        # All earlier atomic files stand. The interrupted unit will be redone.
        store()
    print(json.dumps(dict(stage=state["stage"], templates=len(state["profiles"]),
                          template_reps=len(reps), tests=len(state["tests"]),
                          word_reps=len(state.get("words", [])))))


def self_test():
    # Independent complete-table and component tests. Include cross-pool pairs
    # whose translated matchings can have repeated edges.
    for seed, score in [("orbit16", 1950), ("translation28", 1820)]:
        for m in (5, 13):
            ds, xs = spec(seed, m)
            a = mate(xs, ds)
            report = verify(all_factors([a]*m), invariants=False)
            assert report["hamiltonian_pairs"] == score
    ds, xs = spec("translation28", 13)
    orig = tuple(x % 13 for x in xs)
    variants, swaps = templates(ds, orig, 13)
    reps, info = assignment_words(ds, orig, variants, swaps, 13)
    others, more = projected_cover(variants, list(range(len(variants))), 13)
    assert sorted(reps) == sorted(others) and info["words"] == more["words"]
    all_rows, stats = lifts(orig, ds, 13)
    nearby, local = local_pool(xs, ds, 13, 10)
    assert set(nearby) == {a for a in all_rows if sum(a[x] != (x+d) % 65
                                                     for x, d in zip(xs, ds)) <= 10}
    for i in range(0, len(all_rows), 13):
        a, b = all_rows[i], all_rows[-i-1]
        for d in range(1, 65):
            adj = [[] for _ in range(66)]
            for row, t in ((a, 0), (b, d)):
                edges = [(65, t)] + [((x+t) % 65, (row[x]+t) % 65)
                                    for x in range(1, 65) if x < row[x]]
                for x, y in edges:
                    adj[x].append(y)
                    adj[y].append(x)
            seen, queue = {65}, [65]
            for v in queue:
                for w in adj[v]:
                    if w not in seen:
                        seen.add(w)
                        queue.append(w)
            assert ham(a, b, d) == (len(seen) == 66)
    print(json.dumps(dict(quotient=more, full=stats, local=local,
                          connectivity=64*len(range(0, len(all_rows), 13)))))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    parser.add_argument("--count-four", action="store_true")
    parser.add_argument("--h", type=int, choices=(5, 13), default=5)
    parser.add_argument("--k", type=int, default=6, choices=range(0, 33))
    parser.add_argument("--projected", type=int, choices=(2, 3, 4), default=2)
    parser.add_argument("--seed", choices=("translation28", "orbit16"), default="translation28")
    parser.add_argument("--orbit-run", metavar="PREFIX", help="checkpointed H of order 5, orbit16 seed")
    parser.add_argument("--until", type=int, help="absolute Unix deadline for --orbit-run")
    args = parser.parse_args()
    if args.test:
        self_test()
        return
    if args.count_four:
        print(json.dumps(projection_counts()))
        return
    if args.orbit_run:
        if args.until is None or args.h != 5 or args.seed != "orbit16" or args.projected < 3:
            parser.error("--orbit-run requires --until, --h 5, --seed orbit16 and --projected 3 or 4")
        orbit_run(args.orbit_run, args.projected, args.until)
        return
    if args.projected == 4 or args.until is not None:
        parser.error("--projected 4 and --until require --orbit-run")
    start = process_time()
    result = order_five(args.seed, args.projected) if args.h == 5 else order_thirteen(args.k)
    print(json.dumps(result, separators=(",", ":")))
    print(f"order {args.h}, CPU seconds {process_time()-start:.2f}", file=sys.stderr)


if __name__ == "__main__":
    main()
