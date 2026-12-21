"""Projected words for 13 base factors, independent of any computed lift pools."""

import argparse
from collections import defaultdict, Counter
from functools import lru_cache
import hashlib
from itertools import combinations, permutations
import json
from pathlib import Path
import sqlite3
import struct
import subprocess
import sys
from time import time
import zlib

from multistarter import all_factors, changed_starts, ham, projected_cover, spec, save, verify


def catalogue(radius=4, seed="translation28"):
    ds, xs = spec(seed, 13)
    base = tuple(x % 13 for x in xs)
    variants = sorted(v for k in range(radius+1)
                      for v in changed_starts(ds, base, 13, k)
                      if any(x for x, d in zip(v, ds) if d % 13 == 0))
    digest = hashlib.sha256(json.dumps([seed, ds, variants]).encode()).hexdigest()
    twins = defaultdict(list)
    for j, d in enumerate(ds):
        twins[d % 13, base[j]].append(j)
    groups = [g for g in twins.values() if len(g) > 1]
    offsets = [tuple((x-y) % 13 for x, y in zip(v, base)) for v in variants]
    return variants, offsets, groups, digest


def ordered_inputs(offsets, groups):
    pairs = [(a, b) for g in groups for a, b in zip(g, g[1:])]

    def canonical(r):
        r = list(r)
        for g in groups:
            for j, x in zip(g, sorted(r[j] for j in g)):
                r[j] = x
        return tuple(r)

    rep = [canonical(r) for r in offsets]
    weights = Counter(rep)

    def rank(r):
        c = Counter(x for x in r if x)
        return (-max(c.values(), default=0), -sum(c.values()), -weights[r], r)

    roots = sorted(weights, key=rank)
    indices = {r: j for j, r in enumerate(roots)}
    packed = []
    for i, r in enumerate(offsets):
        bad = sum(1 << k for k, (a, b) in enumerate(pairs) if r[a] > r[b])
        same = sum(1 << k for k, (a, b) in enumerate(pairs) if r[a] == r[b])
        packed.append((indices[rep[i]], bad, same, i, r))
    packed.sort()
    return packed, roots, len(pairs)


def normal_positions(pos):
    return min(tuple(sorted((x-y) % 13 for x in pos)) for y in pos)


POSITIONS = {k: [t for t in combinations(range(13), k) if t == normal_positions(t)]
             for k in (3, 4)}
assert (len(POSITIONS[3]), len(POSITIONS[4])) == (22, 55)


class DatabaseBusy(Exception):
    pass


def read_rows(db_path, digest, index, count):
    """Do not hold any database handle or reader lock during search."""
    db = None
    try:
        db = sqlite3.connect(db_path.resolve().as_uri() + "?mode=ro", uri=True, timeout=2.0)
        if db.execute("SELECT id FROM runs").fetchall() != [(digest,)]:
            raise ValueError("unexpected database or projection catalogue")
        return db.execute("SELECT id, starts, pool, summary FROM templates "
                          "WHERE id >= ? AND id < ? ORDER BY id", (index, index+count)).fetchall()
    except sqlite3.OperationalError as exc:
        code = getattr(exc, "sqlite_errorcode", 0) & 255
        if code in (sqlite3.SQLITE_BUSY, sqlite3.SQLITE_LOCKED) or "locked" in str(exc):
            raise DatabaseBusy("SQLite busy. Rerun this command after the writer commits.") from exc
        raise
    finally:
        if db is not None:
            db.close()


def screen(args):
    variants, _, _, digest = catalogue()
    state = dict(version=1, digest=digest, total=len(variants), complete=False, rows=[])
    if args.output.exists():
        state = json.loads(args.output.read_text())
        if state["version"] != 1 or state["digest"] != digest:
            raise ValueError("wrong checkpoint")
    dest = state["rows"]
    state.pop("pause_reason", None)
    started = time()
    first = len(dest)
    with subprocess.Popen([args.engine, "pools", str(args.until)], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as proc:
        try:
            while time() < args.until and len(dest) < min(len(variants), args.limit):
                batch = read_rows(args.database, digest, len(dest), min(32, args.limit-len(dest)))
                if not batch:
                    state["pause_reason"] = "Waiting for more committed template rows."
                    break  # snapshot exhausted, invoke again to pick up later commits
                for i, v, blob, raw in batch:
                    if time() >= args.until:
                        break
                    summary = json.loads(raw)
                    n = summary["self_ok"]
                    data = zlib.decompress(blob)
                    assert len(data) == n*65 and i == len(dest) and bytes(variants[i]) == v
                    proc.stdin.write(struct.pack("<II", i, n) + data)
                    proc.stdin.flush()
                    line = proc.stdout.readline()
                    if not line:
                        if time() < args.until:
                            raise RuntimeError("premature Rust worker exit")
                        break
                    ident, triple, quad, *edges = map(int, line.split())
                    assert ident == i and len(edges) == 6
                    assert edges[0] == summary["prefixes"][2]
                    assert bool(triple & 1) == bool(summary["prefixes"][3])
                    assert bool(quad & 1) == bool(summary["prefixes"][4])
                    dest.append([n, triple, quad, *edges])
                save(args.output, state)
        except DatabaseBusy as exc:
            state["pause_reason"] = str(exc)
        finally:
            proc.stdin.close()
            if proc.wait() != 0:
                raise RuntimeError("Rust worker failed")
    state["complete"] = len(dest) == len(variants)
    if not state["complete"]:
        state.setdefault("pause_reason", "Time or row limit reached. Rerun with a larger limit.")
        print(state["pause_reason"], file=sys.stderr)
    state["sizes"] = dict(screened=len(dest), active=sum(bool(row[0]) for row in dest),
                          triples=sum(bool(row[1]) for row in dest),
                          quads=sum(bool(row[2]) for row in dest),
                          three_shapes=sum(row[1].bit_count() for row in dest),
                          four_shapes=sum(row[2].bit_count() for row in dest))
    save(args.output, state)
    print(json.dumps(dict(**state["sizes"], complete=state["complete"],
                          added=len(dest)-first, elapsed=time()-started)))


def project(args):
    _, offsets, groups, digest = catalogue()
    packed, roots, pairs = ordered_inputs(offsets, groups)
    config = dict(version=1, digest=digest, roots=len(roots), cap=args.max_types)
    if args.min_types > args.max_types:
        raise ValueError("empty range of template counts")
    if args.min_types != 2:
        config["floor"] = args.min_types
    state = dict(config=config, next=0, nodes=0, words=[], complete=False)
    if args.output.exists():
        state = json.loads(args.output.read_text())
        if state["config"] != config:
            raise ValueError("wrong projection checkpoint")
    header = [len(packed), len(roots), pairs, state["next"], len(roots),
              args.until, args.max_types]
    payload = " ".join(map(str, header)) + "\n" + "\n".join(
        " ".join(map(str, [root, bad, same, i, *row])) for root, bad, same, i, row in packed)
    last = time()
    with subprocess.Popen([args.engine], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        proc.stdin.write(payload.encode("ascii"))
        proc.stdin.close()
        for line in proc.stdout:
            root, nodes, count = map(int, line.split())
            assert root == state["next"]
            for _ in range(count):
                w = list(map(int, next(proc.stdout).split()))
                assert len(w) == 13 and 1 < len(set(w)) <= args.max_types
                if len(set(w)) < args.min_types:
                    continue
                assert all(len({(t+offsets[tag][d]) % 13 for t, tag in enumerate(w)}) == 13
                           for d in range(32))
                state["words"].append(w)
            state["next"] += 1
            state["nodes"] += nodes
            if time()-last > 15:
                save(args.output, state)
                last = time()
        if proc.wait() != 0:
            raise RuntimeError("projection engine failed")
    state["complete"] = state["next"] == len(roots)
    state["counts"] = dict(Counter(len(set(w)) for w in state["words"]))
    save(args.output, state)
    print(json.dumps({k: v for k, v in state.items() if k != "words"}))


def admissible(screen_row, positions):
    n, triple, quad, *edges = screen_row
    if not n:
        return False
    for i, j in combinations(positions, 2):
        if not edges[min(j-i, 13-j+i)-1]:
            return False
    for k, mask in ((3, triple), (4, quad)):
        for subset in combinations(positions, k):
            if not (mask >> POSITIONS[k].index(normal_positions(subset))) & 1:
                return False
    return True


def reconstruct(offsets, groups, words, rows, until):
    # Exact permutation consistency, not an assumption that actual pools are symmetric.
    packed, _, _ = ordered_inputs(offsets, groups)
    classes, owner = defaultdict(list), {}
    for tag, _, _, i, _ in packed:
        classes[tag].append(i)
        owner[i] = tag
    actions = [list(permutations(group)) for group in groups]
    initial = [(1 << len(p))-1 for p in actions]

    @lru_cache(maxsize=None)
    def relation(i, j):
        return [sum(1 << k for k, perm in enumerate(perms)
                    if all(offsets[i][x] == offsets[j][y] for x, y in zip(perm, group)))
                for group, perms in zip(groups, actions)]

    @lru_cache(maxsize=100000)
    def alternatives(tag, pos):
        return [j for j in classes[tag] if admissible(rows[j], pos)]

    expanded, survived = set(), 0
    # A four-position witness provides no upper bound below 13. In that
    # case admissible() checks every actual triple and quadruple separately.
    max_mult = 13 if any(row[2] for row in rows) else 3
    for word in words:
        if time() >= until:
            raise TimeoutError("rerun to redo reconstruction")
        locations = defaultdict(list)
        for t, i in enumerate(word):
            locations[i].append(t)
        if any(len(p) > max_mult for p in locations.values()):
            continue
        survived += 1
        options = {}
        for i, pos in locations.items():
            options[i] = alternatives(owner[i], tuple(pos))
        order = sorted(options, key=lambda i: len(options[i]))
        image = {}

        def assign(k, allowed):
            if k == len(order):
                w = tuple(image[i] for i in word)
                expanded.add(min(w[t:]+w[:t] for t in range(13)))
                return
            i = order[k]
            for j in options[i]:
                rest = [x & y for x, y in zip(allowed, relation(i, j))]
                if all(rest):
                    image[i] = j
                    assign(k+1, rest)

        assign(0, initial)
    return sorted(expanded), survived


def mix(args):
    variants, offsets, groups, digest = catalogue()
    projection = json.loads(args.projection.read_text())
    filters = json.loads(args.screen.read_text())
    if not projection["complete"] or not filters["complete"]:
        raise ValueError("both input passes must be complete")
    if filters["digest"] != digest or projection["config"]["digest"] != digest:
        raise ValueError("wrong input family")
    rows = filters["rows"]
    assert len(rows) == len(variants)
    config = dict(version=1, digest=digest, cap=projection["config"]["cap"])
    if "floor" in projection["config"]:
        config["floor"] = projection["config"]["floor"]
    if args.output.exists():
        state = json.loads(args.output.read_text())
        if state["config"] != config:
            raise ValueError("wrong lift checkpoint")
    else:
        words, survived = reconstruct(offsets, groups, projection["words"], rows, args.until)
        state = dict(config=config, compressed=len(projection["words"]), after_multiplicity=survived,
                     words=words, tests=[], complete=False)
        save(args.output, state)

    @lru_cache(maxsize=128)
    def pool(tag):
        (i, v, blob, meta), = read_rows(args.database, digest, tag, 1)
        assert i == tag and v == bytes(variants[tag])
        data = zlib.decompress(blob)
        assert len(data) == 65 * json.loads(meta)["self_ok"] == 65 * rows[tag][0]
        return [data[j:j+65]*2 for j in range(0, len(data), 65)]

    if args.engine:
        seen = set()
        last = time()
        state.pop("pause_reason", None)
        with subprocess.Popen([args.engine, "join"], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as child:
            try:
                for word in state["words"][len(state["tests"]):]:
                    if time() >= args.until:
                        state["pause_reason"] = "Deadline reached"
                        break
                    for tag in word:
                        if tag not in seen:
                            matches = pool(tag)
                            child.stdin.write(struct.pack("<III", 1, tag, len(matches)))
                            child.stdin.write(b"".join(a[:65] for a in matches))
                            seen.add(tag)
                    child.stdin.write(struct.pack("<14I", 2, *word))
                    child.stdin.flush()
                    reply = list(map(int, child.stdout.readline().split()))
                    if len(reply) == 27 and reply[13] == 1:
                        data = all_factors([pool(a)[j] for a, j in zip(word, reply[14:])])
                        assert verify(data, invariants=False)["perfect"]
                        save(args.output.with_suffix(".solution.json"), data)
                        raise RuntimeError("verified solution")
                    if len(reply) != 14 or reply[0] != 1 or reply[13]:
                        raise RuntimeError("unexpected native join result")
                    state["tests"].append(reply)
                    if time()-last >= 20:
                        save(args.output, state)
                        last = time()
            finally:
                child.stdin.write(struct.pack("<I", 0))
                child.stdin.close()
                if child.wait():
                    raise RuntimeError("native join failed")
        state["complete"] = len(state["words"]) == len(state["tests"])
        save(args.output, state)
        print(json.dumps(dict(lifts=len(state["words"]), done=len(state["tests"]), complete=state["complete"])))
        return

    @lru_cache(maxsize=250000)
    def compatible(a, i, b, gap):
        if time() >= args.until:
            raise TimeoutError
        source = pool(a)[i]
        return tuple(j for j, target in enumerate(pool(b))
                     if all(ham(source, target, d) for d in range(gap, 65, 13)))

    state.pop("pause_reason", None)
    last = time()
    try:
        for word in state["words"][len(state["tests"]):]:
            # Any position order is valid if its actual gaps are used.
            order = sorted(range(13), key=lambda t: rows[word[t]][0])
            selected, counts = [0]*13, [0]*14

            def visit(k):
                counts[k] += 1
                if k == 13:
                    data = all_factors([pool(a)[selected[i]] for i, a in enumerate(word)])
                    assert verify(data, invariants=False)["perfect"]
                    save(args.output.with_suffix(".solution.json"), data)
                    raise RuntimeError("verified solution")
                t = order[k]
                if k == 0:
                    domain = range(rows[word[t]][0])
                else:
                    p = order[0]
                    domain = compatible(word[p], selected[p], word[t], (t-p) % 13)
                for j in domain:
                    if all(ham(pool(word[p])[selected[p]], pool(word[t])[j], d)
                           for p in order[1:k] for d in range((t-p) % 13, 65, 13)):
                        selected[t] = j
                        visit(k+1)

            visit(0)
            state["tests"].append(counts)
            if time() - last >= 20:
                save(args.output, state)
                last = time()
        state["complete"] = True
    except TimeoutError:
        state["pause_reason"] = "Deadline reached. Rerun with a later --until."
    except DatabaseBusy as exc:
        state["pause_reason"] = str(exc)
    if not state["complete"]:
        print(state["pause_reason"], file=sys.stderr)
    save(args.output, state)
    print(json.dumps(dict(compressed=state["compressed"], after_multiplicity=state["after_multiplicity"],
                          lifts=len(state["words"]), done=len(state["tests"]), complete=state["complete"])))


def selftest(args):
    # All mixed words at radius two, with no actual-lift filters.
    v, off, groups, _ = catalogue(2)
    packed, roots, pairs = ordered_inputs(off, groups)
    header = [len(packed), len(roots), pairs, 0, len(roots), int(time())+60, 6]
    payload = " ".join(map(str, header)) + "\n" + "\n".join(
        " ".join(map(str, [root, bad, same, i, *row])) for root, bad, same, i, row in packed)
    stream = iter(subprocess.check_output([args.engine], input=payload.encode("ascii")).splitlines())
    words = []
    for line in stream:
        tag, _, count = map(int, line.split())
        words.extend(tuple(map(int, next(stream).split())) for _ in range(count))
    all_allowed = [[1, (1 << 22)-1, (1 << 55)-1, *([1]*6)] for _ in v]
    expanded, _ = reconstruct(off, groups, words, all_allowed, time()+60)
    direct, _ = projected_cover(v, list(range(len(v))), 13)
    assert set(expanded) == {w for w in direct if len(set(w)) > 1}

    # Reproduce the shape masks by direct Python enumeration in one full pool.
    _, _, _, digest = catalogue()
    (i, _, blob, raw), = read_rows(args.database, digest, 0, 1)
    n, data = json.loads(raw)["self_ok"], zlib.decompress(blob)
    payload = struct.pack("<II", i, n) + data
    result = subprocess.check_output([args.engine, "pools", str(int(time())+60)], input=payload)
    ident, triple, quad, *edges = map(int, result.split())
    assert ident == i
    pool = [data[j:j+65]*2 for j in range(0, len(data), 65)]
    graph = [[set() for _ in pool] for _ in range(13)]
    for gap in range(1, 7):
        for j, a in enumerate(pool):
            for k, b in enumerate(pool):
                if all(ham(a, b, x) for x in range(gap, 65, 13)):
                    graph[gap][j].add(k)
                    graph[13-gap][k].add(j)
        assert sum(map(len, graph[gap])) == edges[gap-1]

    def exists(pos, assigned):
        if len(pos) == len(assigned):
            return True
        domain = set(range(n))
        for t, k in enumerate(assigned):
            domain &= graph[pos[len(assigned)]-pos[t]][k]
        return any(exists(pos, assigned+[j]) for j in domain)

    for k, mask in ((3, triple), (4, quad)):
        assert mask == sum(1 << j for j, pos in enumerate(POSITIONS[k]) if exists(pos, []))
    print(json.dumps(dict(compressed=len(words), restored=len(expanded), pool=n,
                          triples=triple.bit_count(), quads=quad.bit_count())))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["screen", "project", "mix", "test"])
    parser.add_argument("--engine", type=Path)
    parser.add_argument("--database", type=Path)
    parser.add_argument("--screen", type=Path)
    parser.add_argument("--projection", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--until", type=int)
    parser.add_argument("--limit", type=int, default=10**9)
    parser.add_argument("--max-types", type=int, choices=range(3, 14), default=5)
    parser.add_argument("--min-types", type=int, choices=range(2, 14), default=2)
    args = parser.parse_args()
    required = {"screen": ["engine", "database"], "project": ["engine"], "test": ["engine", "database"],
                "mix": ["database", "projection", "screen"]}[args.mode]
    if args.mode != "test":
        required += ["output", "until"]
    if not all(getattr(args, k) for k in required):
        parser.error("required options " + ", ".join("--"+k for k in required))
    {"screen": screen, "project": project, "mix": mix, "test": selftest}[args.mode](args)


if __name__ == "__main__":
    main()
