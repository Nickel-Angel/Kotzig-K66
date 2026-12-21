"""Independent, standard-library verification of complete-graph 1-factorizations.

Read JSON with either "starter" (omit [0,N-1]) or "factors" (all N-1 matchings).
Exit status: 0 P1F, 1 valid 1-factorization with non-Hamiltonian pairs, 2 invalid.
"""

import argparse
from collections import Counter, defaultdict, deque
import hashlib
from itertools import combinations
import json
from pathlib import Path
import sys


def _edge_list(raw, count, lower, upper, label):
    if not isinstance(raw, (list, tuple)) or len(raw) != count:
        raise ValueError(f"{label}: expected {count} edges")
    for k, edge in enumerate(raw):
        if not isinstance(edge, (list, tuple)) or len(edge) != 2:
            raise ValueError(f"{label}[{k}]: expected [u,v]")
        for v in edge:
            if type(v) is not int or not lower <= v < upper:
                raise ValueError(f"{label}[{k}]: expected integer vertices {lower}..{upper-1}")
        if edge[0] == edge[1]:
            raise ValueError(f"{label}[{k}]: self-loop at {edge[0]}")
        yield tuple(edge)


def _read_factors(data, n):
    if type(n) is not int or n < 4 or n % 2:
        raise ValueError("order must be even and at least 4")
    if not isinstance(data, dict) or ("starter" in data) == ("factors" in data):
        raise ValueError("expected exactly one of 'starter' and 'factors'")
    if "order" in data and (type(data["order"]) is not int or data["order"] != n):
        raise ValueError(f"candidate order conflicts with requested order {n}")
    m = n - 1
    if "starter" in data:
        seed = list(_edge_list(data["starter"], n // 2 - 1, 1, m, "starter"))
        for t in range(m):
            yield [(t, m)] + [((u + t) % m, (v + t) % m) for u, v in seed]
    else:
        factors = data["factors"]
        if not isinstance(factors, (list, tuple)) or len(factors) != m:
            raise ValueError(f"expected {m} factors")
        for i, factor in enumerate(factors):
            yield list(_edge_list(factor, n // 2, 0, n, f"factors[{i}]"))


def build_tables(data, order=66):
    """Validate the partition, returning mate[f][v] and color[u][v] (-1 diagonal)."""
    mate = []
    color = None
    for i, factor in enumerate(_read_factors(data, order)):
        if color is None:
            color = [[-1] * order for _ in range(order)]
        row = [-1] * order
        for u, v in factor:
            if row[u] != -1 or row[v] != -1:
                raise ValueError(f"factor {i}: repeated vertex at edge {u},{v}")
            if color[u][v] != -1:
                raise ValueError(f"edge {u},{v} occurs in factors {color[u][v]} and {i}")
            row[u], row[v] = v, u
            color[u][v] = color[v][u] = i
        if -1 in row:
            raise ValueError(f"factor {i}: missing vertex {row.index(-1)}")
        mate.append(row)
    for u, v in combinations(range(order), 2):
        if color[u][v] < 0:
            raise ValueError(f"uncovered edge {u},{v}")
    return mate, color


def cycle_type(a, b):
    """Lengths of all components of two validated, disjoint perfect matchings."""
    seen = [False] * len(a)
    lengths = []
    for start in range(len(a)):
        if seen[start]:
            continue
        v, length = start, 0
        while not seen[v]:
            seen[v] = True
            v = (a if length % 2 == 0 else b)[v]
            length += 1
        if v != start or length < 4 or length % 2:
            raise ValueError("input matchings do not form alternating even cycles")
        lengths.append(length)
    return tuple(sorted(lengths))


def _constraint_stages(mate, color):
    """Generate the same forced assignments and checks for every image of vertex 0."""
    n = len(color)
    known = [0]
    stages = []
    while len(known) < n:
        free = next(v for v in range(n) if v not in known)
        cursor = len(known)
        known.append(free)
        operations = []
        while cursor < len(known):
            v = known[cursor]
            # Each ordered pair of distinct non-root vertices is processed once.
            for u in known[1:cursor]:
                for x, y in ((u, v), (v, u)):
                    z = mate[color[0][x]][y]
                    new = z not in known
                    if new:
                        known.append(z)
                    operations.append((x, y, z, new))
            cursor += 1
        stages.append((free, operations))
    return stages


def automorphisms(mate, color):
    """Yield every vertex permutation preserving the set of factors exactly once."""
    n = len(color)
    stages = _constraint_stages(mate, color)

    def extend(depth, image, used):
        if depth == len(stages):
            yield tuple(image)
            return
        free, operations = stages[depth]
        root_color = color[image[0]]
        for w in range(n):
            if used[w]:
                continue
            p, taken = image.copy(), used.copy()
            p[free], taken[w] = w, True
            for x, y, z, new in operations:
                # The image of factor color(0,x) is forced by the images of 0 and x.
                t = mate[root_color[p[x]]][p[y]]
                if new:
                    if taken[t]:
                        break
                    p[z], taken[t] = t, True
                elif p[z] != t:
                    break
            else:
                yield from extend(depth + 1, p, taken)

    for root in range(n):
        image, used = [-1] * n, [False] * n
        image[0], used[root] = root, True
        yield from extend(0, image, used)


def _group_summary(mate, color, include_elements):
    n = len(color)
    elements = list(automorphisms(mate, color))
    generators = []
    closure = {tuple(range(n))}
    for p in elements:
        if p in closure:
            continue
        generators.append(p)
        queue = deque(closure)
        while queue:
            h = queue.popleft()
            for g in generators:
                product = tuple(g[i] for i in h)
                if product not in closure:
                    closure.add(product)
                    queue.append(product)
    if len(closure) != len(elements) or closure != set(elements):
        raise RuntimeError("automorphism enumeration inconsistent with group closure")
    remaining = set(range(n))
    orbits = []
    while remaining:
        x = min(remaining)
        orbit = {p[x] for p in elements}
        orbits.append(sorted(orbit))
        remaining -= orbit
    result = {"order": len(elements), "generators": generators, "vertex_orbits": orbits}
    if include_elements:
        result["elements"] = elements
    return result


def _least_rotation(word):
    """Lexicographically least cyclic shift, retaining the directed orientation."""
    n = len(word)
    double = word + word
    i, j, k = 0, 1, 0
    while i < n and j < n and k < n:
        a, b = double[i + k], double[j + k]
        if a == b:
            k += 1
            continue
        if a > b:
            i = max(i + k + 1, j + 1)
        else:
            j = max(j + k + 1, i + 1)
        k = 0
    start = min(i, j)
    return tuple(double[start:start + n])


def _hist(values):
    counts = Counter(values)
    return [counts[i] for i in range(max(counts) + 1)]


def _functional_graph(successor, include_certificate):
    """Classify a functional digraph by its cycles of rooted in-trees."""
    size = len(successor)
    indegree = [0] * size
    for w in successor:
        indegree[w] += 1
    profile = _hist(indegree)
    # Peel off all trees. The child lists omit edges on directed cycles.
    peeled = [v for v, d in enumerate(indegree) if d == 0]
    children = [[] for _ in successor]
    height = [0] * size
    for v in peeled:
        w = successor[v]
        children[w].append(v)
        height[w] = max(height[w], height[v] + 1)
        indegree[w] -= 1
        if indegree[w] == 0:
            peeled.append(w)
    distance = [0] * size
    for v in reversed(peeled):
        distance[v] = distance[successor[v]] + 1

    # A type is a sorted multiset of child types. Number by height then by
    # lexicographic order, so these IDs do not depend on the original labels.
    levels = defaultdict(list)
    for v, h in enumerate(height):
        levels[h].append(v)
    tree_types = []
    ids = [-1] * size
    for h in sorted(levels):
        groups = defaultdict(list)
        for v in levels[h]:
            groups[tuple(sorted(ids[c] for c in children[v]))].append(v)
        for signature in sorted(groups):
            for v in groups[signature]:
                ids[v] = len(tree_types)
            tree_types.append(signature)

    cycles = Counter()
    cycle_counts = Counter()
    for v in range(size):
        if indegree[v] == 0:
            continue
        word = []
        while indegree[v]:
            word.append(ids[v])
            indegree[v] = 0
            v = successor[v]
        cycles[_least_rotation(word)] += 1
        cycle_counts[len(word)] += 1
    certificate = [tree_types, sorted(cycles.items())]
    raw = json.dumps(certificate, separators=(",", ":")).encode("ascii")
    result = {
        "vertices": size,
        "indegree": profile,
        "distance_to_cycle": _hist(distance),
        "cycle_counts": sorted(cycle_counts.items()),
        "canonical_sha256": hashlib.sha256(raw).hexdigest(),
    }
    if include_certificate:
        result["certificate"] = certificate
    return result


def train(mate, color, *, include_certificate=False):
    """Dinitz–Wallis train on (unordered vertex pair, factor), including loops."""
    n, m = len(color), len(mate)
    edges = list(combinations(range(n), 2))
    base = [[-1] * n for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        base[u][v] = base[v][u] = i * m
    successor = [base[f[u]][f[v]] + color[u][v] for u, v in edges for f in mate]
    return _functional_graph(successor, include_certificate)


def verify(data, order=66, *, invariants=True, include_elements=False,
           include_train_certificate=False):
    """Return a full report. Raise ValueError for an invalid 1-factorization."""
    mate, color = build_tables(data, order)
    counts = Counter()
    failed = []
    shifts = {}
    for i, j in combinations(range(len(mate)), 2):
        lengths = cycle_type(mate[i], mate[j])
        counts[lengths] += 1
        if "starter" in data:
            d = min(j - i, len(mate) - (j - i))
            if shifts.setdefault(d, lengths) != lengths:
                raise RuntimeError(f"inconsistent cycle type for cyclic shift {d}")
        if lengths != (order,):
            failed.append({"i": i, "j": j, "cycles": lengths})
    report = {
        "order": order,
        "perfect": not failed,
        "factor_count": len(mate),
        "edge_count": sum(c >= 0 for row in color for c in row) // 2,
        "pair_count": sum(counts.values()),
        "hamiltonian_pairs": counts[(order,)],
        "failed_pair_count": len(failed),
        "failed_pairs": failed,
        "cycle_types": [{"cycles": t, "count": k} for t, k in sorted(counts.items())],
    }
    if shifts:
        report["bad_shifts"] = [d for d, t in sorted(shifts.items()) if t != (order,)]
        report["good_shifts"] = len(shifts) - len(report["bad_shifts"])
        report["shift_cycle_types"] = [shifts[d] for d in range(1, len(shifts) + 1)]
    if invariants:
        report["automorphisms"] = _group_summary(mate, color, include_elements)
        report["train"] = train(mate, color, include_certificate=include_train_certificate)
    return report


def _unique_object(pairs):
    data = {}
    for key, value in pairs:
        if key in data:
            raise ValueError(f"duplicate JSON key {key!r}")
        data[key] = value
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", help="JSON file, or - for stdin")
    parser.add_argument("--order", type=int, default=66, help="required graph order (default 66)")
    parser.add_argument("--checks-only", action="store_true", help="skip group and train")
    parser.add_argument("--summary", action="store_true", help="omit list of failed pairs")
    parser.add_argument("--list-automorphisms", action="store_true", help="include every permutation")
    parser.add_argument("--train-certificate", action="store_true", help="include canonical train data")
    args = parser.parse_args()
    if args.checks_only and (args.list_automorphisms or args.train_certificate):
        parser.error("cannot request invariant details with --checks-only")
    try:
        raw = (sys.stdin.buffer.read() if args.candidate == "-"
               else Path(args.candidate).read_bytes())
        candidate = json.loads(raw.decode("utf-8-sig"), object_pairs_hook=_unique_object)
        report = verify(candidate, args.order, invariants=not args.checks_only,
                        include_elements=args.list_automorphisms,
                        include_train_certificate=args.train_certificate)
    except (OSError, ValueError) as exc:
        print(json.dumps({"perfect": False, "error": str(exc)}), file=sys.stderr)
        return 2
    if args.summary:
        del report["failed_pairs"]
    print(json.dumps(report, separators=(",", ":")))
    return 0 if report["perfect"] else 1


if __name__ == "__main__":
    sys.exit(main())
