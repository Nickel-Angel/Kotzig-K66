"""Prove that a projected even-starter path has no perfect lift.

For each projected shift we use a symmetric matrix over F2.  A nonzero
kernel vector excludes a whole affine subspace at once.  The certificate
contains only the path and a preorder list of (shift, support) witnesses.
Replay derives the entire partition without calling the search algorithm.
"""
import argparse
import json
from pathlib import Path
from collections import Counter


def indices(x):
    while x:
        bit = x & -x
        yield bit.bit_length()-1
        x ^= bit


def model(path):
    """Return the number of variables, the entry sheets and the (C,t) pairs.

    An affine form uses bit 0 for the constant and bit j+1 for variable j.
    """
    m = len(path)
    if m < 4 or m % 2 or path[0] != 0 or sorted(path) != list(range(m)):
        raise ValueError("need an even projected order >= 4 and a permutation starting at 0")
    count = Counter(min(d, m-d) for d in range(1, m))
    forms = [0]*m
    before = [0]*m
    used = 1
    for a, b in zip(path, path[1:]):
        delta = abs(b-a)
        d = min(delta, m-delta)
        if count[d] == 0:
            raise ValueError("invalid distance multiplicities")
        carry = int(delta > m//2)
        high = int(count[d] == 1 and 2*d != m)
        toggle = 1 << (d-1) if d > 1 else 0
        forms[b] = forms[a] ^ 1 ^ carry ^ high ^ toggle
        before[b] = used
        used |= 1 << b
        count[d] -= 1
    assert not any(count.values())
    mats = {}
    for d in range(1, m//2+1):
        C, t = [], []
        for x in range(m):
            b = before[(x-d) % m]
            rot = ((b << d) | (b >> (m-d))) & ((1 << m)-1)
            C.append(before[x] ^ rot)
            t.append(forms[x] ^ forms[(x-d) % m] ^ int(x < d))
        mats[d] = C, t
    return m//2-1, forms, mats


def evaluate(C, t, assignment, flip):
    bits = 1 | (assignment << 1)
    return [row ^ ((((f & bits).bit_count() ^ flip) & 1) << x)
            for x, (row, f) in enumerate(zip(C, t))]


def kernel(rows):
    """Row dependencies of a symmetric binary matrix, hence kernel vectors."""
    pivots = {}
    for i, row in enumerate(rows):
        z = 1 << i
        while row:
            j = row.bit_length()
            if j not in pivots:
                pivots[j] = row, z
                break
            v, w = pivots[j]
            row ^= v
            z ^= w
        else:
            yield z


def obstruction(C, t, z):
    """Equations forcing either shift d or its complement to have kernel z."""
    if not 0 < z < (1 << len(C)):
        raise ValueError("invalid support")
    Cz = 0
    for i in indices(z):
        Cz ^= C[i]
    if Cz & ~z:
        raise ValueError("obstruction outside the support does not vanish")
    bits = iter(indices(z))
    i = next(bits)
    base = t[i] ^ ((Cz >> i) & 1)
    return tuple(sorted({base ^ t[j] ^ ((Cz >> j) & 1) for j in bits} - {0}))


def split(basis, equations):
    """Return disjoint affine children after subtracting the forbidden flat.

    None denotes a disjoint constraint (it excludes nothing). Empty means
    the entire input space is forbidden. No assignment list is materialized.
    """
    current = list(basis)
    children = []
    for row in equations:
        while row > 1:
            i = row.bit_length()-2
            if current[i]:
                row ^= current[i]
            else:
                current[i] = row ^ 1
                children.append(tuple(current))
                current[i] = row
                break
        if row == 1:
            return None
    return children


def point(basis):
    w = 1
    for i, row in enumerate(basis):
        if (row & w).bit_count() & 1:
            w |= 2 << i
    return w >> 1


def solve(path):
    k, _, mats = model(path)
    stack = [(0,)*k]
    proof, learned = [], {}
    samples = 0
    while stack:
        space = stack.pop()
        best = None

        def consider(d, z, equations):
            nonlocal best
            children = split(space, equations)
            if children is not None and (best is None or len(children) < len(best[0])):
                best = children, d, z

        for eq, (d, z) in learned.items():
            consider(d, z, eq)
            if best is not None and not best[0]:
                break
        if best is None or len(best[0]) > 1:
            p = point(space)
            samples += 1
            for d, (C, t) in mats.items():
                for flip in (0, 1):
                    for z in kernel(evaluate(C, t, p, flip)):
                        eq = obstruction(C, t, z)
                        if len(eq) <= 6:
                            learned.setdefault(eq, (d, z))
                        consider(d, z, eq)
            if all(not any(kernel(evaluate(C, t, p, f)))
                   for C, t in mats.values() for f in (0, 1)):
                return {"path": path, "solution_mask": p, "samples": samples}
        assert best is not None
        children, d, z = best
        proof.append([d, z])
        stack.extend(children)
    return {"path": path, "cuts": proof, "samples": samples}


def replay(cert):
    k, _, mats = model(cert["path"])
    if "solution_mask" in cert:
        p = cert["solution_mask"]
        if not 0 <= p < 1 << k or any(
                any(kernel(evaluate(C, t, p, f))) for C, t in mats.values() for f in (0, 1)):
            raise ValueError("invalid claimed lift")
        return {"solution_mask": p}
    stack = [(0,)*k]
    removed = 0
    ranks = Counter()
    for d, z in cert["cuts"]:
        if not stack or d not in mats:
            raise ValueError("invalid cut sequence")
        b = stack.pop()
        children = split(b, obstruction(*mats[d], z))
        if children is None:
            raise ValueError("empty cut")
        ranks[len(children)] += 1
        removed += 1 << (b.count(0) - len(children))
        stack.extend(children)
    if stack or removed != (1 << k):
        raise ValueError("incomplete cover")
    return {"excluded_lifts": removed, "affine_nodes": len(cert["cuts"]),
            "relative_ranks": dict(sorted(ranks.items()))}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path, help="JSON with path, or an existing proof to replay")
    ap.add_argument("--out", type=Path, help="write an affine partition proof")
    ap.add_argument("--replay", action="store_true")
    args = ap.parse_args()
    obj = json.loads(args.input.read_text(encoding="utf-8-sig"))
    cert = obj if args.replay else solve(obj["path"])
    report = replay(cert)
    if args.out:
        args.out.write_text(json.dumps(cert)+"\n", encoding="utf-8")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
