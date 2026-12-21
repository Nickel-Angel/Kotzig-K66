"""Optimize K66 bilayered factorizations with pure rows commuting with T_3.

Each near-matching layer uses the same perfect K34 cyclic starter.  This
solver is separate from the mixed-period partial-clique search in bilayer.rs.
"""
import argparse
import itertools
import json
import math
import re
from collections import Counter
from pathlib import Path


def matches(starter):
    rows = [list(range(33)) for _ in range(33)]
    for i, a in enumerate(rows):
        for x, y in starter:
            x, y = (x + i) % 33, (y + i) % 33
            a[x], a[y] = y, x
        assert all(a[a[x]] == x and (x == i) == (a[x] == x) for x in range(33))
    for x in range(33):
        assert len({a[x] for a in rows}) == 33
    for i, a in enumerate(rows):
        for b in rows[:i]:
            x = i
            for _ in range(32):
                x = b[a[x]]
                assert x != i, "K34 starter is not perfect"
    return rows


def mixed_bad(rows, r):
    p = [(x + r[x % 3]) % 33 for x in range(33)]
    inv = [0] * 33
    for i, x in enumerate(p):
        inv[x] = i
    bad = 0
    for i, s in enumerate(rows[:3]):
        x = i
        for _ in range(16):
            if p[x] == i:
                bad += 1
                break
            x = s[inv[s[p[x]]]]
        else:
            assert p[x] == i
    return bad


def covers(rows, delta, budget=0):
    values = list(range(delta or 3, 33, 3))
    n = len(values)
    options = Counter()
    choices = []
    for ix in itertools.product(range(n), repeat=3):
        r = tuple(values[j] for j in ix)
        cost = mixed_bad(rows, r)
        options[cost] += 1
        if cost > budget:
            continue
        choices.append((r, cost))
    out, cnt = exact(delta, choices, budget)
    return out, dict(options), cnt


def exact(delta, choices, budget):
    n = 10 if delta == 0 else 11
    cols = [[] for _ in range(3*n)]
    for r,cost in choices:
        ix = [(v-(delta or 3))//3 for v in r]
        bits = sum(1 << (n*i+j) for i, j in enumerate(ix))
        for i, j in enumerate(ix):
            cols[n*i+j].append((bits, cost, sum(r) % 11, r))
    out = {}
    hist = [0] * 11
    chosen = []
    cnt = Counter()

    def rec(rem, loss):
        if not rem:
            cnt[loss] += 1
            key = tuple(hist)
            if key not in out or loss < out[key][0]:
                out[key] = loss, tuple(chosen)
            return
        col = (rem & -rem).bit_length()-1
        for bits, cost, s, r in cols[col]:
            if cost + loss <= budget and bits & rem == bits:
                hist[s] += 1
                chosen.append(r)
                rec(rem ^ bits, loss+cost)
                chosen.pop()
                hist[s] -= 1
    rec((1 << (3*n))-1, 0)
    return out, dict(cnt)


def dist(x, y):
    return sum(i*j for i, j in zip(x, y))


def optimize(rows, budget):
    groups = []
    logs = []
    for d in range(3):
        out, options, cnt = covers(rows, d, budget)
        logs.append(dict(delta=d, rows=options, covers=cnt, signatures=len(out)))
        groups.append(out)
    winner = combine(groups)
    assert winner is not None
    return dict(groups=logs, budget=budget, **winner)


def source_starter(path):
    data = json.loads(path.read_text(encoding="utf-8"))
    return data["starter"] if "starter" in data else data["starter34"]


def catalogue(path):
    # Pike & Shalaby's first 61 lines encode order-16 Skolem sequences.
    # Entries numbered 62 onwards in the file are *even* starters.
    records = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if m := re.fullmatch(r"\s*P1F No\.\s*(\d+):\s*([\d ]+)\s*", line):
            i = int(m.group(1))
            if 1 <= i <= 61:
                values = list(map(int, m.group(2).split()))
                assert len(values) == 32
                pairs = [[j for j,v in enumerate(values,1) if v==k] for k in range(1,17)]
                assert all(y-x == k for k,(x,y) in enumerate(pairs,1))
                records[i] = pairs
    assert sorted(records) == list(range(1,62))
    scores = []
    best = None
    for i, starter in sorted(records.items()):
        rows = matches(starter)
        opt = optimize(rows,0)
        scores.append([i,opt["score"],[g["covers"][0] for g in opt["groups"]]])
        if best is None or opt["score"] > best["computation"]["score"]:
            best = dict(order=66,starter34=starter,computation=opt,
                        factors=expand(rows,opt["shifts"]))
    return best, dict(source="https://www.math.mun.ca/~dapike/publications/P1F/skolem/iso.34",
                      scores=scores)


def combine(groups):
    loss = 32
    winner = None
    for x, (c, a) in groups[0].items():
        for y, (d, b) in groups[1].items():
            paid = 11*(c+d)+dist(x,y)
            if paid >= loss:
                continue
            xy = tuple(m+n for m,n in zip(x,y))
            for z, (e, f) in groups[2].items():
                penalty = paid + 11*e + dist(xy,z)
                if penalty < loss:
                    loss = penalty
                    winner = dict(score=1925-loss, reps_failed=c+d+e,
                                  pure_pairs=341-loss+11*(c+d+e),
                                  hist=(x,y,z), shifts=a+b+f)
    return winner


def compatible(a,b,i,j,p,inv):
    x=i
    for _ in range(16):
        if p[x]==j:
            return False
        x=a[inv[b[p[x]]]]
    assert p[x]==j
    return True


def bins(a,b,delta):
    # The missing row lambda has h0=0, h1,h2 arbitrary multiples of 3.
    # Test translated labelings of the second layer without enumerating
    # all 121 diagonal permutations separately for each candidate row.
    found = {(i,j):[] for i in range(0,33,3) for j in range(0,33,3)}
    for r in itertools.product(range(delta,33,3),repeat=3):
        if r[0]==0:
            continue
        p=[(x+r[x%3])%33 for x in range(33)]
        inv=[0]*33
        for x,y in enumerate(p):
            inv[y]=x
        if not compatible(a[0],b[0],0,0,p,inv):
            continue
        ok = [[h for h in range(0,33,3)
               if compatible(a[i],b[i+h],i,i+h,p,inv)] for i in [1,2]]
        for h1,h2 in itertools.product(*ok):
            h=(0,h1,h2)
            # Normalize B by lambda^-1, reducing its omitted row to identity.
            t=tuple((r[x]-h[(x+delta)%3])%33 for x in range(3))
            found[h1,h2].append((t,0))
    return found


def scan(a,starter_b):
    log=[]
    best=None
    for u in range(1,33):
        if math.gcd(u,33)!=1:
            continue
        b=matches([(x*u%33,y*u%33) for x,y in starter_b])
        pools = [bins(a,b,d) for d in range(3)]
        for h in pools[0]:
            groups=[]
            for d,pool in enumerate(pools):
                options=pool[h]
                if len(options)<(10 if d==0 else 11):
                    break
                possible,_=exact(d,options,0)
                if not possible:
                    break
                groups.append(possible)
            if len(groups)<3:
                continue
            ans=combine(groups)
            log.append([u,*h,ans["score"] if ans else None])
            if ans and (best is None or best["score"]<ans["score"]):
                best=dict(u=u,holes=(0,*h),**ans)
    return dict(cases=2420,full_covers=log,best=best)


def expand(rows, shifts, b=None, holes=(0,0,0)):
    if b is None:
        b=rows
    lam=[(x+holes[x%3])%33 for x in range(33)]
    inv=[lam.index(i) for i in range(33)]
    factors = []
    for i, a in enumerate(rows):
        row = [(i, 33+i)]
        for x, y in enumerate(a):
            if x < y:
                row.append((x,y))
        for x,y in enumerate(b[lam[i]]):
            if x<y:
                row.append((inv[x]+33,inv[y]+33))
        factors.append(row)
    factors.extend([(x, 33+(x+r[x%3])%33) for x in range(33)] for r in shifts)
    return factors


def run():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("prefix", type=Path)
    p.add_argument("--budget", type=int, choices=range(3), default=0)
    p.add_argument("--scan-b", type=Path)
    p.add_argument("--skolem", action="store_true", help="read Pike & Shalaby iso.34")
    a = p.parse_args()
    if a.skolem:
        assert not a.scan_b and not a.budget
        best,table=catalogue(a.source)
        for suffix,data in [(".json",best),(".scores.json",table)]:
            Path(str(a.prefix)+suffix).write_text(json.dumps(data,separators=(",",":"))+"\n")
        print(max(table["scores"],key=lambda row:row[1]))
        return
    starter = source_starter(a.source)
    rows = matches(starter)
    if a.scan_b:
        assert a.budget==0
        starter_b=source_starter(a.scan_b)
        answer=scan(rows,starter_b)
        data=dict(starter34=starter, starter34_b=starter_b, computation=answer)
        if best:=answer["best"]:
            u=best["u"]
            b=matches([(x*u%33,y*u%33) for x,y in starter_b])
            data.update(order=66,factors=expand(rows,best["shifts"],b,best["holes"]))
    else:
        answer = optimize(rows, a.budget)
        data = dict(order=66, starter34=starter,
                    computation=answer, factors=expand(rows, answer["shifts"]))
    print(json.dumps(answer))
    Path(str(a.prefix)+".json").write_text(json.dumps(data, separators=(",", ":"))+"\n")


if __name__ == "__main__":
    run()
