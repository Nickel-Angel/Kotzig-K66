"""Standalone reconstruction of C32 x C2 or Q32 x C2 from just two rows.
Uses only Python's standard library. No search code or precomputed cycle scores.
"""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path


def multiply(family, x, y):
    if family == "C32xC2":
        return (x+y) % 32
    if family != "Q32xC2":
        raise ValueError(f"unrecognized group: {family}")
    # a^i b^j encoded by (i mod 8) + 8j + 16 floor(i/8).
    i, j = x % 8 + 8*(x//16), x//8 % 2
    u, v = y % 8 + 8*(y//16), y//8 % 2
    e = (i + (-u if j else u) + 8*j*v) % 16
    return e % 8 + 8*(j ^ v) + 16*(e//8)


def norm(row):
    return sorted([min(a,b),max(a,b)] for a,b in row)


def develop(spec):
    family = spec["family"]
    P, Q = spec["bases"]
    rows = []
    for base in (P, Q):
        for g in range(32):
            def tr(x):
                if type(x) is not int or not 0 <= x < 66:
                    raise ValueError("invalid endpoint")
                if x >= 64:
                    return x
                return 32*(x//32) + multiply(family, g, x%32)
            rows.append(norm((tr(x),tr(y)) for x,y in base))
    rows.append(norm([(64,65)]+[(x,x+16) for x in (*range(16),*range(32,48))]))
    for k in range(64):
        def flip(x):
            return x ^ (1 if x >= 64 else 32)
        image = norm((flip(x),flip(y)) for x,y in rows[k])
        if image != rows[k if k<32 else k^16]:
            raise ValueError("failed extra involution check")
    return {"order":66, "family":family, "factors":rows}


def cycles(f, g):
    rest=set(range(66))
    answer=[]
    while rest:
        start=x=min(rest)
        orbit=[]
        while True:
            rest.remove(x)
            orbit.append(x)
            x=(f if len(orbit)%2 else g)[x]
            if x==start:
                break
        if len(orbit)%2 or len(orbit)<4:
            raise ValueError("expected alternating even cycle")
        answer.append(orbit)
    return answer


def check(data, save_cycles=None):
    rows=data["factors"]
    if len(rows)!=65:
        raise ValueError("need 65 factors")
    mates=[]
    unused=set(combinations(range(66),2))
    for row in rows:
        if len(row)!=33:
            raise ValueError("need 33 edges")
        m={}
        for x,y in row:
            if x in m or y in m or (min(x,y),max(x,y)) not in unused:
                raise ValueError("repeated or invalid endpoint/edge")
            unused.remove((min(x,y),max(x,y)))
            m[x]=y
            m[y]=x
        mates.append(m)
    if unused:
        raise ValueError("uncovered edge")
    counts=Counter()
    reps=[]
    for i,j in combinations(range(65),2):
        c=cycles(mates[i],mates[j])
        sizes=tuple(sorted(map(len,c)))
        counts[sizes]+=1
        if i==0 and 32<=j<48:
            reps.append([j-32,list(sizes)])
        if save_cycles is not None:
            save_cycles.write(json.dumps([i,j,c],separators=(',',':'))+"\n")
    if counts[(66,)]!=1056+64*sum(s==[66] for _,s in reps):
        raise ValueError("score inconsistent with two-row structure")
    return {"order":66,"edge_count":2145,"factor_count":65,"pair_count":sum(counts.values()),
            "hamiltonian_pairs":counts[(66,)],"perfect":counts[(66,)]==2080,
            "cycle_types":[[list(k),v] for k,v in sorted(counts.items())],"cross_reps":reps}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input",type=Path,help="explicit factorization or compact specification")
    ap.add_argument("--compact",type=Path)
    ap.add_argument("--expand",type=Path)
    ap.add_argument("--cycles",type=Path,help="all ordered cycle traces as JSON lines")
    args=ap.parse_args()
    raw=json.loads(args.input.read_text(encoding="utf-8-sig"))
    if raw["order"]!=66:
        raise ValueError("wrong order")
    spec={"order":66,"family":raw["family"]}
    spec["bases"]=raw["bases"] if "bases" in raw else [raw["factors"][0],raw["factors"][32]]
    data=develop(spec)
    if "factors" in raw and data["factors"]!=list(map(norm,raw["factors"])):
        raise ValueError("two bases do not generate the supplied table")
    if args.cycles:
        with args.cycles.open("w",encoding="utf-8") as out:
            report=check(data,out)
    else:
        report=check(data)
    if args.compact:
        args.compact.write_text(json.dumps(spec,separators=(',',':'))+"\n")
    if args.expand:
        args.expand.write_text(json.dumps(data,separators=(',',':'))+"\n")
    print(json.dumps(report,separators=(',',':')))
    return 0 if report["perfect"] else 1


if __name__=="__main__":
    raise SystemExit(main())
