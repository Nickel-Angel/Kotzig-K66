"""End-to-end verification of the K66 result with Python's standard library."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT/"lean"))
sys.path.insert(0, str(ROOT/"search"))
import audit_solution
import direct
import k34_rebuild
import verify_k66


def need(condition, msg):
    if not condition:
        raise ValueError(msg)


def read(path):
    return json.loads((ROOT/path).read_text(encoding="utf-8-sig"))


def orbit_partition(spec):
    mul = lambda x, y: direct.multiply(spec["family"], x, y)
    inv = [next(y for y in range(32) if mul(x, y) == 0) for x in range(32)]
    classes = {(layer, min(d, inv[d])) for layer in (0, 1)
               for d in range(1, 32) if d != 16}
    classes |= {(2, d) for d in range(32)}
    classes |= {(p, layer) for p in (64, 65) for layer in (0, 1)}
    need(len(classes) == 66, "orbit count")
    for row in spec["bases"]:
        for i, j in row:
            i, j = sorted((i, j))
            if j >= 64:
                key = (j, i//32)
            else:
                d = mul(inv[i%32], j%32)
                key = (i//32, min(d, inv[d])) if i//32 == j//32 else (2, d)
            need(key in classes, "duplicate or forbidden orbit")
            classes.remove(key)
    need(not classes, "missing orbit")


def profile_certificate(mate, colour):
    """A small independent upper bound on the automorphism group."""
    def profile(x, y):
        counts = Counter(colour[f[x]][f[y]] for f in mate)
        hist = Counter(counts.values())
        need(max(hist) <= 5, "unexpected train indegree")
        return tuple(hist[k] for k in range(1, 6))

    types = []
    for x in range(66):
        row = {y: profile(x, y) for y in range(66) if y != x}
        frequencies = Counter(row.values())
        types.append(len(frequencies))
        if x == 0:
            special = {y: code for y, code in row.items() if frequencies[code] == 1}
    need(types == [31]*64+[3]*2, "vertex signatures")
    need(special == {32:(34,2,9,0,0), 48:(33,4,8,0,0), 64:(35,10,2,1,0)},
         "edge signatures")
    # Fixing 0 fixes these three neighbours. In a P1F, fixing three
    # distinct vertices fixes the entire Hamilton cycle of two colours.
    # Conversely, left translations and the sheet interchange act regularly
    # on 0..63. Check their 64 permutations directly as a lower bound.
    factors = {tuple(row) for row in mate}
    actions = set()
    for t in range(32):
        for flip in (0, 1):
            p = tuple(32*(x//32 ^ flip)+direct.multiply("Q32xC2",t,x%32)
                      if x<64 else x^flip for x in range(66))
            need(sorted(p)==list(range(66)), "bad action")
            for f in mate:
                image = [None]*66
                for x,y in enumerate(f):
                    image[p[x]]=p[y]
                need(tuple(image) in factors, "generator does not preserve factors")
            actions.add(p)
    need(len({p[0] for p in actions}) == 64, "regular orbit")
    return {"profiles_at_finite_point":31,"profiles_at_pole":3,
            "unique_neighbours_of_0":special,"automorphisms":len(actions)}


def main():
    spec = read("results/k66_solution.compact.json")
    orbit_partition(spec)
    table = read("results/k66_solution.json")
    report = read("results/k66_solution.report.json")
    expanded = direct.develop(spec)
    need(table["factors"] == expanded["factors"], "base-row expansion")
    small = k34_rebuild.build([k34_rebuild.U,k34_rebuild.V])
    k34_rebuild.verify(small)
    need(small==table["factors"], "quotient lift")
    print("Two base rows and two K34 quotient rows reproduce the same 65 factors.")
    raw = direct.check(expanded)
    need(raw["perfect"] and raw["pair_count"]==2080, "explicit cycle check")
    independent = verify_k66.verify(table,66)
    need(independent["perfect"] and independent["edge_count"]==2145, "full verifier")
    need(json.loads(json.dumps(independent))==report, "stored report differs")
    print("PASS 65 perfect matchings, 2145 distinct edges, 2080 single 66-cycles.")
    print("Aut certificate",json.dumps(profile_certificate(*verify_k66.build_tables(table,66))))
    print("Train fingerprint", independent["train"]["canonical_sha256"])
    trace = ROOT/"results/k66_cycles.jsonl"
    if trace.is_file():
        with trace.open(encoding="utf-8") as f:
            for i,j in combinations(range(65),2):
                a,b,tours=json.loads(next(f))
                need((i,j)==(a,b) and len(tours)==1,"cycle index")
                tour=tours[0]
                need(sorted(tour)==list(range(66)),"nonspanning tour")
                for k,x in enumerate(tour):
                    y=tour[(k+1)%66]
                    need(sorted((x,y)) in small[(i,j)[k%2]],"tour edge")
            need(not f.read().strip(),"extra traces")
        print("PASS all 2080 saved tours checked edge by edge.")
    print("Lean data checked independently over F17",json.dumps(audit_solution.audit()))


if __name__=="__main__":
    main()
