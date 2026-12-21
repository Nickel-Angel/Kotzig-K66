"""Develop two layers, complete the uncovered bipartite graph, verify the full family."""
import argparse, itertools, json, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import verify_k66 as independent

def mixed(p):
    n = len(p)
    assert n%2 and p[0]==0 and sorted(p)==list(range(n))
    assert all(p[p[x]]==x and p[x]!=x for x in range(1,n))
    return [[[i,i+n]]+[[b+(x+i)%n,b+(y+i)%n]
                         for b in (0,n) for x,y in enumerate(p) if x<y]
            for i in range(n)]

def complete(n, chosen):
    """Repeated augmenting paths in a shrinking regular bipartite graph."""
    available=[set(range(n))-{x} for x in range(n)]
    rows=[]
    def add(row):
        assert sorted(row)==list(range(n))
        for i,x in enumerate(row):
            available[i].remove(x)
        rows.append([[i,x+n] for i,x in enumerate(row)])
    for row in chosen:
        add(row)
    for d in range(1,n):
        if all((i+d)%n in a for i,a in enumerate(available)):
            add([(i+d)%n for i in range(n)])
    while len(rows)<n-1:
        mate=[None]*n
        def visit(x,seen):
            for y in sorted(available[x],key=lambda y: (mate[y] is not None,(y-x)%n)):
                if y not in seen:
                    seen.add(y)
                    if mate[y] is None or visit(mate[y],seen):
                        mate[y]=x
                        return True
            return False
        for x in range(n):
            if not visit(x,set()):
                raise AssertionError("no perfect matching in regular residual graph")
        add([mate.index(x) for x in range(n)])
    return rows

def maximum(report,initial=()):
    """Bitset maximum clique. Each greedy independent colour class contributes at most one."""
    n=report["factor_count"]
    adj=[((1<<n)-1)^(1<<i) for i in range(n)]
    for edge in report["failed_pairs"]:
        i,j=edge['i'],edge['j']
        adj[i]&=~(1<<j)
        adj[j]&=~(1<<i)
    best=list(initial)
    def go(v,clique):
        nonlocal best
        todo=v
        order=[]
        bound=0
        while todo:
            bound+=1
            pool=todo
            while pool:
                b=pool&-pool
                x=b.bit_length()-1
                todo^=b
                pool=(pool^b)&~adj[x]
                order.append((x,bound))
        for x,ub in reversed(order):
            if len(clique)+ub<=len(best):
                return
            w=v&adj[x]
            if not w:
                if len(clique)+1>len(best):
                    best=clique+[x]
            else:
                go(w,clique+[x])
            v^=1<<x
    assert all(adj[x]>>y&1 for x,y in itertools.combinations(best,2))
    go((1<<n)-1,[])
    return sorted(best)

def develop(raw, use_base=False):
    p=raw["base"]
    n=len(p)
    chosen=raw["cross"]
    if use_base:
        chosen=[[(x+d)%n for x in range(n)] for d in (1,2,3)]
    k=n+len(chosen)
    rows=mixed(p)+complete(n,chosen)
    data={"order":2*n,"prefix_size":k,"base":p,"cross":chosen,"factors":rows}
    report=independent.verify(data,order=2*n)
    assert all(edge["j"]>=k for edge in report["failed_pairs"])
    data["maximum_clique"]=maximum(report,range(k))
    return data,report

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--translations",action="store_true")
    args=parser.parse_args()
    data,rep=develop(json.loads(args.input.read_text(encoding="utf-8-sig")),args.translations)
    args.output.write_text(json.dumps(data,separators=(',',':'))+"\n")
    args.output.with_suffix(".report.json").write_text(json.dumps(rep,separators=(',',':'))+"\n")
    print("pairs",rep["hamiltonian_pairs"],"Aut",rep["automorphisms"]["order"],
          "proved by traversal for prefix",data["prefix_size"],"maximum",len(data["maximum_clique"]))

