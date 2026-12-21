"""Fill unused C3 edge orbits, retaining internal Hamilton cycles of each free orbit.
The cross-orbit score is optimized heuristically. A completed edge partition may fail P1F.
"""
import argparse
import json
from pathlib import Path
import random
from voltage import mat
from voltage_audit import check,verify

def shift(row,tau):
    h=[None]*len(row)
    for x,y in enumerate(row): h[tau[x]]=tau[y]
    return h

def ham(a,b):
    x=0
    for _ in range(1,len(a)//2):
        x=b[a[x]]
        if x==0:return False
    return b[a[x]]==0

def to_edges(row):
    return [(x,y) for x,y in enumerate(row) if x<y]

def random_row(adj,tau,rng,budget=2500):
    n=len(adj)
    row=[-1]*n
    free=(1<<n)-1
    # Anchor the least uncovered edge to choose the representative of the orbit.
    def visit(rem):
        nonlocal budget
        budget-=1
        if budget<0:return None
        if not rem:
            second=shift(row,tau)
            if ham(row,second):return row[:],second,shift(second,tau)
            return None
        if rem==free:
            x=0
            moves=adj[0]&-adj[0]
        else:
            best=n+1
            v=rem
            while v:
                i=(v&-v).bit_length()-1
                v&=v-1
                options=adj[i]&rem
                if not options:return None
                if options.bit_count()<best:
                    x=i;best=options.bit_count();moves=options
                    if best==1:break
        choices=[]
        while moves:
            choices.append((moves&-moves).bit_length()-1)
            moves&=moves-1
        rng.shuffle(choices)
        for y in choices:
            row[x],row[y]=y,x
            # The chosen edge removes its entire three-element orbit.
            a,b=x,y
            for _ in range(3):
                adj[a]^=1<<b;adj[b]^=1<<a
                a,b=tau[a],tau[b]
            found=visit(rem^(1<<x)^(1<<y))
            for _ in range(3):
                adj[a]^=1<<b;adj[b]^=1<<a
                a,b=tau[a],tau[b]
            if found:return found
            if budget<0:return None
        return None
    return visit(free)

def fill(data,seed,samples):
    n=data['order']; tau=[3*(x//3)+(x+1)%3 for x in range(n)]
    check(data)
    rng=random.Random(seed)
    fixed=[mat(row,n) for row in data['partial']]
    f=data['fixed_count']
    search_steps=0
    def rec(rows,depth):
        nonlocal search_steps
        if len(rows)==n-1: return rows
        adj=[((1<<n)-1)^(1<<x) for x in range(n)]
        for row in rows:
            for x,y in enumerate(row):adj[x]^=1<<y
        assert all(a.bit_count()==n-1-len(rows) for a in adj)
        candidates=[]
        seen=set()
        for _ in range(1 if len(rows)==n-4 else samples):
            search_steps+=1
            orb=random_row(adj,tau,rng)
            if not orb:continue
            a=orb[0]
            if tuple(a) in seen:continue
            seen.add(tuple(a))
            score=sum(ham(a,b) for b in rows)
            candidates.append((score,orb))
        candidates.sort(key=lambda c:-c[0])
        for score,orb in candidates:
            result=rec(rows+list(orb),depth+1)
            if result is not None:return result
        return None
    result=rec(fixed,0)
    if result is None:raise RuntimeError("budget exhausted without filling")
    out=dict(order=n,fixed_count=f,initial_rows=len(fixed),seed=seed,samples=samples,
             factors=[to_edges(row) for row in result])
    a,_=verify.build_tables(out,n)
    for k in range(f,n-1,3):
        u,v,w=a[k:k+3]
        assert shift(u,tau)==v and shift(v,tau)==w and shift(w,tau)==u
        assert verify.cycle_type(u,v)==verify.cycle_type(u,w)==verify.cycle_type(v,w)==(n,)
    good=sum(verify.cycle_type(x,y)==(n,) for i,x in enumerate(a) for y in a[:i])
    print('order',n,'fixed',f,'prefix',len(fixed),'sample_calls',search_steps,'Hamiltonian pairs',good,'of',(n-1)*(n-2)//2)
    return out

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--seed',type=int,default=6601)
    parser.add_argument('--samples',type=int,default=64)
    a=parser.parse_args()
    result=fill(json.loads(a.input.read_text()),a.seed,a.samples)
    a.output.write_text(json.dumps(result,separators=(',',':'))+'\n',encoding='ascii')

