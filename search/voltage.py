"""C3 voltage lifts of two-layer P1Fs. No dependencies beyond Python 3.10."""
import argparse
from itertools import combinations, permutations, product
import json
from pathlib import Path
import random

def ga(p):
    """The 2p vertices are two copies of F_p, numbered 0..p-1 and p..2p-1."""
    factors = []
    for c in range(p):
        a = [(c,c+p)] + [((c-i)%p+t,(c+i)%p+t) for t in (0,p) for i in range(1,p//2+1)]
        factors.append(a)
    for d in range(1,p):
        factors.append([(i,(i+d)%p+p) for i in range(p)])
    return [sorted(tuple(sorted(e)) for e in factor) for factor in factors]

def cyclic(p,starter):
    q=2*p-1
    return [sorted(tuple(sorted(((x+t)%q,(y+t)%q))) for x,y in starter)+[(t,q)] for t in range(q)]

def mat(f,m):
    row=[-1]*m
    for x,y in f:
        assert x!=y and row[x]==row[y]==-1
        row[x]=y
        row[y]=x
    assert -1 not in row
    return row

def cycles(a,b):
    x=0
    for i in range(len(a)):
        y=(a if not i%2 else b)[x]
        yield x,y
        x=y
        if x==0:
            assert i+1==len(a)
    assert x==0

class Skeleton:
    def __init__(self,p,remove,starter=None):
        self.p=p
        self.m=m=2*p
        self.F=ga(p) if starter is None else cyclic(p,starter)
        for i in sorted(remove,reverse=True):
            self.F.pop(i)
        self.E=edges=[edge for row in self.F for edge in row]
        assert len(set(edges))==len(edges)
        self.r=[mat(f,m) for f in self.F]
        # Gauge: set the first m-1 edges of the first two-factor tour to zero.
        self.tree={tuple(sorted(e)) for e in list(cycles(*self.r[:2]))[:-1]}
        self.free=free=[e for e in edges if e not in self.tree]
        self.idx={e:i for i,e in enumerate(free)}
        self.A=[]
        for a,b in combinations(self.r,2):
            row=[0]*len(free)
            for x,y in cycles(a,b):
                e=tuple(sorted((x,y)))
                if e in self.idx: row[self.idx[e]]=1 if x<y else 2
            self.A.append(row)
        self.order=list(range(len(self.A)))
        self.U=[row[:] for row in self.A]
        self.pivots=[]
        k=0
        for j in range(len(self.free)):
            i=next((i for i in range(k,len(self.A)) if self.U[i][j]),None)
            if i is None: continue
            self.U[i],self.U[k]=self.U[k],self.U[i]
            self.order[i],self.order[k]=self.order[k],self.order[i]
            # Preserve independent ORIGINAL constraints for selecting nonzero RHS.
            if self.U[k][j]==2: self.U[k]=[(2*x)%3 for x in self.U[k]]
            for i in range(k+1,len(self.A)):
                if self.U[i][j]:
                    a=self.U[i][j]
                    self.U[i]=[(x-a*y)%3 for x,y in zip(self.U[i],self.U[k])]
            self.pivots.append(j)
            k+=1
        self.rank=k
        self.fcols=sorted(set(range(len(free)))-set(self.pivots))
        # Build the inverse of the nonsingular minor, with all other columns appended.
        D=[[self.A[i][j] for j in self.pivots]+[int(i==j) for j in self.order[:k]]
           +[(-self.A[i][j])%3 for j in self.fcols] for i in self.order[:k]]
        for j in range(k):
            t=next(i for i in range(j,k) if D[i][j])
            D[j],D[t]=D[t],D[j]
            if D[j][j]==2: D[j]=[(x*2)%3 for x in D[j]]
            for i in range(k):
                if i!=j and D[i][j]:
                    b=D[i][j]
                    D[i]=[(x-b*y)%3 for x,y in zip(D[i],D[j])]
        self.B=[row[k:] for row in D]

    def solve(self,v):
        assert len(v)==len(self.free)
        w=[0]*len(self.free)
        for i,j in enumerate(self.fcols): w[j]=v[self.rank+i]
        for j,row in zip(self.pivots,self.B):
            w[j]=sum(x*y for x,y in zip(row,v))%3
        for i in self.order[self.rank:]:
            if not sum(x*y for x,y in zip(self.A[i],w))%3:return None
        return w

    def all(self):
        for b in product((1,2),repeat=self.rank):
            for a in product(range(3),repeat=len(self.fcols)):
                v=self.solve(b+a)
                if v is not None:yield v

    def sample(self,rng):
        return self.solve([rng.randrange(1,3) for _ in self.pivots]+[rng.randrange(3) for _ in self.fcols])

    def full(self,w):
        return {**dict.fromkeys(self.tree,0),**dict(zip(self.free,w))}

    def lift(self,w):
        z=self.full(w)
        rows=[[(3*x+h,3*y+(h+z[x,y])%3) for x,y in f for h in range(3)] for f in self.F]
        M=[mat(f,3*self.m) for f in rows]
        assert len(set(e for row in rows for e in row))==sum(map(len,rows))
        for a,b in combinations(M,2):assert len(list(cycles(a,b)))==3*self.m
        return rows

    def quotient_orbits(self):
        assert self.m==6
        F={tuple(row) for row in self.F}
        autos=[]
        for p in permutations(range(self.m)):
            if {tuple(sorted(tuple(sorted((p[x],p[y]))) for x,y in row)) for row in self.F}==F:
                autos.append(p)
        assert len(autos)==120
        pool={tuple(w) for w in self.all()}
        assert len(pool)==1024
        tour=list(cycles(*self.r[:2]))[:-1]
        while pool:
            w=min(pool); orbit=set()
            z=self.full(w)
            for p in autos:
                v={(p[x],p[y]):t for (x,y),t in z.items()}
                v.update({(y,x):(-t)%3 for (x,y),t in list(v.items())})
                a=[0]*6
                for x,y in tour:a[y]=(a[x]-v[x,y])%3
                assert all((v[x,y]+a[y]-a[x])%3==0 for x,y in tour)
                w2=tuple((v[x,y]+a[y]-a[x])%3 for x,y in self.free)
                orbit.update((w2,tuple((-t)%3 for t in w2)))
            assert orbit<=pool
            pool-=orbit
            yield w,len(orbit)

    def bipartite_obstruction(self):
        # Any two fixed rows determine their unique bipartition, up to reversal.
        for a,b in combinations(self.r,2):
            shore={x for x,_ in list(cycles(a,b))[::2]}
            cross=[i for i,f in enumerate(self.F) if all((x in shore)!=(y in shore) for x,y in f)]
            if len(cross)>=4:
                return sorted(shore),cross
        return None

    def data(self,w):
        return dict(order=self.m*3, quotient=self.F,fixed=self.lift(w),
                    variables=len(self.free), rank=self.rank, volts=w)

def to_text(data):
    n=data['order']; f=len(data['fixed'])
    return ' '.join(map(str,[n,f]+[x for row in data['fixed'] for x in mat(row,n)]))

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--p',type=int,choices=[3,5,11],required=True)
    parser.add_argument('--drop',type=int,action='append')
    parser.add_argument('--count',type=int,default=1)
    parser.add_argument('--seed',type=int,default=1)
    parser.add_argument('--out',required=True,type=Path)
    parser.add_argument('--starter',type=Path,help='odd cyclic quotient starter, e.g. the saved K22')
    args=parser.parse_args()
    p=args.p
    drop=args.drop if args.drop is not None else ([] if p==3 else ([p] if p==5 else [0]))
    assert len(set(drop))==len(drop) and all(0<=i<2*p-1 for i in drop)
    starter=json.loads(args.starter.read_text())['starter'] if args.starter else None
    s=Skeleton(p,drop,starter)
    print('order',p*6,'drop',drop,'fixed',len(s.F),'equations',len(s.A),'variables',len(s.free),'rank',s.rank,'nullity',len(s.fcols))
    obstruction=s.bipartite_obstruction()
    if obstruction:
        print('impossible: common shore and crossing rows',obstruction)
        return
    rng=random.Random(args.seed)
    data=[]
    if p==3 and not drop:
        for w,size in s.quotient_orbits():
            data.append(dict(**s.data(w),orbit=size))
        print('orbit sizes',[item['orbit'] for item in data])
    else:
        for _ in range(max(10000,100*args.count)):
            if len(data)>=args.count:break
            w=s.sample(rng)
            if w is not None:data.append(s.data(w))
        if not data:parser.error('no frame sampled within budget')
    args.out.write_text(json.dumps(data,separators=(',',':'))+'\n',encoding='ascii')
    Path(str(args.out)+'.txt').write_text(''.join(to_text(d)+'\n' for d in data),encoding='ascii')
    print('checked fixed systems',len(data))

if __name__=='__main__':
    main()


