"""Recheck partial C3 orbits, and classify order-three K18 catalogue entries by fixed rows."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import re
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
import verify_k66 as verify

def canonical(f):
    return tuple(sorted(tuple(sorted(e)) for e in f))

def transform(f,p):
    return canonical((p[x],p[y]) for x,y in f)

def check(data):
    n=data['order']
    rows=data.get('partial',data.get('factors',data.get('fixed')))
    p=[3*(x//3)+(x+1)%3 for x in range(n)]
    edges=set()
    mate=[]
    normalized={canonical(f) for f in rows}
    fixed=0
    for f in rows:
        c=canonical(f)
        assert sorted(x for e in c for x in e)==list(range(n))
        assert not edges.intersection(c)
        edges.update(c)
        other=transform(c,p)
        assert other in normalized
        fixed+=other==c
        row=[-1]*n
        for x,y in c:row[x]=y; row[y]=x
        mate.append(row)
    counts=Counter(verify.cycle_type(x,y) for x,y in combinations(mate,2))
    assert set(counts)=={(n,)}
    assert fixed==data.get('fixed_count',len(rows))
    return dict(order=n,rows=len(rows),fixed=fixed,moving_orbits=(len(rows)-fixed)//3,
                edges=len(edges),hamiltonian_pairs=counts[(n,)],complete=len(rows)==n-1)

def records(text):
    if text.startswith('K18 '):
        headers=list(re.finditer(r'^#(\d+) \|Aut\| = (\d+)\s*$',text,re.M))
        assert len(headers)==10710
        for hdr in headers:
            if int(hdr.group(2))%3:continue
            body=text[hdr.end():].lstrip().splitlines()[:17]
            yield int(hdr.group(1)),[int(x) for r in body for x in re.findall(r'\d+',r)]
    else:
        for s in text.splitlines():
            k,code=s.split()
            yield int(k),[ord(x)-65 for x in code]

def census(path,output):
    hist=Counter()
    examples={}
    ids=set()
    for k,nums in records(path.read_text(encoding='utf-8-sig')):
        assert k not in ids and len(nums)==306
        ids.add(k)
        rows=[list(zip(nums[i:i+18:2],nums[i+1:i+18:2])) for i in range(0,len(nums),18)]
        mate,color=verify.build_tables({'factors':rows},18)
        group=list(verify.automorphisms(mate,color))
        assert len(group)==3
        p=next(g for g in group if g[0]!=0)
        assert all(p[x]!=x and p[p[p[x]]]==x for x in range(18))
        label=[-1]*18
        i=0
        for x in range(18):
            if label[x]==-1:
                label[x]=i;label[p[x]]=i+1;label[p[p[x]]]=i+2;i+=3
        transformed=[transform(r,label) for r in rows]
        tau=[3*(x//3)+(x+1)%3 for x in range(18)]
        fixed=[r for r in transformed if transform(r,tau)==r]
        rest=[r for r in transformed if r not in fixed]
        f=len(fixed)
        hist[f]+=1
        rec=dict(order=18,catalogue_id=k,fixed_count=f,factors=fixed+rest)
        check(rec)
        examples.setdefault(f,rec)
    assert len(ids)==351
    for f,ex in examples.items():
        Path(f'{output}_f{f}.json').write_text(json.dumps(ex)+'\n',encoding='ascii')
    print(json.dumps(dict(entries=len(ids),fixed_rows=hist,examples={k:v['catalogue_id'] for k,v in examples.items()})))

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('file',type=Path)
    a.add_argument('--census-output',type=Path)
    args=a.parse_args()
    if args.census_output:
        census(args.file,args.census_output)
    else:
        d=json.loads(args.file.read_text())
        for rec in (d if isinstance(d,list) else [d]):
            print(json.dumps(check(rec)))

