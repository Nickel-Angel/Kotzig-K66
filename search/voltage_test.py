"""Regression of the C3 voltage and partial-packing claims. Run with -B."""
import json
from itertools import combinations
from pathlib import Path
import unittest

from voltage import Skeleton
from voltage_audit import check,verify
from voltage_fill import shift

DATA=Path(__file__).resolve().parent.parent/'results'/'round2'
def read(name):
    return json.loads((DATA/name).read_text())

def matchings(V):
    if not V:
        yield []
        return
    x=min(V)
    for y in sorted(V-{x}):
        for row in matchings(V-{x,y}):
            yield [(x,y)]+row

class Voltage(unittest.TestCase):
    def test_k6_quotient(self):
        rows=list(matchings(set(range(6))))
        self.assertEqual(len(rows),15)
        decompositions=sum(len(set().union(*tuple(map(set,fs))))==15 for fs in combinations(rows,5))
        self.assertEqual(decompositions,6)
        s=Skeleton(3,[])
        self.assertEqual((len(s.free),len(s.A),s.rank),(10,10,10))
        groups=list(s.quotient_orbits())
        self.assertEqual((len(groups),sum(x[1] for x in groups)),(10,1024))
        self.assertEqual([list(x[0]) for x in groups],[d['volts'] for d in read('voltage18_frames.json')])
        lines=[json.loads(line) for line in (DATA/'voltage18_exhaustion.jsonl').read_text().splitlines()]
        self.assertEqual([d['frame'] for d in lines],list(range(10)))
        self.assertTrue(all(d['exhausted'] and d['solutions']==0 for d in lines))

    def test_common_shore_and_rank(self):
        self.assertIsNotNone(Skeleton(5,[0]).bipartite_obstruction())
        self.assertIsNotNone(Skeleton(11,[0]).bipartite_obstruction())
        self.assertIsNotNone(Skeleton(11,[11]).bipartite_obstruction())
        s=Skeleton(5,[5])
        self.assertIsNone(s.bipartite_obstruction())
        self.assertEqual((len(s.free),len(s.A),s.rank),(31,28,27))
        # With three crossing factors the only dependency is a difference
        # of two independent cycle voltages. Check the coefficient signs.
        v=s.A[s.order[-1]]
        dep=[sum(v[j]*s.B[i][t] for i,j in enumerate(s.pivots))%3 for t in range(s.rank)]
        self.assertEqual(sorted(x for x in dep if x),[1,2])
        s=Skeleton(11,[0],read('voltage22.json')['starter'])
        self.assertEqual((len(s.free),len(s.A),s.rank),(199,190,190))
        self.assertIsNone(s.bipartite_obstruction())
        for signs in ([1]*190,[2]*190,([1,2]*95)):
            w=s.solve(signs+[0]*9)
            self.assertIsNotNone(w)
            self.assertEqual(len(s.lift(w)),20)

    def test_completions(self):
        for n,f,k,expected in [(30,8,23,328),(66,20,26,1036)]:
            prefix=read(f'voltage{n}_partial.json')
            self.assertEqual(check(prefix)['hamiltonian_pairs'],k*(k-1)//2)
            d=read(f'voltage{n}_fill.json')
            self.assertEqual(prefix['partial'],d['factors'][:k])
            rows,_=verify.build_tables(d,n)
            tau=[3*(x//3)+(x+1)%3 for x in range(n)]
            self.assertEqual(sum(verify.cycle_type(x,y)==(n,) for x,y in combinations(rows,2)),expected)
            self.assertEqual(sum(shift(row,tau)==row for row in rows),f)
            for i in range(f,n-1,3):
                a,b,c=rows[i:i+3]
                self.assertEqual([shift(r,tau) for r in (a,b,c)],[b,c,a])
                self.assertTrue(all(verify.cycle_type(x,y)==(n,) for x,y in combinations((a,b,c),2)))
        self.assertTrue(check(read('voltage_catalogue18_f2.json'))['complete'])

if __name__=='__main__':
    unittest.main()

