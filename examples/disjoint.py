"""Compare the public test with the permutation definition on additional small graphs."""
import sys
from pathlib import Path
from collections import Counter
from itertools import permutations
sys.path.insert(0,str(Path(__file__).resolve().parent))
from criterion import classify

def test(n,edges,N,expected,targets):
    vertices = list(range(n))
    graph = dict(vertices=list(map(str,vertices)),edges=[list(map(str,edge)) for edge in edges])
    allowed = set(edges) | {(y,x) for x,y in edges}
    terms = []
    for perm in permutations(vertices):
        arcs = [(u,v) for u,v in enumerate(perm) if u!=v]
        if not all(a in allowed for a in arcs):
            continue
        pending = set(vertices)
        cycles = 0
        while pending:
            cycles += 1
            v = next(iter(pending))
            while v in pending:
                pending.remove(v)
                v = perm[v]
        terms.append((cycles,n-len(arcs),arcs))
    # A rank vector is the inverse of the ordered list. Ignore repeated edge comparisons.
    seen = set()
    polynomials = set()
    for rank in permutations(vertices):
        signature = tuple(rank[u]<rank[v] for u,v in edges)
        if signature in seen:
            continue
        seen.add(signature)
        coefficients = Counter((c,f,sum(rank[u]<rank[v] for u,v in arcs)) for c,f,arcs in terms)
        polynomials.add(frozenset(coefficients.items()))
    actual=classify(graph,True)
    print(n,edges,len(terms),len(seen),len(polynomials),actual['dimensions'],actual['pair_count'],actual['saturated'])
    if not (len(polynomials)==actual['number']==expected and actual['saturated']==(expected==N)
            and actual['pair_count']==targets):
        raise ValueError('graph check failed')
    return polynomials

def circle(*v):
    return list(zip(v,v[1:]+v[:1]))

test(0,[],1,1,0)
test(3,[],1,1,0)
test(3,[(0,1),(1,2)],1,1,0)
tri=circle(0,1,2)
sq=circle(0,1,2,3)
a=test(6,tri+circle(3,4,5),1,1,2)
if dict(next(iter(a))).get((2,0,3))!=2:
    raise ValueError('two disjoint triangles must both contribute')
test(5,tri+circle(2,3,4),1,1,2)
test(6,sq+circle(3,4,5),2,2,2)
test(7,sq+circle(3,4,5,6),4,3,2)
test(8,sq+circle(4,5,6,7),4,3,2)
# A cross-block product changes when just one triangle reverses.
def circ(t,r):
    return sum(1 if r[u]<r[v] else -1 for u,v in t)
r0=(0,1,2,3,4)
r1=(1,0,2,3,4)
if {circ(tri,r)*circ(circle(2,3,4),r) for r in (r0,r1)}!={-1,1}:
    raise ValueError('cross-block control failed')
print('PASS: disjoint cycles, shared vertex, empty cases and cross-block control')
