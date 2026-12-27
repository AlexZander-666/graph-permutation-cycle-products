"""Squarefree product, directed-cycle ideal and local packing elimination.
Standalone exact reference, for the four prescribed controls only in __main__.
No vertex orders, graph permutations or table from first.py are used.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from functools import lru_cache
from math import prod
import json

ONE={0:1}

def axpy(target,src,q=1):
    for i,b in src.items():
        v=target.get(i,0)+q*b
        if v: target[i]=v
        else: target.pop(i,None)
    return target

def multiply(f,g):
    d=defaultdict(int)
    for a,x in f.items():
        for b,y in g.items():
            d[a|b]+=x*y
    return {i:x for i,x in d.items() if x}

def times(rows):
    f=ONE
    for r in rows:
        f=multiply(f,r)
    return f

class Basis:
    def __init__(self):
        self.rows={}
    def reduce(self,r):
        d=dict(r)
        for i in sorted(self.rows,reverse=True):
            if i in d: axpy(d,self.rows[i],-d[i])
        return d
    def add(self,d):
        d=self.reduce(d)
        if d:
            p=max(d)
            lead=d[p]
            d={i:Fraction(v,lead) if lead!=1 else v for i,v in d.items()}
            self.rows[p]=d
        return d

def circ(vs,G):
    def grow(s):
        u=s[-1]
        if len(s)>2 and s[0] in G[u] and s[1]<u:
            yield s
        for v in sorted(G[u]):
            if v>s[0] and v not in s:
                yield from grow(s+(v,))
    return [c for v in vs for c in grow((v,))]

def count_t10(vs,es):
    # The four test graphs are connected. A bridge can be contracted here.
    def spans(F):
        got={vs[0]}
        while True:
            old=len(got)
            for u,v in F:
                if u in got or v in got: got.update((u,v))
            if len(got)==old:return old==len(vs)
    return sum((-1)**(k-len(vs)+1) for k in range(len(vs)-1,len(es)+1)
               for F in combinations(es,k) if spans(F))

def analyze(vs,edges,skip_ideal=False):
    G={v:set() for v in vs}
    arc={}
    for i,(u,v) in enumerate(edges):
        assert v not in G[u] and u!=v
        G[u].add(v)
        G[v].add(u)
        arc[u,v]={1<<i:1}
        arc[v,u]={0:1,1<<i:-1}
    C=circ(vs,G)
    n=len(vs)
    A=Basis()
    q={}
    for c in C:
        m=len(c)
        steps=list(zip(c,c[1:]+c[:1]))
        for pattern in product((False,True),repeat=m):
            a=min(sum(pattern),m-sum(pattern))
            r=times(arc[u,v] if pos else arc[v,u] for (u,v),pos in zip(steps,pattern))
            if a:
                axpy(q.setdefault((c,a),{}),r)
            elif not skip_ideal:
                rest=set(range(len(edges)))-{edges.index(tuple(sorted(e))) for e in steps}
                masks=[0]
                for i in rest:masks.extend([x|(1<<i) for x in masks])
                for mask in masks:A.add(multiply(r,{mask:1}))
    ideal=len(A.rows)
    @lru_cache(None)
    def match(U,j):
        if j==0:return 1
        if j<0 or 2*j>len(U):return 0
        u=min(U)
        return match(U-{u},j)+sum(match(U-{u,v},j-1) for v in G[u]&U)
    def families(start=0,remain=frozenset(vs),F=()):
        if F:yield F,remain
        for i in range(start,len(C)):
            c=C[i]
            if remain.issuperset(c):
                yield from families(i+1,remain-set(c),F+(c,))
    rows={}
    multicyclic=0
    for F,U in families():
        if len(F)>1:multicyclic+=1
        m=2+sum(len(c)-2 for c in F)
        for labels in product(*(range(1,len(c)//2+1) for c in F)):
            w=times(q[c,a] for c,a in zip(F,labels))
            # Choose exactly one of each complementary pair, also for equal exponents.
            for tails in product((False,True),repeat=len(F)-1):
                subtotal=sum(len(c)-a if flip else a
                    for c,a,flip in zip(F,labels,(False,)+tails))
                for b in range(len(U)//2+1):
                    j=b+len(F)-1
                    a=min(b+subtotal,m+2*j-b-subtotal)-j
                    assert 1<=a<=m//2 and 2*j<=n-m
                    axpy(rows.setdefault((m,j,a),{}),w,match(U,b))
    gens=[A.reduce(r) for r in rows.values()]
    frontier=[A.add(ONE)]
    dims=[len(A.rows)-ideal]
    while frontier:
        new=[]
        for f in frontier:
            for g in gens:
                d=A.add(multiply(f,g))
                if d:new.append(d)
        frontier=new
        dims.append(len(A.rows)-ideal)
    missing=[''.join(c)+'/'+str(a) for (c,a),r in q.items() if A.reduce(r)]
    t=count_t10(vs,edges)
    return dict(cycles=[''.join(c) for c in C],multiple=multicyclic,
                quotient=(1<<len(edges))-ideal,rows=len(rows),dimensions=dims,
                rank=dims[-1],missing=missing,T10=t,N=(t+1)//2)

def main():
    cases=[('leaf','srabcdh','sa ar sb br sc cd dr ah'),
           ('bare','srabcd','sa ar sb br sc cd dr'),
           ('C4','abcd','ab bc cd da'),('K4','abcd','ab ac ad bc bd cd')]
    report={}
    for name,vs,E in cases:
        es=sorted(tuple(sorted(e)) for e in E.split())
        r=analyze(vs,es)
        assert (r['rank']==r['N'])==(not r['missing'])
        report[name]=r
    es=sorted(tuple(sorted(e)) for e in cases[2][2].split())
    # Intentional omission on C4. The two cyclic orientations must have been excluded.
    bad=analyze('abcd',es,True)
    assert bad['quotient']==16 and report['C4']['quotient']==14
    assert bad['rank']!=report['C4']['rank']
    report['C4_no_cycle_relations']=bad
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
