"""Exact tests confined to the two card inputs, C4 and K4. Run python3 -IB first.py."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import factorial
import json

def edges(es):
    return {frozenset(e) for e in es}

def arcs(seq):
    return tuple(zip(seq,seq[1:]+seq[:1]))

def cycles(vs,es):
    for m in range(3,len(vs)+1):
        for c in permutations(vs,m):
            if min(c)==c[0] and c[1]<c[-1] and edges(arcs(c))<=es:
                yield ''.join(c)

def family(C,used=frozenset()):
    if not C:
        yield ()
        return
    c,*rest=C
    yield from family(rest,used)
    if used.isdisjoint(c):
        for f in family(rest,used.union(c)):
            yield (c,)+f

def matchings(vs,es):
    rem = sorted(''.join(sorted(e)) for e in es if e<=set(vs))
    return [sum(len(set(''.join(s)))==2*j for s in combinations(rem,j))
            for j in range(len(vs)//2+1)]

def perm_data(vs,es):
    for p in permutations(vs):
        s=dict(zip(vs,p))
        if not all(u==v or frozenset((u,v)) in es for u,v in s.items()): continue
        rem=set(vs)
        k=0
        while rem:
            a=min(rem)
            k+=1
            while a in rem:
                rem.remove(a)
                a=s[a]
        yield k,sum(u==v for u,v in s.items()),tuple(s.items())

def original(data,rank):
    return Counter((k,f,sum(rank[u]<rank[v] for u,v in arr)) for k,f,arr in data)

def asc(c,rank):
    return sum(rank[u]<rank[v] for u,v in arcs(c))

def rebuild(parts,rank,wrong=False):
    out=Counter()
    for fam,rem,M in parts:
        choices=[(asc(c,rank),len(c)-asc(c,rank)) for c in fam]
        for ks in product(*choices):
            for j,w in enumerate(M):
                if w:
                    f=len(rem)-2*j
                    out[f+len(fam)+j,f,sum(ks)+j]+=w*(2**j if wrong else 1)
    return out

def diff(a,b):
    return [[*k,a[k],b[k],a[k]-b[k]] for k in sorted(a.keys()|b.keys()) if a[k]!=b[k]]

def specialize(E):
    c=Counter()
    for (x,y,t),w in E.items(): c[x,y]+=w
    return c

def run(name,vs,es,probes=()):
    n=len(vs)
    C=list(cycles(vs,es))
    if probes:
        assert {frozenset(edges(arcs(c))) for c in C}=={frozenset(edges(arcs(c))) for c in probes}
    data=list(perm_data(vs,es))
    parts=[]
    for fam in family(C):
        rem=set(vs)-set(''.join(fam))
        parts.append((fam,rem,matchings(rem,es)))
    grouped=defaultdict(list)
    polys={}
    at1=set()
    for o in permutations(vs):
        r={v:i for i,v in enumerate(o)}
        E=original(data,r)
        assert E==rebuild(parts,r),o
        at1.add(tuple(sorted(specialize(E).items())))
        sig=tuple(abs(2*asc(c,r)-len(c)) for c in (probes or C))
        assert polys.setdefault(sig,E)==E
        grouped[sig].append(''.join(o))
    assert len(at1)==1
    assert sum(map(len,grouped.values()))==factorial(n)
    bad=diff(original(data,r),rebuild(parts,r,wrong=True))
    assert bad
    count=len(set(tuple(sorted(e.items())) for e in polys.values()))
    result=dict(graph=name,vertices=vs,edges=sorted(''.join(sorted(e)) for e in es),
                simple_cycles=C,disjoint_families=len(parts),supported=len(data),
                orders=factorial(n),checked_full_polynomials=factorial(n),
                profiles={str(k):len(v) for k,v in sorted(grouped.items())},
                polynomials=count,at_t1=len(at1),double_transposition_control=[list(o),bad[0]])
    if probes:
        F,A,B=probes
        matches=[matchings(set(vs)-set(c),es) for c in (A,B)]
        unequal=[j for j,(a,b) in enumerate(zip(*matches)) if a!=b]
        pairs=[]
        for p in sorted(grouped):
            q=p[0],p[2],p[1]
            if p>=q or q not in grouped:continue
            w=diff(polys[p],polys[q])
            assert bool(w)==bool(unequal)
            assert all(n-y in [5+2*j for j in unequal] and x-y==1+(n-y-5)//2 for x,y,t,u,v,d in w)
            pairs.append(dict(p=p,q=q,order_p=min(grouped[p]),order_q=min(grouped[q]),
                              order_pairs=len(grouped[p])*len(grouped[q]),coefficient_diff=w))
        swaps=sum(t['order_pairs'] for t in pairs)
        result.update(probes=probes,matching_columns=matches,unequal_j=unequal,
                      differing_columns=int(bool(unequal)),profile_swaps=len(pairs),
                      unordered_swaps=swaps,ordered_swaps=2*swaps,
                      intersection_profiles=len(pairs)*len(unequal),
                      intersection_unordered=swaps*len(unequal),swaps=pairs,
                      decompositions_at_7_2=[(f,j,k) for f,rem,m in parts for j,k in enumerate(m)
                          if n-len(rem)+2*j==7 and len(f)+j==2 and k])
    elif name=='C4':
        terms={str(k):[(t,w) for (x,y,t),w in sorted(e.items()) if (x,y)==(1,0)]
               for k,e in polys.items()}
        assert terms=={'(2,)':[(1,1),(3,1)],'(0,)':[(2,2)]}
        assert count==2
        result['terms']=terms
    elif name=='K4':
        assert count==1 and len(grouped)==3
        result['N']=3
    return result

def main():
    es=edges('sa ar sb br sc cd dr'.split())
    probes=('sarb','sardc','sbrdc')
    results=[run('leaf','srabcdh',es|edges(['ah']),probes),
             run('bare','srabcd',es,probes),
             run('C4','abcd',edges('ab bc cd da'.split())),
             run('K4','abcd',edges(combinations('abcd',2)))]
    print(json.dumps(results,indent=2,ensure_ascii=False))
if __name__=='__main__': main()
