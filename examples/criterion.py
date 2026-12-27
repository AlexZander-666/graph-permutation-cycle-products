"""Question 8.4: a finite structural test for a simple graph, using rational elimination.

Input on stdin: {"vertices": [distinct string labels], "edges": [[u, v], ...]}.
No total orders, full orientations or supported permutations are enumerated.
The algorithm is exponential. The proof applies to every finite simple graph.
"""
import json
import sys
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement
from collections import defaultdict

sys.path.insert(0, str(Path(__file__).resolve().parent))
from product_check import ONE, Span, mul, add, scale


def parse(data):
    v, e = data["vertices"], data["edges"]
    if not isinstance(v, list) or not all(isinstance(u, str) for u in v) or len(set(v)) != len(v):
        raise ValueError("vertices must be distinct string labels")
    if not isinstance(e, list):
        raise ValueError("edges must be a list of pairs")
    indices = {x:i for i,x in enumerate(v)}
    adj = [set() for _ in v]
    for edge in e:
        if not isinstance(edge, list) or len(edge) != 2 or not all(isinstance(x,str) and x in indices for x in edge):
            raise ValueError("edge with undeclared endpoints")
        a,b = map(indices.__getitem__, edge)
        if a == b or a in adj[b]:
            raise ValueError("loop or repeated edge")
        adj[a].add(b)
        adj[b].add(a)
    return v,adj


def cycle_reps(adj):
    # Unique smallest initial vertex and a single orientation per undirected cycle.
    def visit(path):
        a,b = path[0],path[-1]
        if len(path) >= 3 and a in adj[b] and path[1] < b:
            yield path
        for c in sorted(adj[b]):
            if c > a and c not in path:
                yield from visit(path+(c,))
    return [p for i in range(len(adj)) for p in visit((i,))]


def incidence(cycles):
    # Use the s^2=1 basis, so multiplication of monomials is symmetric difference.
    # Bridge coordinates can be dropped. They enter the matching counts, no cycle.
    edge_ids = {}
    rows, signed, masks = [], [], []
    for cycle in cycles:
        p = {0:ONE}
        circulation = {}
        support = 0
        for u,v in zip(cycle, cycle[1:]+cycle[:1]):
            edge = min(u,v),max(u,v)
            m = 1 << edge_ids.setdefault(edge, len(edge_ids))
            support |= m
            sign = Q(1 if u<v else -1)
            add(circulation, {m: sign})
            nxt = defaultdict(dict)
            for k, t in p.items():
                add(nxt[k], mul(t,{0:Q(1,2),m:-sign/2}))
                add(nxt[k+1], mul(t,{0:Q(1,2),m:sign/2}))
            p = nxt
        rows.append(p)
        signed.append(circulation)
        masks.append(support)
    # An oriented cycle product vanishes. Multiplication by a variable already
    # occurring in it changes only its sign, so complementary masks suffice.
    ideal = Span()
    for c, mask, row in zip(cycles,masks,rows):
        rest = ((1 << len(edge_ids))-1) ^ mask
        a = rest
        while True:
            for k in (0,len(c)):
                ideal.insert(mul(row[k], {a:Q(1)}))
            if not a:
                break
            a = (a-1)&rest
    directions=[]
    for c,row in zip(cycles,rows):
        # Include both choices even when the two exponents coincide.
        directions.append({k:add(row[k].copy(),row[len(c)-k]) for k in range(1,len(c))})
    return ideal, signed, masks, directions, len(edge_ids)


def matched_rows(adj,cycles,directions):
    @lru_cache(None)
    def matchings(U):
        if not U:
            return (1,)
        v = min(U)
        rest = U-{v}
        a = list(matchings(rest))
        a.extend([0]*(1+len(U)//2-len(a)))
        for w in sorted(adj[v]&rest):
            for j, t in enumerate(matchings(rest-{w})):
                a[j+1] += t
        return tuple(a)

    rows = defaultdict(dict)
    def process(start,free,h,pol):
        for j,mult in enumerate(matchings(free)):
            if not mult:
                continue
            f = len(free)-2*j
            for k, row in pol.items():
                add(rows[f+h+j,f,k+j],row,mult)
        for i in range(start,len(cycles)):
            c = cycles[i]
            if not free.issuperset(c):
                continue
            pp = defaultdict(dict)
            for a,row in pol.items():
                for b,s in directions[i].items():
                    add(pp[a+b],mul(row,s))
            process(i+1,free-set(c),h+1,pp)
    process(0,frozenset(range(len(adj))),0,{0:ONE})
    return {k:r for k,r in rows.items() if r}


def same_block_pairs(masks):
    parent = list(range(len(masks)))
    def find(i):
        while parent[i] != i:
            i = parent[i]
        return i
    for i,j in combinations_with_replacement(range(len(masks)),2):
        if masks[i]&masks[j]:
            parent[find(i)] = find(j)
    return [(i,j) for i,j in combinations_with_replacement(range(len(masks)),2)
            if find(i) == find(j)]


def classify(data, certificates=False):
    labels,adj = parse(data)
    cycles = cycle_reps(adj)
    ideal,signed,masks,dirs,e = incidence(cycles)
    rows = matched_rows(adj,cycles,dirs)
    pairs = same_block_pairs(masks)
    spans = Span()
    spans.basis.update(ideal.basis)
    frontier = [spans.insert(ONE, {():Q(1)} if certificates else {})]
    if frontier == [None]:
        raise ArithmeticError("the unit was killed by the local relations")
    history = [1]
    while frontier:
        new = []
        for pivot in frontier:
            v,words = spans.basis[pivot]
            for letter,w in sorted(rows.items()):
                product = defaultdict(Q)
                for t,q in words.items():
                    product[tuple(sorted(t+(letter,)))] += q
                p = spans.insert(mul(v,w),dict(product))
                if p is not None:
                    new.append(p)
        frontier = new
        history.append(len(spans.basis)-len(ideal.basis))
    missed, proofs = [], []
    for i,j in pairs:
        target = mul(signed[i],signed[j])
        residue,neg = spans.reduce(target)
        if residue:
            missed.append([i,j])
        elif certificates:
            check = target.copy()
            identity = []
            for word,w in sorted(neg.items()):
                v = ONE
                for letter in word:
                    v = mul(v,rows[letter])
                add(check,v,w)
                identity.append([str(-w),list(word)])
            if ideal.reduce(check)[0]:
                raise ArithmeticError("invalid reconstruction identity")
            proofs.append(dict(pair=[i,j],terms=identity))
    answer = dict(saturated=not missed,number=history[-1],dimensions=history,
                  cycle_edges=e,cycles=[[labels[k] for k in c] for c in cycles],
                  pair_count=len(pairs),missing=missed)
    if certificates:
        answer["recovered"]=proofs
    return answer


if __name__ == "__main__":
    if sys.argv[1:] not in ([],["--certificates"]):
        raise SystemExit("python3 -IB criterion.py [--certificates] < graph.json")
    print(json.dumps(classify(json.load(sys.stdin),bool(sys.argv[1:])),ensure_ascii=False,indent=2))
