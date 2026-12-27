"""Exact check of the block product test on the authorized four inputs.
No orders or full orientations are enumerated. Local variables s_e have s_e^2=1.
The directed-cycle and matching expansions generate coefficients in the
original (x,y,t) coordinates. A spanning calculation produces recovery identities.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from collections import defaultdict
import json

CASES = [
    ("leaf", "srabcdh", "sa ar sb br sc cd dr ah"),
    ("bare", "srabcd", "sa ar sb br sc cd dr"),
    ("C4",   "abcd",   "ab bc cd da"),
    ("K4",   "abcd",   "ab ac ad bc bd cd"),
]
ONE = {0: Q(1)}


def add(target, row, factor=1):
    for m, v in row.items():
        z = target.get(m, 0) + factor * v
        if z:
            target[m] = z
        else:
            target.pop(m, None)
    return target


def scale(row, factor):
    return {m: factor * v for m, v in row.items() if factor * v}


def mul(a, b):
    c = {}
    for m, v in a.items():
        for n, w in b.items():
            add(c, {m ^ n: v * w})
    return c


class Span:
    """Keep an identity for each pivot, modulo the initial relation space."""
    def __init__(self):
        self.basis = {}

    def reduce(self, f, rep=None):
        v = f.copy()
        a = {} if rep is None else rep.copy()
        for m in sorted(self.basis):
            if m in v:
                t = -v[m]
                row, word = self.basis[m]
                add(v, row, t)
                add(a, word, t)
        return v, a

    def insert(self, f, rep=None):
        v, a = self.reduce(f, rep)
        if v:
            m = min(v)
            t = Q(1) / v[m]
            self.basis[m] = scale(v, t), scale(a, t)
            return m
        return None


def arcs(c):
    return list(zip(c, c[1:] + c[:1]))


def check(vertices, description):
    edges = sorted(''.join(sorted(e)) for e in description.split())
    assert len(set(edges)) == len(edges)
    arc = {}
    for i, (u, v) in enumerate(edges):
        arc[u, v] = (1 << i, 1)
        arc[v, u] = (1 << i, -1)

    # A cycle is built only by admissible arcs. Include both directions of a
    # long cycle. A two-cycle is one object, with opposite local constraints.
    def extend(c, unused):
        if len(c) >= 2 and (c[-1], c[0]) in arc:
            yield c
        for z in sorted(unused):
            if c[0] < z and (c[-1], z) in arc:
                yield from extend(c + z, unused - {z})

    directed = sorted(c for z in vertices for c in extend(z, set(vertices) - {z}))
    long = [c for c in directed if len(c) >= 3 and c[1] < c[-1]]
    ideal = Span()
    terms = {}
    signed = {}
    for c in directed:
        # t^indicator = (1-s)/2 + ((1+s)/2)t for the local oriented sign s.
        t = {0: ONE}
        z = {}
        touched = 0
        for e in arcs(c):
            mask, sign = arc[e]
            touched |= mask
            add(z, {mask: Q(sign)})
            p = {0: Q(1, 2), mask: Q(sign, 2)}
            q = {0: Q(1, 2), mask: Q(-sign, 2)}
            nxt = defaultdict(dict)
            for i, f in t.items():
                add(nxt[i], mul(f, q))
                add(nxt[i+1], mul(f, p))
            t = {i: f for i, f in nxt.items() if f}
        if len(c) == 2:
            assert t == {1: ONE} and z == {}
        else:
            signed[c] = z
            # Every variable already in the forbidden product acts on it by
            # +1 or -1, so only complementary variable products are needed.
            rest = ((1 << len(edges)) - 1) ^ touched
            a = rest
            while True:
                ideal.insert(mul(t[len(c)], {a: Q(1)}))
                if a == 0:
                    break
                a = (a - 1) & rest
        terms[c] = t

    rows = defaultdict(dict)
    def pack(start, free, count, weight):
        f = len(free)
        for a, w in weight.items():
            add(rows[count+f, f, a], w)
        for i in range(start, len(directed)):
            c = directed[i]
            if not set(c) <= free:
                continue
            nxt = defaultdict(dict)
            for a, p in weight.items():
                for b, q in terms[c].items():
                    add(nxt[a+b], mul(p, q))
            pack(i+1, free - set(c), count+1, nxt)
    pack(0, set(vertices), 0, {0: ONE})
    rows = {b: f for b, f in rows.items() if f}

    span = Span()
    span.basis.update(ideal.basis)
    queue = [span.insert(ONE, {(): Q(1)})]
    assert queue[0] is not None
    for m in queue:
        p, words = span.basis[m]
        for b, q in sorted(rows.items()):
            prod = defaultdict(Q)
            for word, coefficient in words.items():
                prod[tuple(sorted(word + (b,)))] += coefficient
            k = span.insert(mul(p, q), dict(prod))
            if k is not None:
                queue.append(k)
    assert len(queue) == len(span.basis) - len(ideal.basis)

    identities, missing = {}, []
    for c, d in combinations_with_replacement(long, 2):
        # On these four inputs every long cycle lies in one and the same block.
        target = mul(signed[c], signed[d])
        err, words = span.reduce(target)
        if err:
            missing.append([c, d])
            continue
        # Recheck the identity in the original square-sign basis modulo only
        # the cycle ideal. Do not reduce by the additional recovered pivots.
        test = target.copy()
        certificate = []
        for word, q in sorted(words.items()):
            w = ONE
            for b in word:
                w = mul(w, rows[b])
            add(test, w, q)
            certificate.append([str(-q), list(word)])
        assert ideal.reduce(test)[0] == {}
        identities[c + '*' + d] = certificate

    return dict(cycles=long, signed_variables=len(edges), incidence_rows=len(rows),
                quotient_dimension=2**len(edges)-len(ideal.basis), rank=len(queue),
                recovered=len(identities), missing=missing, identities=identities)


def main():
    results = {name:check(vs, es) for name,vs,es in CASES}
    assert [r['rank'] for r in results.values()] == [5, 4, 2, 1]
    assert [not r['missing'] for r in results.values()] == [True, False, True, False]
    print(json.dumps(results, ensure_ascii=False, indent=2))

if __name__ == '__main__':
    main()
