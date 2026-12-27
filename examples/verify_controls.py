"""Check all four authorized controls. Enumeration is confined to the definition audit."""
import json
import sys
from pathlib import Path
import subprocess
from fractions import Fraction
from itertools import permutations
from math import prod
from collections import Counter

ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from first import perm_data, original, edges
from criterion import classify


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def rerun(name):
    result=subprocess.run([sys.executable,'-IB',name+'.py'],cwd=ROOT,capture_output=True,check=True)
    require(not result.stderr, name + ' emitted diagnostics')
    require(result.stdout == (ROOT/(name+'.json')).read_bytes(), name + ' output changed')
    return json.loads(result.stdout)


def value(polynomial,terms):
    return sum(Fraction(q)*prod(polynomial[tuple(b)] for b in word) for q,word in terms)


def check_one(entry, baseline, product_check):
    name = entry['graph']
    data = json.loads((ROOT/'inputs'/(name+'.json')).read_text())
    require(data['vertices']==list(entry['vertices']) and data['edges']==list(map(list,entry['edges'])),name)
    r = classify(data,certificates=True)
    require(r['number']==entry['polynomials']==baseline['rank']==product_check['rank'],name+' rank')
    require(r['saturated']==(r['number']==baseline['N']),name+' saturation')
    require(r['dimensions'][-1]==r['dimensions'][-2],name+' stabilization')
    require(len(r['recovered'])==product_check['recovered'],name+' products')
    require(len(r['missing'])+len(r['recovered'])==r['pair_count'],name+' pair count')
    raw=list(perm_data(entry['vertices'],edges(entry['edges'])))
    require(len(raw)==entry['supported'],name+' supported count')
    first_in_fiber={}
    witnesses={}
    checked=0
    altered=0
    for order in permutations(data['vertices']):
        rank={v:i for i,v in enumerate(order)}
        pol=original(raw,rank)
        key=tuple(sorted(pol.items()))
        label=''.join(order)
        z=[]
        for c in r['cycles']:
            z.append(sum(1 if rank[u]<rank[v] else -1 for u,v in zip(c,c[1:]+c[:1])))
        for cert in r['recovered']:
            i,j=cert['pair']
            v=value(pol,cert['terms'])
            require(v==z[i]*z[j],(name,'identity',label,i,j))
            if checked==0:
                # One corrupt constant term must fail, independent of the order chosen.
                require(value(pol,cert['terms']+[['1',[]]])!=z[i]*z[j],name+' corrupt certificate')
                altered+=1
            checked+=1
        old,ref=first_in_fiber.setdefault(key,(label,z))
        for i,j in r['missing']:
            if ref[i]*ref[j] != z[i]*z[j] and (i,j) not in witnesses:
                witnesses[i,j]=dict(pair=[i,j],orders=[old,label],
                    values=[ref[i]*ref[j],z[i]*z[j]],directions=[ref,z])
    require(len(first_in_fiber)==r['number'],name+' polynomial classes')
    require(len(witnesses)==len(r['missing']),name+' missing-product witness')
    return dict(orders=entry['orders'],supported=len(raw),N=baseline['N'],identities_checked=checked,
                altered_rejected=altered, witnesses=[witnesses[p] for p in sorted(witnesses)], result=r)


def run():
    first=rerun('first')
    a=rerun('algebra')
    p=rerun('product_check')
    return {s['graph']:check_one(s,a[s['graph']],p[s['graph']]) for s in first}


if __name__ == '__main__':
    print(json.dumps(run(),indent=2,ensure_ascii=False))
