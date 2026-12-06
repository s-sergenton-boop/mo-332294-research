#!/usr/bin/env python3
"""Recheck stage metadata, closure, scaled candidates and exact cover.
Does NOT re-enumerate graphs, or certify their planar/geometric completeness.
Standard library only. No time/node budget for the final cover search.
"""
import collections
import importlib.util
import json
import math
from pathlib import Path
B = Path(__file__).resolve().parent

def load(name, file):
    spec = importlib.util.spec_from_file_location(name, B / file)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m

def read(name):
    return json.loads((B / name).read_text())

def check():
    m = load('m08', 'mo-332294_M08_standalone.py')
    old = read('mo-332294_M08_order14_certificates.json')['catalogue']
    seeds = {(r['width'],r['height'],tuple(r['sizes'])) for r in old}
    new = set(); stages = 0
    for v in range(max(4,(15+9)//3),(15+3)//2+1):
        for i,ds in enumerate(m.seqs(v,32,3,v-1)):
            r = read(f'mo-332294_M09_k15_v{v}_d{i}.json')
            assert (r['k'],r['v'],r['i'],tuple(r['degrees'])) == (15,v,i,ds)
            for w,h,s in r['candidates']:
                assert len(s)==15 and len(set(s))==15 and min(s)>0
                assert math.gcd(*s)==1 and sum(k*k for k in s)==w*h
                assert max(s)<min(w,h)
                new.add((w,h,tuple(s)))
            stages += 1
    assert stages == 22 and len(new)==2655
    cat = {s for w,h,s in m.closure(seeds|new,15)}
    M = max(map(max,cat)); A = min(max(s) for s in cat if 1 in s)
    assert (len(cat),M,A)==(6738,1166,18)
    p = 947
    assert p>1 and all(p%d for d in range(2,math.isqrt(p)+1))
    assert all(p not in s for s in cat) and p*A>2*M
    cap=p-1
    scaled = {tuple(d*k for k in s) for s in cat for d in range(1,cap//max(s)+1)}
    assert scaled==set(map(tuple,read('mo-332294_M09_order15_scaled.json')))
    first=[cap+1]*(cap+1)
    for s in scaled:
        for k in s: first[k]=min(first[k],max(s))
    surviving = [n for n in range(18,cap+1) if all(first[k]<=n for k in range(1,n+1))]
    assert surviving==read('mo-332294_M09_order15_partial.json')['survivors']
    c=load('cover_bits','mo-332294_M09_cover_bits.py')
    nodes=0
    for n in surviving:
        # Remove practical limits; neither is reachable in this finite domain.
        r=c.solve(n,maxnodes=10**100,seconds=float('inf'))
        assert r['status']=='impossible',r
        nodes+=r['nodes']
    print(dict(stages=stages,new=len(new),primitive=len(cat),M=M,A=A,cap=cap,
               scaled=len(scaled),missing=cap-17-len(surviving),searched=len(surviving),nodes=nodes))
    print('SUCCESS: saved-candidate closure and exact-cover check; graph completeness not rechecked.')

if __name__=='__main__': check()
