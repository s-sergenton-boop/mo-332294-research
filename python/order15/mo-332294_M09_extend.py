#!/usr/bin/env python3
"""Extend exact electrical candidate superset. Requires NetworkX for planarity.
Reuse M08 enumeration, with all root edges examined. No geometry assumed for
new candidates: retaining a superset is safe for negative exact cover.
"""
import collections as C, importlib.util, json, math, sys, time
from pathlib import Path
import networkx as nx
B=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('m08',B/'mo-332294_M08_standalone.py'); m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
def nonplanar(a):
    g=nx.Graph();g.add_nodes_from(range(len(a)));g.add_edges_from(m.edges(a))
    return not nx.check_planarity(g)[0]
m.forbidden_minor=nonplanar

def main(K):
    old=json.loads((B/'mo-332294_M08_order14_certificates.json').read_text())['catalogue']
    seeds={(r['width'],r['height'],tuple(r['sizes'])) for r in old}
    for k in range(15,K+1):
        start=time.monotonic();c=C.Counter();new=set()
        for v in range(max(4,(k+9)//3),(k+3)//2+1):
            for g in m.representatives(v,k+1,c):
                for s,t in m.edges(g):
                    c['rooted_label_choices']+=1;x=m.electric(g,s,t)
                    if x is not None:new.add(x);c['accepted_root_choices']+=1
            print('v_complete',k,v,dict(c),'unique',len(new),'seconds',round(time.monotonic()-start,3),flush=True)
        seeds|=new
        (B/f'mo-332294_M09_order{k}_new.json').write_text(json.dumps({'order':k,'counts':dict(c),'candidates':sorted(new)},separators=(',',':'))+'\n')
        cat=m.closure(seeds,k);S={s for w,h,s in cat};M=max(map(max,S));A=min(max(s) for s in S if 1 in s);bound=2*M
        primes=[p for p in range(2,bound+1) if p*A>bound and all(p%d for d in range(2,math.isqrt(p)+1)) and all(p not in s for s in S)]
        cap=min(primes)-1 if primes else bound
        scaled={tuple(j*x for x in s) for s in S for j in range(1,cap//max(s)+1)}
        blocks=sorted({sum(1<<(x-1) for x in s) for s in scaled});first=[cap+1]*(cap+1)
        for s in scaled:
            for x in s:first[x]=min(first[x],max(s))
        missing=0;nodes=0;searched=0;positive=[]
        for n in range(18,cap+1):
            if any(first[x]>n for x in range(1,n+1)):missing+=1;continue
            found,cnt=m.cover(n,blocks);nodes+=cnt;searched+=1
            if found:positive.append(n);print('COVER_CANDIDATE',k,n,flush=True)
        report={'order':k,'new_candidates':len(new),'primitive':len(S),'M':M,'A':A,'cap':cap,'scaled':len(scaled),'missing':missing,'searched':searched,'nodes':nodes,'positive':positive,'seconds':round(time.monotonic()-start,3)}
        (B/f'mo-332294_M09_order{k}_report.json').write_text(json.dumps(report,indent=2)+'\n');print('RESULT',report,flush=True)
if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 15)
