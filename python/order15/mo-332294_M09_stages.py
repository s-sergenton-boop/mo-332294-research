#!/usr/bin/env python3
"""Checkpointed electrical extension: one file per degree sequence.
NetworkX tests planarity. All fractions exact; negative cover of the candidate
superset is a valid bounded-order exclusion conditional on graph reduction.
Run: python script.py 15 8 all; python script.py 15 9 0 1 ...; python script.py 15 cover.
"""
import collections as C,importlib.util,json,math,sys,time
from pathlib import Path
B=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('ext',B/'mo-332294_M09_extend.py');ext=importlib.util.module_from_spec(spec);spec.loader.exec_module(ext);m=ext.m

def sequences(k,v):return list(m.seqs(v,2*(k+1),3,v-1))
def path(k,v,i):return B/f'mo-332294_M09_k{k}_v{v}_d{i}.json'
def stage(k,v,inds):
 dslist=sequences(k,v);orig=m.seqs
 for i in inds:
  ds=dslist[i];p=path(k,v,i)
  if p.exists():continue
  start=time.monotonic();c=C.Counter();new=set();m.seqs=lambda *a:iter([ds])
  try:
   for g in m.representatives(v,k+1,c):
    for s,t in m.edges(g):
     c['rooted_label_choices']+=1;x=m.electric(g,s,t)
     if x is not None:new.add(x);c['accepted_root_choices']+=1
  finally:m.seqs=orig
  result={'k':k,'v':v,'i':i,'degrees':ds,'counts':dict(c),'candidates':sorted(new),'seconds':round(time.monotonic()-start,3)}
  tmp=p.with_suffix('.tmp');tmp.write_text(json.dumps(result,separators=(',',':'))+'\n');tmp.replace(p)
  print('STAGE',k,v,i,ds,'graphs',c['admissible'],'candidates',len(new),'seconds',result['seconds'],flush=True)

def cover(K):
 old=json.loads((B/'mo-332294_M08_order14_certificates.json').read_text())['catalogue'];seeds={(r['width'],r['height'],tuple(r['sizes'])) for r in old};new=set();c=C.Counter()
 for k in range(15,K+1):
  for v in range(max(4,(k+9)//3),(k+3)//2+1):
   for i,ds in enumerate(sequences(k,v)):
    r=json.loads(path(k,v,i).read_text());assert (r['k'],r['v'],r['i'],tuple(r['degrees']))==(k,v,i,ds);new.update((w,h,tuple(s)) for w,h,s in r['candidates']);c.update(r['counts'])
 cat=m.closure(seeds|new,K);S={s for w,h,s in cat};M=max(map(max,S));A=min(max(s) for s in S if 1 in s);bound=2*M
 absent=[p for p in range(2,bound+1) if p*A>bound and all(p%d for d in range(2,math.isqrt(p)+1)) and all(p not in s for s in S)];cap=min(absent)-1 if absent else bound
 scaled={tuple(j*x for x in s) for s in S for j in range(1,cap//max(s)+1)};blocks=sorted({sum(1<<(x-1) for x in s) for s in scaled});first=[cap+1]*(cap+1)
 for s in scaled:
  for x in s:first[x]=min(first[x],max(s))
 missing=0;nodes=0;searched=0;positive=[]
 for n in range(18,cap+1):
  if any(first[x]>n for x in range(1,n+1)):missing+=1;continue
  found,cnt=m.cover(n,blocks);nodes+=cnt;searched+=1
  if found:positive.append(n);print('COVER_CANDIDATE',K,n,flush=True)
 r={'order':K,'new_candidates':len(new),'by_order':dict(C.Counter(len(s) for w,h,s in new)),'primitive':len(S),'M':M,'A':A,'cap':cap,'scaled':len(scaled),'missing':missing,'searched':searched,'nodes':nodes,'positive':positive,'graph_counts':dict(c)}
 (B/f'mo-332294_M09_order{K}_report.json').write_text(json.dumps(r,indent=2)+'\n');print('RESULT',r,flush=True)
if __name__=='__main__':
 k=int(sys.argv[1]);arg=sys.argv[2]
 if arg=='cover':cover(k)
 else:
  v=int(arg);inds=range(len(sequences(k,v))) if sys.argv[3]=='all' else map(int,sys.argv[3:]);stage(k,v,inds)
