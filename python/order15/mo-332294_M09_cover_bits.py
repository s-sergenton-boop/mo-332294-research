#!/usr/bin/env python3
"""Exact cover with bitsets of candidate rows; bounded trials report unknown.
Input is the superset of scaled electrical candidates from the M09 stages.
"""
import json,sys,bisect,time
from pathlib import Path
B=Path(__file__).resolve().parent
S=sorted(map(tuple,json.loads((B/'mo-332294_M09_order15_scaled.json').read_text())),key=lambda s:(max(s),s));maxima=[max(s) for s in S];mask=[sum(1<<(k-1) for k in s) for s in S];cap=max(maxima);by=[0]*cap
for j,s in enumerate(S):
 for k in s:by[k-1]|=1<<j
conflicts={}
class Budget(Exception):pass
def solve(n,maxnodes=100000,seconds=0.5):
 start=time.monotonic();nodes=0;seen=set();eligible=(1<<bisect.bisect_right(maxima,n))-1;full=(1<<n)-1
 order=sorted(range(n),key=lambda i:(eligible&by[i]).bit_count())
 def dfs(rem,avail):
  nonlocal nodes
  if not rem:return ()
  if rem in seen:return None
  nodes+=1
  if nodes>maxnodes or (nodes&63==0 and time.monotonic()-start>seconds):raise Budget
  best=0;cnt=len(S)+1
  for i in order:
   if not (rem>>i)&1:continue
   opts=avail&by[i];c=opts.bit_count()
   if not c:seen.add(rem);return None
   if c<cnt:best=opts;cnt=c
   if cnt==1:break
  while best:
   b=best&-best;best^=b;j=b.bit_length()-1
   if j not in conflicts:
    x=0
    for k in S[j]:x|=by[k-1]
    conflicts[j]=x
   assert rem&mask[j]==mask[j]
   r=dfs(rem^mask[j],avail&~conflicts[j])
   if r is not None:return (j,)+r
  seen.add(rem);return None
 try:r=dfs(full,eligible);status='impossible' if r is None else 'cover_candidate'
 except Budget:r=None;status='unknown'
 result={'n':n,'status':status,'nodes':nodes,'seconds':round(time.monotonic()-start,6)}
 if r is not None:
  assert sorted(k for j in r for k in S[j])==list(range(1,n+1));result['cover']=[S[j] for j in r]
 return result
if __name__=='__main__':
 lo,hi=map(int,sys.argv[1:3]);src=json.loads((B/'mo-332294_M09_order15_partial.json').read_text());ns=[n for n in src['survivors'] if lo<=n<=hi];out=B/f'mo-332294_M09_cover_{lo}_{hi}.jsonl';start=time.monotonic();counts={}
 with out.open('w') as f:
  for n in ns:
   r=solve(n);f.write(json.dumps(r)+'\n');f.flush();counts[r['status']]=counts.get(r['status'],0)+1
   if r['status']!='impossible':print(r,flush=True)
   if time.monotonic()-start>11:break
 print('SUMMARY',lo,hi,counts,'seconds',round(time.monotonic()-start,3),flush=True)
