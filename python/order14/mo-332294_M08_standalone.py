#!/usr/bin/env python3
"""Independent graph enumeration and safe rejection by forbidden minors.
All root edges tested with Fraction. Standard library only."""
import collections as C,itertools as I,math,json,time
from pathlib import Path
from fractions import Fraction as F
B=Path(__file__).resolve().parent

def seqs(n,m,lo,hi):
 if n==0:
  if m==0:yield ()
  return
 for d in range(lo,min(hi,m//n)+1):
  if m-d<=(n-1)*hi:
   for s in seqs(n-1,m-d,d,hi):yield (d,)+s

def generate(ds):
 n=len(ds);adj=[0]*n
 def rec(i,d):
  if i==n:
   yield tuple(adj);return
  need=d[i];avail=[j for j in range(i+1,n) if d[j]>0]
  if need>len(avail):return
  forced=[j for j in avail if d[j]==n-i-1]
  if len(forced)>need:return
  opt=[j for j in avail if j not in forced]
  for sel in I.combinations(opt,need-len(forced)):
   nei=(*forced,*sel);dd=list(d);dd[i]=0;mask=0
   for j in nei:dd[j]-=1;adj[j]|=1<<i;mask|=1<<j
   adj[i]|=mask;rem=dd[i+1:];npos=sum(x>0 for x in rem)
   if max(rem,default=0)<npos or npos==0:yield from rec(i+1,dd)
   adj[i]^=mask
   for j in nei:adj[j]^=1<<i
 yield from rec(0,list(ds))

def representatives(n,e,c):
 for ds in seqs(n,2*e,3,n-1):
  perms=[list(I.permutations(g)) for _,g in I.groupby(range(n),key=lambda i:ds[i])];seen=set();count=0
  for a in generate(ds):
   count+=1
   if a in seen:continue
   c['unlabelled']+=1;edges=[(i,j) for i in range(n) for j in range(i+1,n) if a[i]>>j&1]
   for p in I.product(*perms):
    p=sum(p,());adj=[0]*n
    for i,j in edges:adj[p[i]]|=1<<p[j];adj[p[j]]|=1<<p[i]
    seen.add(tuple(adj))
   full=(1<<n)-1
   if any(sum((a[i]&(full^q)).bit_count() for i in range(n) if q>>i&1)<3 for q in range(1,full,2)):continue
   bad=False
   for i in range(n):
    allowed=full^(1<<i);reached=allowed&-allowed
    while True:
     new=reached
     for j in range(n):
      if reached>>j&1:new|=a[j]&allowed
     if new==reached:break
     reached=new
    if reached!=allowed:bad=True;break
   if bad:continue
   if forbidden_minor(a):c['minor_reject']+=1;continue
   c['admissible']+=1;yield a
  assert len(seen)==count,(ds,len(seen),count)
  c['degree_sorted_labelled']+=count

def edges(a):
 return [(i,j) for i in range(len(a)) for j in range(i+1,len(a)) if a[i]>>j&1]

def forbidden_minor(a):
 """Reject ONLY graphs with an explicit K5 or K3,3 minor.
 Edge contraction suffices, as unused vertices/edges may be ignored.
 The recursion works on simple graphs and reduces vertex count."""
 n=len(a)
 for vs in I.combinations(range(n),5):
  if all(a[i]>>j&1 for i,j in I.combinations(vs,2)):return True
 for vs in I.combinations(range(n),6):
  for extra in I.combinations(vs[1:],2):
   left=(vs[0],)+extra;right=tuple(i for i in vs if i not in left)
   if all(a[i]>>j&1 for i in left for j in right):return True
 if n<=5:return False
 for i,j in edges(a):
  # Merge j into i; keep all other vertices and remove loops/parallel edges.
  pos=[v if v<j else v-1 for v in range(n)];pos[j]=i
  q=[0]*(n-1)
  for u,v in edges(a):
   x,y=pos[u],pos[v]
   if x!=y:q[x]|=1<<y;q[y]|=1<<x
  if forbidden_minor(tuple(q)):return True
 return False

def linear(A,b):
 a=[[F(x) for x in row]+[F(y)] for row,y in zip(A,b)]
 for i in range(len(a)):
  pivot=next(j for j in range(i,len(a)) if a[j][i]);a[i],a[pivot]=a[pivot],a[i]
  z=a[i][i];a[i]=[x/z for x in a[i]]
  for j in range(len(a)):
   if j!=i and a[j][i]:
    z=a[j][i];a[j]=[x-z*y for x,y in zip(a[j],a[i])]
 return [row[-1] for row in a]

def electric(g,s,t):
 inner=[i for i in range(len(g)) if i not in (s,t)]
 L=[[g[i].bit_count() if i==j else -int(g[i]>>j&1) for j in inner] for i in inner];b=[int(g[i]>>t&1) for i in inner];v=linear(L,b)
 u={s:F(0),t:F(1),**dict(zip(inner,v))};d=[abs(u[i]-u[j]) for i,j in edges(g) if {i,j}!={s,t}]
 if 0 in d or len(set(d))!=len(d):return
 h=math.lcm(*(z.denominator for z in d));S=tuple(sorted(int(z*h) for z in d));w=h*sum(u[j] for j in range(len(g)) if j!=t and g[s]>>j&1);assert w.denominator==1;w=int(w)
 assert math.gcd(*S)==1 and sum(k*k for k in S)==w*h
 if max(S)>=min(w,h):return
 return min(w,h),max(w,h),S
def closure(seeds,K):
 out=set()
 def add(w,h,S):
  w,h=sorted((w,h));S=tuple(sorted(S));key=(w,h,S)
  if key in out:return
  assert math.gcd(*S)==1 and sum(k*k for k in S)==w*h
  out.add(key)
  if len(S)>=K:return
  if w not in S:add(w,h+w,S+(w,))
  if h not in S:add(w+h,h,S+(h,))
 for w,h,S in seeds:
  if len(S)<=K:add(w,h,S)
 return out

def cover(n,blocks):
 # Unbounded exhaustive recursion, no timeout. Every branch removes a block.
 full=(1<<n)-1;by=[[] for _ in range(n)]
 for b in blocks:
  if b&full!=b or b==full:continue
  q=b
  while q:
   i=q&-q;q^=i;by[i.bit_length()-1].append(b)
 seen=set();nodes=0
 def dfs(r):
  nonlocal nodes
  if r==0:return True
  if r in seen:return False
  nodes+=1;q=r;best=None
  while q:
   i=q&-q;q^=i;opts=[b for b in by[i.bit_length()-1] if b&r==b]
   if not opts:seen.add(r);return False
   if best is None or len(opts)<len(best):best=opts
  if any(dfs(r^b) for b in best):return True
  seen.add(r);return False
 return dfs(full),nodes

def main():
 allnew=set();report={}
 for k in range(2,15):
  c=C.Counter();new=set();start=time.monotonic()
  for n in range(max(4,(k+9)//3),(k+3)//2+1):
   for g in representatives(n,k+1,c):
    for s,t in edges(g):
     c['rooted_label_choices']+=1;x=electric(g,s,t)
     if x is not None:new.add(x);c['accepted_root_choices']+=1
  allnew|=new;c['unique_candidates']=len(new);report[k]=dict(c);print(k,dict(c),'seconds',round(time.monotonic()-start,3),flush=True)
 # If all nonspanning orders <9 are empty, a minimum-order nontrivial tiling
 # cannot have a spanning square either, by splitting at that square.
 assert all(len(s)>=9 for w,h,s in allnew)
 result={}
 for K in (12,13,14):
  cat=closure(allnew,K);S={s for w,h,s in cat};M=max(map(max,S));m1=min(max(s) for s in S if 1 in s);bound=2*M
  primes=[p for p in range(2,bound+1) if p*m1>bound and all(p%d for d in range(2,math.isqrt(p)+1)) and all(p not in s for s in S)]
  cap=min(primes)-1 if primes else bound
  scaled={tuple(j*k for k in s) for s in S for j in range(1,cap//max(s)+1)}
  blocks=sorted({sum(1<<(k-1) for k in s) for s in scaled});first=[cap+1]*(cap+1)
  for s in scaled:
   for k in s:first[k]=min(first[k],max(s))
  missing=0;nodes=0;searched=0
  for n in range(18,cap+1):
   if any(first[k]>n for k in range(1,n+1)):missing+=1;continue
   found,c=cover(n,blocks);assert not found,(K,n);nodes+=c;searched+=1
  result[K]={'catalogue':len(S),'M':M,'A':m1,'absent_prime':cap+1 if primes else None,'cap':cap,'scaled':len(scaled),'missing':missing,'searched':searched,'nodes':nodes}
  print('EXCLUDED',K,result[K],flush=True)
 print('SUCCESS',flush=True)
 (B/'mo-332294_M08_standalone_results.json').write_text(json.dumps({'graphs':report,'cover':result},indent=2)+'\n')
if __name__=='__main__':main()
