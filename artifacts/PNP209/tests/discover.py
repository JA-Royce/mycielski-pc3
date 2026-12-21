"""Heuristic search for two-column identities over F3.
Run with r and D. Each split is justified by alternating around an odd cycle.
The selected four-layer proof is re-established algebraically by Lean.
There is no completeness claim for this heuristic.
"""
from itertools import combinations_with_replacement as powers
import sys,time
r,D=map(int,sys.argv[1:3]); N=2*r
if r<1 or D<3:raise SystemExit("Require r >= 1, D >= 3")
def display(p):
 return " ".join(("+" if v==1 else "-")+("*".join("x"+str(i%r) for i in mons[j]) or "1") for j,v in p)
mons=[s for k in range(D+1) for s in powers(range(N),k)]
idx={x:i for i,x in enumerate(mons)}
B={};q=[[] for i in range(D+1)];log=[];start=time.time()
def mul(f,i):return {idx[tuple(sorted(mons[j]+(i,)))]:v for j,v in f.items()}
def row(s):return {idx[tuple(sorted(k))]:v for k,v in s.items()}
def sub(f,g,a):
 for j,v in g.items():
  b=(f.get(j,0)-v*a)%3
  if b:f[j]=b
  elif j in f:del f[j]
def push(f,h):
 while f:
  p=max(f);a=f[p]
  if p not in B:
   if a==2:f={j:3-v for j,v in f.items()}
   B[p]=f;log.append([h,p]);q[len(mons[p])].append(p)
   if p==0:
    print('found',r,D,len(B),time.time()-start,flush=True)
    print("Odd-cycle rows, with both signs identified:")
    for src,_ in log:
     if src[0]=="split":print(display(src[1]))
    sys.exit()
   break
  sub(f,B[p],a)
for i in range(N):
 push(row({(i,i,i):1,(i,):2}),['f',i])
for i in [r-1,N-1]:
 push(row({(i,i):1,():2}),['z',i])
for i,j in [(0,r)]+[(i,r+i-1) for i in range(1,r)]+[(i-1,r+i) for i in range(1,r)]:
 push(row({(i,i):1,(j,j):1,(i,j):1,():2}),['e',i,j])
while True:
 while any(q[:D]):
  p=next(u for u in q[:D] if u).pop()
  for x in range(N):push(mul(B[p],x),['m',p,x])
 print('saturated',r,D,len(B),time.time()-start,flush=True)
 old=len(B);A={}
 for m in [j for j in mons if not j or j[-1]<r]:
  n=tuple(i+r for i in m)
  f={idx[m]:1};sub(f,{idx[n]:1},2)
  g={idx[m]:1}
  while f:
   p=max(f);a=f[p]
   if p in B:sub(f,B[p],a)
   elif p in A:
    a*=A[p][0][p];sub(f,A[p][0],a);sub(g,A[p][1],a)
   else:A[p]=(f,g);break
  if not f:
   h=['split',list(g.items())]
   push({idx[tuple(i+r for i in mons[j])]:v for j,v in g.items()},h+['y'])
   push(g,h+['x'])
 print('new',len(B)-old,flush=True)
 if old==len(B):
  print('UNKNOWN for this two-column search. No lower bound follows.');break
