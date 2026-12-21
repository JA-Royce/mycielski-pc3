#!/usr/bin/env python3
"""Exact strict PC closure on ONE signed cycle. No whole-graph lower bound."""
from itertools import combinations
from collections import deque
from collections import Counter
from time import monotonic
import json, sys
N=13
D=int(sys.argv[1]) if len(sys.argv)>1 else 7
start=monotonic()
def info(*a):
    print(round(monotonic()-start,2),*a,file=sys.stderr,flush=True)
M=sorted((x for x in range(1<<N) if x.bit_count()<=D),key=lambda x:(x.bit_count(),x))
at={x:i for i,x in enumerate(M)}
bound=sum(m.bit_count()<D for m in M)
B=[None]*len(M)
todo=deque()
def add(a,b,c,d):
    return ((a&~(c|d))|(c&~(a|b))|(b&d),
            (b&~(c|d))|(d&~(a|b))|(a&c))
for i in range(3):
  for j in range(3):
    u,v=add(int(i==1),int(i==2),int(j==1),int(j==2))
    assert u+v*2==(i+j)%3
def rem(a,b,fill=False):
    while a|b:
        i=max(a.bit_length(),b.bit_length())-1
        row=B[i]
        if row is None:
            if fill:
                if a.bit_length()<=i:a,b=b,a
                B[i]=(a,b)
                if i<bound:todo.append(i)
            return a,b
        c,d=row
        if a.bit_length()>i: c,d=d,c
        a,b=add(a,b,c,d)
    return 0,0
shift=[[1<<at[m^(1<<j)] for m in M[:bound]] for j in range(N)]
def bits(z):
    while z:
        i=z.bit_length()-1
        yield i
        z ^= 1<<i
def mult(z,S):
    return sum(S[i] for i in bits(z))
def close():
    while todo:
        i=todo.popleft()
        a,b=B[i]
        for S in shift:
            rem(mult(a,S),mult(b,S),True)
def dim():
    return sum(b is not None for b in B)
def ranks():
    return [sum(m.bit_count()==i and B[j] is not None for j,m in enumerate(M)) for i in range(D+1)]
def poly(pairs):
    # Expand product of pair differences in the free squarefree basis.
    p={0:1}
    for i,j in pairs:
        v={}
        for m,s in p.items():
            assert not m & ((1<<i)|(1<<j))
            v[m|(1<<i)]=s
            v[m|(1<<j)]=-s
        p=v
    return tuple(sum(1<<at[m] for m,s in p.items() if s==sign) for sign in [1,-1])
def gen():
    for top in combinations(range(N),5):
        lower=[i for i in range(N) if i not in top][:5]
        if all(a<b for a,b in zip(lower,top)):
            yield list(zip(lower,top))
targets=list(gen())
assert len(targets)==572
data=dict(n=N,degree=D,columns=len(M),cases=[])
def test(tag):
    d=dim()
    stat=ranks()
    yes,hit=0,None
    refute=rem(1,0)==(0,0)
    for p in targets:
        if rem(*poly(p))==(0,0):yes+=1
        elif hit is None:hit=p
    assert not todo
    orig=B[:]
    for p in targets:rem(*poly(p),True)
    rank=dim()-d
    B[:]=orig
    todo.clear()
    row=dict(inputs=tag,pivot_count=d,pivots_by_degree=stat,refutes=refute,
             generators=572,derived_generators=yes,residual_rank=rank,
             first_survivor_0_based=hit)
    data['cases'].append(row)
    info(row)
for s in range(1,min(D,N)+1,2):
    rem(sum(1<<j for j,x in enumerate(M) if x.bit_count()==s),0,True)
    close()
    test(list(range(1,s+1,2)))
print(json.dumps(data,indent=2))

