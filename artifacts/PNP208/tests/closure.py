"""Exact bounded-degree polynomial calculus over F_3.
Row keys are ordinary commutative monomials. No reduction modulo X^3-X.
Every independent pivot whose degree is strictly below D is scheduled.
A second pass certifies closure on all such pivots, including cancellations.
"""
from family import graph,ROOT
from itertools import combinations_with_replacement as cwr
from collections import Counter,deque
from math import comb
import hashlib,json,sys
def ax(n,E):
    for i in range(n):yield {(i,i,i):1,(i,):2}
    for i,j in E:yield {(i,i):1,(j,j):1,tuple(sorted((i,j))):1,():2}
def shift(row,x):
    return {tuple(sorted(t+x)):c for t,c in row.items()}
def key(t):return (len(t),t)
def solve(k,r,D,save=False):
    n=k*r+1;E=graph(k,r)
    base=list(ax(n,E))
    basis={};q=deque()
    def reduce(row):
        while row:
            p=max(row,key=key)
            if p not in basis:return p
            a=row[p]
            for t,c in basis[p].items():
                v=(row.get(t,0)-a*c)%3
                if v:row[t]=v
                else:del row[t]
        return None
    def push(row):
        p=reduce(row)
        if p is None:return
        if row[p]==2:row={t:3-v for t,v in row.items()}
        basis[p]=row
        if len(p)<D:q.append(p)
    for f in base:
        d=max(map(len,f))
        for l in range(D-d+1):
            for x in cwr(range(n),l):push(shift(f,x))
    static=Counter(map(len,basis))
    while q:
        p=q.popleft()
        for i in range(n):push(shift(basis[p],(i,)))
    dyn=Counter(map(len,basis))
    assert all(reduce(f.copy()) is None for f in base if max(map(len,f))<=D)
    assert all(reduce(shift(row,(i,))) is None for p,row in basis.items() if len(p)<D for i in range(n))
    text=''.join(' '.join(str(row[t])+':'+','.join(map(str,t)) for t in sorted(row,key=key,reverse=True))+'\n' for p in sorted(basis,key=key) for row in [basis[p]])
    if save:(ROOT/'evidence/gm73.basis').write_text(text)
    return dict(k=k,r=r,n=n,edges=len(E),degree=D,columns=comb(n+D,D),
        static_ranks=[static[j] for j in range(D+1)],final_ranks=[dyn[j] for j in range(D+1)],
        one=() in basis,verified_products=sum(v*n for d,v in dyn.items() if d<D),
        terms=sum(map(len,basis.values())),sha256=hashlib.sha256(text.encode()).hexdigest())
if __name__=='__main__':
    for k,r,d in [(5,2,3),(5,2,4),(7,2,4),(7,3,4)]:
        z=solve(k,r,d,sys.argv[-1]=='--save' and (k,r,d)==(7,3,4))
        print(json.dumps(z),flush=True)
