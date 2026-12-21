#!/usr/bin/env python3
"""Independent sparse check of the static degree-5 space, field F3.
Uses no reducer or representation from local13.py."""
from itertools import combinations
from math import comb
from json import dumps
def terms(h):
    return [sum(2**j for j in a) for a in combinations(range(13),h)]
def insert(M,D):
    D=D.copy()
    while D:
        x=min(D)
        scale=D[x]
        if x not in M:
            M[x]={z:(t*scale)%3 for z,t in D.items()}
            return True
        for z,t in M[x].items():
            c=(D.get(z,0)-scale*t)%3
            if c:D[z]=c
            else:D.pop(z,None)
    return False
def straight():
    for lower in combinations(range(13),5):
        upper=[i for i in range(13) if i not in lower][:5]
        if not all(a<b for a,b in zip(upper,lower)):continue
        t={0:1}
        for a,b in zip(upper,lower):
            t={m+2**v:(s*c)%3 for v,s in ((a,1),(b,2)) for m,c in t.items()}
        yield list(zip(upper,lower)),t
W={}
for j in (1,3,5):
    for s in range(6-j):
        for x in terms(s):
            insert(W,{x^y:1 for y in terms(j)})
old=len(W)
assert old==sum(comb(13,i) for i in range(5))
P={}
ans=[]
elided=[]
for pairs,row in straight():
    assert insert(P,row)
    if insert(W,row):
        ans.append(pairs)
    else:
        elided.append(pairs)
assert not insert(P,{x:1 for x in terms(5)})
assert len(P)==572 and len(ans)==571 and len(elided)==1
assert len(W)==old+571
print(dumps(dict(degree=5,W=old,pair_space=len(P),total=len(W),remaining=len(ans),
                 dropped=elided,indices="0..12 in oriented cycle order",
                 representatives=ans),separators=(',',':')))

