#!/usr/bin/env python3
"""Produce 286 ordinary pair products. Reflection of the underlying GM graph gives the other half."""
from itertools import combinations
import json
from math import factorial, comb
raw=comb(13,10)*factorial(10)//(2**5*factorial(5))
assert raw==270270
def stack(B):
    opened=[]
    pairs=[]
    for i in range(13):
        if i not in B:opened.append(i)
        elif not opened:return None
        else:pairs.append((opened.pop(),i))
    return tuple(sorted(pairs))
def reflect(p):
    return tuple(sorted((12-b,12-a) for a,b in p))
S=set()
for B in combinations(range(13),5):
    p=stack(B)
    if p is not None:
        assert tuple(sorted(b for a,b in p))==B
        assert len({v for edge in p for v in edge})==10
        S.add(p)
assert len(S)==572
assert all(reflect(p) in S and reflect(p)!=p for p in S)
T=sorted(p for p in S if p<reflect(p))
assert len(T)==286 and S==set(T)|set(map(reflect,T))
data=dict(raw_matchings=raw,N=13,base_columns=[0,1],edge_indices="0..12 in walk order",
          walk=["o","0:5","1:4","0:3","1:2","0:1","1:0","0:0","1:1","0:2","1:3","0:4","1:5","o"],
          reflection="i -> 12-i, swap pair ends",basis=len(S),orbits=len(T),representatives=T)
print(json.dumps(data,separators=(',',':')))

