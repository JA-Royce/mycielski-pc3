"""Check the subspace certificate without running the closure search.
Monomials are encoded by a different integer order key from closure.py.
An upper bound on the span of derivable polynomials suffices for this check.
"""
from pathlib import Path
from collections import Counter
import hashlib
from itertools import chain
root=Path(__file__).resolve().parents[1]
V=range(22)
def enc(m):
    r=0
    for x in sorted(m):
        assert x in V
        r=23*r+x+1
    return r

def check():
    b={}
    def member(row):
        while row:
            p=max(row)
            assert p in b
            lead=row[p]
            for m,c in b[p]:
                v=(row.get(m,0)-lead*c)%3
                if v:row[m]=v
                else:row.pop(m)
    f=root/'evidence/gm73.basis'
    assert hashlib.sha256(f.read_bytes()).hexdigest()=='0508e184196c0195c48c65c30d154cf92218420ce6e88656ae15da403ec5f482'
    low=[]
    for line in f.read_text().splitlines():
        terms=[]
        for term in line.split():
            c,_,m=term.partition(':')
            m=tuple(int(x) for x in m.split(',') if x)
            assert c in ('1','2') and len(m)<=4
            terms.append((m,int(c)))
        col=[enc(m) for m,c in terms]
        assert col==sorted(set(col),reverse=True) and col[0] not in b and col[0]>0 and terms[0][1]==1
        b[col[0]]=[(enc(m),c) for m,c in terms]
        if len(terms[0][0])<4:low.append(terms)
    edges=[]
    for i in V:
        member({enc((i,i,i)):1,enc((i,)):2})
        for j in range(i):
            adj=(i==21 and j>=14) or (i<21 and (i-j)%7 in (1,6) and (i<7 or i//7-j//7==1))
            if adj:
                edges.append((i,j))
                member({enc((i,i)):1,enc((i,j)):1,enc((j,j)):1,0:2})
    assert len(edges)==42
    for row in low:
        for j in V:member({enc(m+(j,)):c for m,c in row})
    assert 0 not in b
    print('F3, GM(7,3), degree 4: 22 field axioms, 42 edge axioms verified')
    print(len(b),'distinct pivots;',len(low),'low pivots;',22*len(low),'products verified; 1 outside closed span')
if __name__=='__main__':check()
