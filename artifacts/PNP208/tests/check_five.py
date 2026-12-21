"""Independent verifier of a degree-5 refutation; no external CAS or solver.
The trace records the source/variable and the expected pivot after elimination.
Each multiplication has degree <= 5 BEFORE any reduction. Field relations
are ordinary axioms. No monomial exponents are truncated.
"""
from pathlib import Path
from collections import Counter
from family import graph,ROOT
import sys,hashlib

def verify(k,r,path):
    n=k*r+1
    edges=sorted((max(i,j),min(i,j)) for i,j in graph(k,r))
    assert len(edges)==len(set(edges))==2*k*r
    rows=[{}];piv={};degrees=Counter();subs=0
    def key(m):
        x=0
        for a in m:x=x*32+a+1
        return x
    for nr,line in enumerate(path.read_text().splitlines(),1):
        src,x,want=map(int,line.split())
        assert src!=0 and -(len(edges)+n)<=src<nr
        if src<0:
            assert x==0
            if -src<=n:
                i=-src-1
                f={(i,i,i):1,(i,):2}
            else:
                i,j=edges[-src-n-1]
                f={(i,i):1,(j,i):1,(j,j):1,():2}
        else:
            assert 1<=x<=n and all(len(m)<=4 for m in rows[src])
            f={tuple(sorted((*m,x-1))):v for m,v in rows[src].items()}
        assert f and all(len(m)<=5 for m in f)
        while f:
            a=max(f,key=lambda u:(len(u),u))
            if a not in piv:break
            c=f[a];subs+=1
            for m,v in rows[piv[a]].items():
                z=(f.get(m,0)-c*v)%3
                if z:f[m]=z
                else:f.pop(m)
        assert f and key(a)==want
        if f[a]==2:f={m:3-v for m,v in f.items()}
        assert f[a]==1 and a not in piv
        degrees[len(a)]+=1;rows.append(f);piv[a]=nr
    assert rows[-1]=={():1}
    print('GM',k,r,'trace',hashlib.sha256(path.read_bytes()).hexdigest())
    print('rows',len(rows)-1,'linear eliminations',subs,'pivot degrees',sorted(degrees.items()))
    print('maximum unreduced degree 5, final polynomial 1, verified')
if __name__=='__main__':
    verify(7,3,ROOT/'evidence/degree5.trace')
