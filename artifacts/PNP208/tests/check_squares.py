"""Tests of the square certificate and the limit exemplified by a shift graph."""
from family import graph,cnf,dimacs,ROOT
from detect import detect,recover,read
from squares import classify,check,negative,quads,adjlist,coloring
from itertools import combinations
from pathlib import Path
import json,random,sys
rng=random.Random(208)
def shuffled(n,C):
    P=list(range(1,n+1));rng.shuffle(P)
    C=[list(c) for c in C];rng.shuffle(C)
    for c in C:
        rng.shuffle(c)
        for j,x in enumerate(c):c[j]=(1 if x>0 else -1)*P[abs(x)-1]
    return dimacs(n,C)
def shift(n):
    # Remove all degree-0/1 vertices. This preserves non-three-colourability.
    V=list(combinations(range(n),2))
    while True:
        W=[(a,b) for a,b in V if sum(b==c or d==a for c,d in V)>=2]
        if V==W:break
        V=W
    return V,[(i,j) for i,(a,b) in enumerate(V) for j,(c,d) in enumerate(V) if b==c]

def main():
    out=ROOT/'evidence'
    save='--save' in sys.argv
    counts={'UNSAT':0,'SAT':0}
    for k in range(3,18):
        for r in range(2,9):
            n=r*k+1;E=graph(k,r)
            C,core=cnf(n,E)
            for L in (C,[C[i] for i in core]):
                raw=shuffled(2*(n+len(E)),L)
                cert=classify(raw)
                expected='UNSAT' if k%2 else 'SAT'
                assert cert['status']==expected and check(raw,cert),(k,r,expected)
                counts[expected]+=1
                if k%2:
                    bad={**cert,'squares':cert['squares'][:-1]}
                    try:check(raw,bad)
                    except ValueError:pass
                    else:raise AssertionError('lost square undetected')
    print('shuffled, 3<=k<=17, 2<=r<=8, both encodings',counts)
    for k,r in [(5,2),(7,3),(9,4),(8,3),(31,12)]:
        n=k*r+1;E=graph(k,r);C,_=cnf(n,E)
        raw=dimacs(2*(n+len(E)),C)
        cert=classify(raw);assert check(raw,cert)
        print(k,r,n,len(E),len(C),cert['status'],len(cert.get('squares',[])),'squares in certificate')
        if save and k<10:
            (out/('gm%d-%d.cnf'%(k,r))).write_bytes(raw)
            (out/('gm%d-%d.json'%(k,r))).write_text(json.dumps(cert,indent=1)+'\n')
    V,E=shift(9)
    C,_=cnf(len(V),E)
    raw=dimacs(2*(len(V)+len(E)),C)
    N=adjlist(raw,recover(*read(raw)))
    assert not negative(N) and not coloring(N)
    assert classify(raw)['status']=='UNKNOWN'
    assert all(sum(i>j for i,j in zip(q,q[1:]+q[:1]))==2 for q in quads(N))
    print('shift(9) 2-core',len(V),len(E),len(C),'squares',len(list(quads(N))),'detector UNKNOWN')
    if save:
        (out/'shift9.cnf').write_bytes(raw)
        (out/'shift9.json').write_text(json.dumps(dict(labels=V,edges=E),indent=1)+'\n')
    if '--independent' in sys.argv:
        from check_cnf import sat
        assert not sat(raw)
        print('CaDiCaL shift9.cnf UNSAT')
if __name__=='__main__':main()
