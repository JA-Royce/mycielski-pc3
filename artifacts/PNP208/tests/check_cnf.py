"""Independent DIMACS checks with python-sat, plus reproducible stress tests."""
import sys,random,hashlib
from pathlib import Path
from collections import Counter
from pysat import __version__
from pysat.formula import CNF
from pysat.solvers import Solver
from family import graph,cnf,dimacs,ROOT
from detect import detect,verify
r=random.Random(208)
def rename(raw):
    nn,C=parsed(raw)
    P=list(range(1,nn+1));r.shuffle(P);r.shuffle(C)
    for c in C:
        r.shuffle(c)
        for i,x in enumerate(c):c[i]=(1 if x>0 else -1)*P[abs(x)-1]
    return dimacs(nn,C)
def parsed(raw):
    f=CNF(from_string=raw.decode())
    return f.nv,f.clauses
def sat(raw):
    with Solver(name='cadical195',bootstrap_with=parsed(raw)[1]) as s:return s.solve()
def main():
    print('python-sat',__version__,'cadical195 seed=208')
    F=(ROOT/'proof/ColorPair207.cnf').read_bytes()
    H=(ROOT/'evidence/core111.cnf').read_bytes()
    for label,x in [('original',F),('core',H)]:
        n,C=parsed(x)
        assert n==62 and not sat(x) and detect(x)
        print(label,n,len(C),'CaDiCaL UNSAT, detector UNSAT')
    n,C=parsed(F)
    rows=(ROOT/'evidence/private111.tsv').read_text().splitlines()[1:]
    sub=[]
    for row in rows:
        i,bits=row.split(); i=int(i)
        assert len(bits)==62 and set(bits)<={'0','1'}
        fail=[j for j,c in enumerate(C,1) if not any((x>0)==(bits[abs(x)-1]=='1') for x in c)]
        assert fail==[i]
        sub.append(C[i-1])
        subraw=dimacs(n,C[:i-1]+C[i:])
        assert sat(subraw) and detect(subraw) is None
    assert len(rows)==len({tuple(c) for c in sub})==111 and parsed(H)[1]==sub
    print('111 private models each violate precisely the designated original clause')
    print('111 full-CNF single deletions each SAT and detector UNKNOWN')
    for x in [F,H]:
        for _ in range(100):
            y=rename(x);w=detect(y)
            assert w and verify(y,w)
            w['closed_odd_walk'].pop()
            try: verify(y,w)
            except ValueError:pass
            else:raise AssertionError('damaged certificate accepted')
    print('200 relabelled instances detected, 200 damaged certificates rejected')
    for k,l,count in [(5,2,1),(7,2,1),(9,2,1),(15,2,1),(31,2,1),(51,2,1),(6,2,0),(8,2,0),(7,3,0),(9,4,0)]:
        e=graph(k,l);n=k*l+1;C,J=cnf(n,e)
        for L in [C,[C[i] for i in J]]:
            y=rename(dimacs(2*(n+len(e)),L))
            w=detect(y)
            assert bool(w)==bool(count) and sat(y)==(k%2==0)
        print('GM(%d,%d)'%(k,l),'both encodings',n,len(e),'detector',('UNSAT' if w else 'UNKNOWN'),'solver',('UNSAT' if k%2 else 'SAT'))
    scans=0;hits=0
    for k in range(4,13):
        for _ in range(45):
            E=[(i,j) for i in range(k) for j in range(i) if r.random()<0.5]
            C,J=cnf(k,E);L=r.choice([C,[C[i] for i in J]])
            y=rename(dimacs(2*(k+len(E)),L))
            w=detect(y);scans+=1
            if w:
                assert not sat(y) and verify(y,w);hits+=1
    print('random graphs',scans,'detected',hits,'false positives',0)
if __name__=='__main__':main()
