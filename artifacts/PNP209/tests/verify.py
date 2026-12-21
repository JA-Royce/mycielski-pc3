"""Exact, solver-free replay on the received formulas and the 30-row design."""
from pathlib import Path
from itertools import product
from collections import Counter
import re,json,random,sys
from detect import read,canon,need,decomposition
import squares,rect
from core import narrow,thin,dimacs
from make_raw import write
R=Path(__file__).resolve().parents[1]
P=R/'data'
def get(f):return json.loads((P/f).read_text())
def check():
    raw=(P/'shift9.cnf').read_bytes()
    n,C=read(raw);need((n,len(C))==(230,771))
    cert=get('boxes.json')
    need(rect.detect(raw)==cert and rect.verify(raw,cert))
    B=get('narrow.json');need(narrow(cert['boxes'])==B)
    v,E,F=thin(raw,cert,B)
    need((len(v),len(E),len(F))==(19,39,214))
    need(dimacs(230,F).encode()==(P/'core.cnf').read_bytes())
    need(write()==(R.parents[1]/'Lean/Raw209.lean').read_text())
    N=squares.adjlist(raw,cert)
    need(squares.negative(N)==None and sum(1 for _ in squares.quads(N))==126)
    print('230 variables, 771 clauses. All 126 square equations consistent.')
    need(len(set(C))==len(C) and set(F)<=set(C))
    bits=(P/'private214.tsv').read_text().splitlines()
    need(len(bits)==214)
    for j,line in enumerate(bits):
        index,w=line.split();need(int(index)==j+1 and len(w)==n and set(w)<={'0','1'})
        fail=[a for a,c in enumerate(F) if not any((w[abs(x)-1]=='1')==(x>0) for x in c)]
        need(fail==[j])
    print('Two overlapping chains. 19 vertices, 39 edges, 214 clauses. All 214 private assignments checked.')
    # Check weight incidence, independent of the optimizer.
    L=get('map.json');labels=L['labels'];edges=L['edges']
    need(len(labels)==33 and edges==[e[:2] for e in cert['arcs']])
    need(all(labels[a][1]==labels[b][0] for a,b in edges))
    w=[0,0,0,6,6,6,7,7,8,9,12,12,13,14,18,18,19,19,20,21,23,23,24,25,27,27,28,28,30,30,30,32,32,32]
    e=[(7,20),(7,21),(8,23),(8,24),(8,24),(8,25),(8,25),(9,27),(9,28),(12,20),(12,21),(13,23),(13,24),(13,24),(13,25),(13,25),(14,27),(14,28),(18,24),(18,25)]
    need(len(w)==34 and set(w)==set(v) and len(e)==20 and set(e)<=set(tuple(a[:2]) for a in E))
    hist=Counter()
    for p in product(range(4),repeat=7):
        sig=(3,)+p+(0,)
        Z=[int((sig[i]&~sig[j])==0) for i,j in labels]
        cost=sum(Z[i] for i in w)+sum(Z[i]*Z[j] for i,j in e)
        hist[cost]+=1
    need(min(hist)==12 and sum(hist.values())==4**7)
    print('Minimum weighted cost 12, active signatures',hist[12],'of',4**7)
    rows=[]
    for line in (P/'balance.tsv').read_text().splitlines():
        s,x=line.split()
        need(x=='1' and len(s)==33 and set(s)<={'0','1','2'})
        rows.append(s)
    packed=list(map(int,re.search(r'def packed : List Nat := \[([^\]]*)\]',(R.parents[1]/'Lean/Upper209.lean').read_text()).group(1).split(',')))
    need([int(s[::-1],3) for s in rows]==packed)
    rows+= [s.translate(str.maketrans('12','21')) for s in rows]
    need(len(rows)==60 and all(Counter(s[i] for s in rows)=={'0':20,'1':20,'2':20} for i in range(33)))
    def law(x):return Counter(tuple(i for i,t in enumerate(s) if t==x) for s in rows)
    need(law('1')==law('2'))
    for s in rows:need(all(s[i]!=s[j] or s[i]=='0' for i,j in edges))
    freq=[sum(s[i]==s[j]=='0' for s in rows) for i,j in edges]
    need(max(freq)==2)
    print('60 rows. Per-vertex counts 20/20/20. Identical full-set marginals. Edge histogram',dict(Counter(freq)))
    randomizer=random.Random(209)
    for it in range(100):
        names=list(range(1,n+1));randomizer.shuffle(names)
        K=[]
        for c in C:
            row=[names[abs(t)-1]*(1 if t>0 else -1) for t in c];randomizer.shuffle(row);K.append(row)
        randomizer.shuffle(K);raw1=dimacs(n,K).encode()
        w=rect.detect(raw1);need(w and rect.verify(raw1,w))
    # Reconstruct a 3-colorable control with one necessary clause deleted.
    for i in [0,1,len(F)//2,len(F)-1]:
        need(not rect.detect(dimacs(n,F[:i]+F[i+1:]).encode()))
    m=get('boxes.json');m['boxes'][0][0]=[]
    try:rect.verify(raw,m)
    except ValueError:pass
    else:raise AssertionError('invalid certificate admitted')
    print('100 renamings and clause/literal permutations, four deletion controls and a corrupt certificate checked.')
if __name__=='__main__':check()
