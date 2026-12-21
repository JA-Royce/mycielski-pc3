"""Small biclique certificates on unlabelled CNF instances. No SAT solver used."""
from itertools import combinations
from pathlib import Path
import json,sys
from detect import read,recover,decomposition,need

def search(adj, n):
    vs=set(range(n));N=[set() for _ in vs]
    for u,v in adj:N[u].add(v)
    def common(T):
        z=vs.copy()
        for v in T:z.intersection_update(N[v])
        return frozenset(z)
    # Close singletons and pairs. We need only candidates, not all maximal bicliques.
    boxes=set()
    for i in [1,2]:
        for t in combinations(range(n),i):
            R=common(t)
            if R:
                L=common(R);boxes.add((L,R));boxes.add((R,L))
    boxes=sorted(boxes,key=lambda p:(-len(p[0])*len(p[1]),sorted(p[0]),sorted(p[1])))
    A=[{j for j,(p,q) in enumerate(boxes) if p&r or q&l} for l,r in boxes]
    def dfs(chain,can):
        if len(chain)==7:return [[sorted(l),sorted(r)] for l,r in (boxes[i] for i in chain)]
        while len(can)+len(chain)>=7:
            i=min(can);can.remove(i)
            w=dfs(chain+[i],can&A[i])
            if w:return w
    return dfs([],set(range(len(A))))

def verify(raw,cert):
    adj=decomposition(raw,cert)
    B=cert['boxes'];need(len(B)==7)
    for l,r in B:
        need(l and r and all((u,v) in adj for u in l for v in r))
    for (l,r),(p,q) in combinations(B,2):need(set(l)&set(q) or set(r)&set(p))
    return True

def detect(raw):
    try:
        cert=recover(*read(raw))
        cert['boxes']=search(decomposition(raw,cert),len(cert['bits']))
        if cert['boxes'] and verify(raw,cert):return cert
    except (ValueError, KeyError, IndexError):pass
    return None
if __name__=='__main__':
    raw=Path(sys.argv[1]).read_bytes()
    if len(sys.argv)==2:
        c=detect(raw);print(json.dumps(c) if c else 'UNKNOWN')
    else:print('UNSAT' if verify(raw,json.loads(Path(sys.argv[2]).read_text())) else 'UNKNOWN')
