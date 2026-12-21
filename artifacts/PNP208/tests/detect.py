"""Read an unlabelled DIMACS formula. Emit a checkable obstruction or UNKNOWN.
No variable order, sign flip, vertex order, k, edge order or decomposition is
supplied as advice. We handle permutations, not literal complementation.
The detector is deliberately incomplete. It only accepts instances whose
entire clause multiset can be reconstructed in the supported syntax.
"""
from collections import Counter, defaultdict, deque
from pathlib import Path
from itertools import combinations
import json, sys

def need(test):
    if not test: raise ValueError("unsupported instance or invalid certificate")

def read(raw):
    header=None
    clauses=[]; c=[]
    for line in raw.decode('ascii').splitlines():
        z=line.split()
        if not z or z[0]=='c': continue
        if z[0]=='p':
            need(header is None and len(z)==4 and z[1]=='cnf')
            header=tuple(map(int,z[2:]));continue
        need(header is not None)
        for token in z:
            x=int(token)
            if x:
                need(abs(x)<=header[0]);c.append(x)
            else: clauses.append(tuple(c));c=[]
    need(not c and header and header[1]==len(clauses) and header[0]>0)
    return header[0],clauses

def canon(C):
    return Counter(tuple(sorted(c)) for c in C)

def decomposition(raw,cert):
    # The verifier uses the proposed decomposition, never the recognition heuristic.
    n,C=read(raw);V=cert['bits'];E=cert['arcs']
    pins=V+[e[2:] for e in E]
    need(len(pins)*2==n and all(len(p)==2 for p in pins))
    need(sorted(x for p in pins for x in p)==list(range(1,n+1)))
    full=cert['syntax']=='full'
    need(full or cert['syntax']=='thin')
    rebuilt=list(pins);adj=set()
    for i,j,d0,d1 in E:
        need(0<=i<j<len(V) and (i,j) not in adj)
        adj.add((i,j));adj.add((j,i))
        for a,b,d in zip(V[i],V[j],(d0,d1)):
            rebuilt.extend([(a,b,-d),(-a,-b,-d)])
            if full:rebuilt.extend([(a,-b,d),(-a,b,d)])
    need(canon(C)==canon(rebuilt))
    return adj

def verify(raw,cert):
    adj=decomposition(raw,cert)
    a,W=cert['apex'],cert['closed_odd_walk']
    need(len(W)%2==1)
    for (u,b),(v,q) in zip(W,W[1:]+W[:1]):
        need(all(e in adj for e in ((b,a),(u,v),(u,q),(b,v))))
    return True

def recover(n,C):
    pairs=sorted(tuple(sorted(c)) for c in C if len(c)==2)
    need(len(pairs)*2==n and sorted(x for p in pairs for x in p)==list(range(1,n+1)))
    pos={x:(i,j) for i,p in enumerate(pairs) for j,x in enumerate(p)}
    groups=defaultdict(list)
    for c in C:
        if len(c)==2:continue
        need(len(c)==3 and len(set(map(abs,c)))==3)
        groups[tuple(sorted(map(abs,c)))].append(c)
    occ=Counter(x for t in groups for x in t)
    mode=set(len(L) for L in groups.values())
    need(mode=={2} or mode=={4})
    by_edge=defaultdict(dict);vs=set()
    for t in groups:
        ids=[x for x in t if occ[x]==1]
        need(len(ids)==1)
        d,=ids
        a,b=sorted(pos[x] for x in t if x!=d)
        k,s=pos[d]
        need(len({k,a[0],b[0]})==3 and s not in by_edge[k])
        by_edge[k][s]=(a,b);vs.update([a[0],b[0]])
    need(not vs.intersection(by_edge) and len(vs)+len(by_edge)==len(pairs))
    V=sorted(vs);idx={v:i for i,v in enumerate(V)}
    A=defaultdict(list);edges=[]
    for z,dd in sorted(by_edge.items()):
        need(set(dd)=={0,1})
        (i,s),(j,t)=dd[0]
        need(dd[1]==((i,s^1),(j,t^1)))
        A[i].append((j,s^t));A[j].append((i,s^t))
        edges.append((i,j,z,s))
    orient={}
    for r in V:
        if r in orient:continue
        orient[r]=0;todo=[r]
        while todo:
            i=todo.pop()
            for j,flip in A[i]:
                val=orient[i]^flip
                if j not in orient:orient[j]=val;todo.append(j)
                else:need(orient[j]==val)
    bits=[list(pairs[v][::1-2*orient[v]]) for v in V]
    arcs=[[idx[i],idx[j],*pairs[z][::1-2*(s^orient[i])]] for i,j,z,s in edges]
    return dict(bits=bits,arcs=arcs,syntax='full' if mode=={4} else 'thin')

def search(cert):
    # For each apex form the implicit graph on (u,b), where b sees the apex.
    N=[set() for v in cert['bits']]
    for u,v,*ds in cert['arcs']:N[u].add(v);N[v].add(u)
    for a,nb in enumerate(N):
        color={};parent={}
        for u in range(len(N)):
            for b in sorted(nb):
                root=(u,b)
                if root in color:continue
                color[root]=0;parent[root]=None
                Q=deque([root])
                while Q:
                    x=Q.popleft()
                    u,b=x
                    targets=sorted(N[u]&nb)
                    for v in sorted(N[u]&N[b]):
                        for q in targets:
                            y=(v,q)
                            if y not in color:
                                parent[y]=x;color[y]=1-color[x];Q.append(y)
                            elif color[x]==color[y]:
                                def path(w):
                                    P=[]
                                    while w is not None:P.append(w);w=parent[w]
                                    return P
                                P=path(x);T=path(y)
                                while len(P)>1 and len(T)>1 and P[-2]==T[-2]:P.pop();T.pop()
                                W=P+T[-2::-1] if len(T)>1 else P
                                cert.update(apex=a,closed_odd_walk=[list(w) for w in W])
                                return cert
    return None

def detect(raw):
    try:
        cert=search(recover(*read(raw)))
        if cert and verify(raw,cert):return cert
    except ValueError:pass
    return None

if __name__=='__main__':
    raw=Path(sys.argv[1]).read_bytes()
    if len(sys.argv)>2:
        print('VERIFIED' if verify(raw,json.loads(Path(sys.argv[2]).read_text())) else 'UNKNOWN')
    else:
        cert=detect(raw)
        print(json.dumps(cert,indent=2) if cert else 'UNKNOWN')
