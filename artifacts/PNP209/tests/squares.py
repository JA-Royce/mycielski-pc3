"""A sound partial decision procedure on ordinary DIMACS files.
The recognizer supplies only a checked graph decomposition.
Positive certificates are plain full Boolean models.
Negative certificates are lists of squares whose equations XOR to 0=1.
All operations are over integers or F2 and require no SAT oracle.
"""
from itertools import combinations
from pathlib import Path
from detect import recover,read,decomposition,need
import json,sys

def adjlist(raw,cert):
    adj=decomposition(raw,cert)
    N=[set() for _ in cert['bits']]
    for a,b in adj:N[a].add(b)
    return N

def quads(N):
    for a,c in combinations(range(len(N)),2):
        for b,d in combinations(sorted(N[a]&N[c]),2):
            if a<b: yield (a,b,c,d)

def negative(N):
    ids={(i,j):t+1 for t,(i,j) in enumerate((u,v) for u in range(len(N)) for v in sorted(N[u]) if v>u)}
    pivots={};history=[]
    for q in quads(N):
        R=0
        for i,j in zip(q,q[1:]+q[:1]):
            R^=(1<<ids[min(i,j),max(i,j)]) ^ int(i>j)
        coeff=1<<len(history)
        while R>1 and R.bit_length() in pivots:
            u,v=pivots[R.bit_length()];R^=u;coeff^=v
        if R==1:
            return [z for j,z in enumerate(history+[q]) if (coeff>>j)&1]
        if R>1:
            pivots[R.bit_length()]=(R,coeff);history.append(q)

def coloring(N):
    for apex in range(len(N)):
        color=[0]*len(N);color[apex]=3;ok=True
        for i in range(len(N)):
            if color[i]:continue
            color[i]=1;stack=[i]
            while stack:
                x=stack.pop()
                for j in N[x]:
                    if not color[j]:color[j]=3-color[x];stack.append(j)
                    elif color[j]==color[x]:ok=False;break
                if not ok:break
            if not ok:break
        if ok:return color

def check(raw,cert):
    if cert['status']=='SAT':
        n,C=read(raw)
        b=cert['bits_1_to_n']
        need(n==len(b) and set(b)<={'0','1'})
        need(all(any((b[abs(x)-1]=='1')==(x>0) for x in c) for c in C))
        return True
    need(cert['status']=='UNSAT')
    E=decomposition(raw,cert)
    parity=set();rhs=0
    for q in cert['squares']:
        need(len(q)==4 and len(set(q))==4)
        for a,b in zip(q,q[1:]+q[:1]):
            need((a,b) in E)
            parity.symmetric_difference_update({(min(a,b),max(a,b))})
            rhs^=int(a>b)
    need(not parity and rhs==1)
    return True

def classify(raw):
    try:
        n,C=read(raw);cert=recover(n,C);N=adjlist(raw,cert)
    except ValueError:return dict(status='UNKNOWN')
    proof=negative(N)
    if proof:cert.update(status='UNSAT',squares=proof)
    else:
        col=coloring(N)
        if not col:return dict(status='UNKNOWN')
        B=['?']*(n+1)
        for (x,y),z in list(zip(cert['bits'],col))+[((x,y),col[i]^col[j]) for i,j,x,y in cert['arcs']]:
            B[x],B[y]=str(z&1),str(z>>1)
        cert=dict(status='SAT',bits_1_to_n=''.join(B[1:]))
    check(raw,cert)
    return cert

if __name__=='__main__':
    raw=Path(sys.argv[1]).read_bytes()
    if len(sys.argv)==2:print(json.dumps(classify(raw),indent=2))
    else:print('VERIFIED' if check(raw,json.loads(Path(sys.argv[2]).read_text())) else 'UNKNOWN')
