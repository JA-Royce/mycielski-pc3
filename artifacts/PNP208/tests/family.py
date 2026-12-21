"""Section 208. Deterministic certificates using only Python's standard library.
0 and 1 name the two independent sets. 2 names their complement.
All probabilities below are represented by integer multiplicities.
"""
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import json, hashlib, argparse

ROOT=Path(__file__).resolve().parents[1]
def graph(k,layers=2):
    assert k>=3 and layers>=2
    # Same order as the v207 export if layers=2
    if layers==2:
        return [(u,v) for i in range(k) for u,v in
                ((i,(i+1)%k),(k+i,(i+1)%k),(k+i,(i-1)%k),(2*k,k+i))]
    return ([(i,(i+1)%k) for i in range(k)]+
            [(j*k+i,(j-1)*k+(i+d)%k) for j in range(1,layers)
             for i in range(k) for d in (-1,1)]+
            [(layers*k,(layers-1)*k+i) for i in range(k)])

def seeds(m):
    assert m>=2
    # name, X, Y, apex, weight
    r=m-1
    return [
        ('C0','12'*m+'2','0'*(2*m+1),'1',2*r),
        ('C1','01'*(m-1)+'022','01'*m+'1','2',r),
        ('S1','01'*m+'2','01'*m+'2','2',1),
        ('Sm','01'+'20'*(m-1)+'2','012'+'01'*(m-1),'2',3*r-1),
        ('X1l','01'*m+'2','02'*m+'2','1',5),
        ('X1h','01'*m+'2','0'+'2'*(2*m),'1',3*(m-2)),
        ('Xml','0'+'12'*m,'02'+'0'*(2*m-2)+'2','1',m-1),
        ('Xmh','0'+'12'*m,'02'+'20'*(m-1)+'2','1',2*(m-2))]
    # X-large total 3r-2. X-small total 3r+2. X-high total 5(r-1).

def array(x,y,a,ref,rot,swap):
    k=len(x)
    f=lambda w:''.join(w[(-i if ref else i)%k] for i in range(-rot,k-rot))
    s=f(x)+f(y)+a
    return s.translate(str.maketrans('01','10')) if swap else s

def check(k,explicit=False):
    m=(k-1)//2
    assert k==2*m+1
    E=graph(k)
    n=2*k+1
    stats=Counter()
    weights=Counter()
    witnesses={}
    for name,x,y,a,w in seeds(m):
        assert len(x)==len(y)==k and w>=0
        word=x+y+a
        defect=[i for i,(u,v) in enumerate(E) if word[u]==word[v]]
        assert len(defect)==1 and word[E[defect[0]][0]]=='2',(k,name,defect)
        kind='CXXS'[defect[0]%4]
        assert kind==name[0]
        stats[kind]+=w
        for j,t in enumerate((x,y,a)):stats[j]+=w*t.count('2')
        if w==0:continue
        if explicit:
            for ref,rot,swap in product(range(2),range(k),range(2)):
                s=array(x,y,a,ref,rot,swap)
                weights[s]+=w
    d=m-1
    assert [stats[t] for t in 'CXS']==[3*d,6*d,3*d]
    assert [stats[j] for j in range(3)]==[4*k*d,4*k*d,4*d]
    out=dict(k=k,vertices=n,edges=len(E),mass=48*k*d,edge_defects=12*d,
             core=22*k+1,full=38*k+1,explicit=explicit)
    if explicit:
        N=sum(weights.values())
        assert N==out['mass']
        vert=[Counter() for _ in range(n)]
        edge=[Counter() for _ in E]
        for s,w in weights.items():
            assert weights[s.translate(str.maketrans('01','10'))]==w
            bad=[]
            for i,c in enumerate(s):vert[i][c]+=w
            for i,(u,v) in enumerate(E):
                edge[i][s[u]+s[v]]+=w
                if s[u]==s[v]:
                    assert s[u]=='2'
                    bad.append(i)
            assert len(bad)==1
            witnesses.setdefault(bad[0],s)
        assert len(witnesses)==len(E)
        assert all([v[c] for c in '012']==[N//3]*3 for v in vert)
        for e in edge:
            assert e['00']==e['11']==0 and e['22']*len(E)==N
            assert all(6*e[q]==N+3*e['22'] for q in ['01','10'])
            assert all(6*e[q]==N-3*e['22'] for q in ['02','12','20','21'])
        out['support']=len(weights)
    return out,weights,witnesses

def cnf(n,E):
    clauses=[(2*i+1,2*i+2) for i in range(n)]
    core=list(range(n))
    for i,(u,v) in enumerate(E):
        for j in range(2):
            a,b,t=2*u+1+j,2*v+1+j,2*n+2*i+1+j
            core.extend([len(clauses),len(clauses)+3])
            clauses.extend([(a,b,-t),(a,-b,t),(-a,b,t),(-a,-b,-t)])
        core.append(len(clauses))
        clauses.append((2*n+2*i+1,2*n+2*i+2))
    return clauses,core

def dimacs(nvars,clauses):
    return ('p cnf %d %d\n'%(nvars,len(clauses))+''.join(' '.join(map(str,c))+' 0\n' for c in clauses)).encode()

def private_models(k,wit):
    n=2*k+1
    E=graph(k)
    clauses,core=cnf(n,E)
    results={}
    for idx in core:
        if idx<n:
            i=next(i for i,e in enumerate(E) if idx in e)
            tag=None
        else:
            i,tag=divmod(idx-n,9)
        c=wit[i]
        # Pick a nonzero code whose j-th bit is 0 (or 1) when the
        # equality guard forbidding 001 (or 111) is being removed.
        codes=[1,2,3]
        if tag not in [None,8]:
            j,b=divmod(tag,4)
            assert b in (0,3)
            z=next(t for t in codes if ((t>>j)&1)==int(b==3))
            codes.remove(z);codes.append(z)
        values=[codes[int(t)] for t in c]
        if tag is None:values[idx]=0
        diff=[values[a]^values[b] for a,b in E]
        if tag not in [None,8]:diff[i]=1<<(tag//4)
        bits=[0]+[(z>>j)&1 for z in values+diff for j in range(2)]
        violations=[i for i,cl in enumerate(clauses) if not any(bits[abs(l)]==int(l>0) for l in cl)]
        assert violations==[idx],(k,idx,violations)
        results[idx+1]=''.join(map(str,bits[1:]))
    assert len(results)==22*k+1
    return results

def original():
    E=graph(5)
    seeds207=[([0,2,5],[1,3,10]),([5,6,7,8,9],[0,2,10]),([0,2,5,7],[1,3,6,8])]
    counts=Counter()
    for a,b in seeds207:
        word=''.join('0' if i in a else '1' if i in b else '2' for i in range(11))
        for r in range(5):
            s=array(word[:5],word[5:10],word[-1],0,r,0)
            for i,(u,v) in enumerate(E):
                if s[u]==s[v]=='2':counts[i]+=2
    return [counts[i] for i in range(len(E))]
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--out',type=Path)
    args=ap.parse_args()
    stats=[]
    for k in list(range(5,54,2))+[101,201,501,1001,2001,10001]:
        summary,rows,w=check(k,k<=53 or k==101)
        if k<=31:summary['private_models']=len(private_models(k,w))
        stats.append(summary)
    print('original defects',original(),'sum',sum(original()))
    print('odd cycles verified',len(stats),'fully expanded',sum(x['explicit'] for x in stats))
    print('private models checked',sum(x.get('private_models',0) for x in stats))
    print(stats[0]);print(stats[-1])
    data,rows,w=check(5,True)
    clauses,core=cnf(11,graph(5))
    raw=dimacs(62,clauses)
    assert raw==(ROOT/'proof/ColorPair207.cnf').read_bytes()
    print('equal DIMACS SHA256',hashlib.sha256(raw).hexdigest())
    if args.out:
        d=args.out;d.mkdir(exist_ok=True,parents=True)
        (d/'family.json').write_text(json.dumps(stats,indent=2)+'\n')
        (d/'balanced5.tsv').write_text('colors_0_to_10\tmultiplicity\n'+''.join('%s\t%d\n'%(s,v) for s,v in sorted(rows.items())))
        (d/'core111.cnf').write_bytes(dimacs(62,[clauses[i] for i in core]))
        (d/'private111.tsv').write_text('clause_1_based\tbits_x1_to_x62\n'+''.join('%d\t%s\n'%(i,s) for i,s in private_models(5,w).items()))
if __name__=='__main__':main()
