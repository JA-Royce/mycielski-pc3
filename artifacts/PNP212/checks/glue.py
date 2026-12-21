"""Construct and verify a reflection-invariant F3 moment table on the 13-cycle.
Build an exact window functional for GM(13,6). No whole-graph assertion."""
from itertools import combinations
import json
if not __debug__:
    raise RuntimeError("assertions must be enabled")
N,D=13,7
terms=sorted((m for m in range(1<<N) if m.bit_count()<=D),key=lambda m:(m.bit_count(),m))
loc={m:i for i,m in enumerate(terms)}
def masks(k):
    return [sum(1<<j for j in A) for A in combinations(range(N),k)]
layers=[masks(d) for d in range(D+1)]
def reverse(m):
    return int(format(m,"013b")[::-1],2)
def basis():
    for lower in combinations(range(N),5):
        stack=[];pairs=[]
        for i in range(N):
            if i not in lower:stack.append(i)
            elif not stack:break
            else:pairs.append((stack.pop(),i))
        else:yield tuple(sorted(pairs))
def reflect(p):
    return tuple(sorted((N-1-b,N-1-a) for a,b in p))
allp=set(basis())
R=sorted(p for p in allp if p<reflect(p))
assert len(R)==286 and allp==set(R)|{reflect(p) for p in R}
def product(p):
    row={0:1}
    for a,b in p:
        row={m^(1<<i):c*v for m,c in row.items() for i,v in ((a,1),(b,-1))}
    assert len(row)==32
    return row
def static():
    for s in (1,3,5,7):
        for i in range(D-s+1):
            for A in layers[i]:
                yield {A^m:1 for m in layers[s]}
def encode(d):
    return (sum(1<<loc[m] for m,c in d.items() if c==1),sum(1<<loc[m] for m,c in d.items() if c==-1))
def add(a,b,c,d):
    return ((a&~(c|d))|(c&~(a|b))|(b&d),(b&~(c|d))|(d&~(a|b))|(a&c))
def generate():
    piv={}
    def row(a,b,v):
        while a|b:
            k=(a|b).bit_length()-1
            if not (a>>k):a,b,v=b,a,-v
            if k not in piv:
                piv[k]=a,b,v%3
                return
            c,d,t=piv[k]
            a,b=add(a,b,d,c)
            v=(v-t)%3
        assert v%3==0
    for d in static():row(*encode(d),0)
    stats=[len(piv)]
    assert len(piv)==4096
    for i,m in enumerate(terms):
        if m>reverse(m): continue
        q=1<<i
        r=1<<loc[reverse(m)]
        if m.bit_count()%2:
            if q==r:row(q,0,0)
            else:row(q+r,0,0)
        elif q!=r:row(q,r,0)
    stats.append(len(piv))
    row(1,0,1)
    stats.append(len(piv))
    for p in R:row(*encode(product(p)),1)
    stats.append(len(piv))
    assert stats[3]-stats[2]==286 and stats[2]-stats[1]==1
    x=y=0
    L=[0]*(1<<N)
    for i in sorted(piv):
        a,b,v=piv[i]
        z=(v-(a&x).bit_count()-(b&y).bit_count()+(b&x).bit_count()+(a&y).bit_count())%3
        if z==1:x|=1<<i
        elif z==2:y|=1<<i
        L[terms[i]]=z
    return L,stats
def check(L):
    # Direct scalar tests. No packed arithmetic, pivot order or elimination.
    assert L[0]==1 and all(L[m] in range(3) for m in terms)
    assert all((L[m]-(-1)**m.bit_count()*L[reverse(m)])%3==0 for m in terms)
    c=0
    for d in static():
        assert sum(L[m]*v for m,v in d.items())%3==0
        c+=1
    for p in allp:
        assert sum(v*L[m] for m,v in product(p).items())%3==1
    return c
# Rows of the local projection: level 0 is the bottom; the apex is 0.
path=[None,(0,5),(1,4),(0,3),(1,2),(0,1),(1,0),(0,0),(1,1),(0,2),(1,3),(0,4),(1,5),None]
pos={a:i for i,a in enumerate(path[:-1])}
assert len(pos)==13
def value(L,word):
    d={0:1}
    for v in word:
        e={}
        for m,t in d.items():
            for i in range(pos[v]):
                q=m^(1<<i)
                e[q]=(e.get(q,0)+t)%3
        d={k:v for k,v in e.items() if v}
    return sum(t*L[m] for m,t in d.items())%3
def interval(i,k):return [(i+j)%13 for j in range(k)]
def fold(C,word):return [(C.index(i)%2,t) for i,t in word]
def prove_windows(L):
    windows=[interval(i,7) for i in range(13)]
    overlaps=0
    for C,T in combinations(windows,2):
        I=set(C)&set(T)
        assert I and len({(C.index(i)-T.index(i))%2 for i in I})==1
        overlaps+=1
    assert overlaps==78
    for C in windows:
        for i,j in zip(C,C[1:]):
            for h in range(6):
                for a,b in [((i,h),(j,max(h-1,0))),((j,h),(i,max(h-1,0)))]:
                    x,y=fold(C,[a,b])
                    assert abs(pos[x]-pos[y])==1
        for i in C: assert pos[fold(C,[(i,5)])[0]] in (1,12)
    def global_value(word):
        for C in windows:
            if all(v[0] in C for v in word):
                return value(L,fold(C,word))
        return 0
    three=[(0,5),(4,5),(8,5)]
    # This specific zero fill already fails in degree 6.
    leak6=(global_value(three*2)-global_value(three[1:]*2))%3
    assert leak6==2
    # Fold positions 0 and 6 in two eight-column windows.
    ends=[(0,0),(6,0)]
    def chord(C):
        a,b=fold(C,ends)
        return (value(L,[a,a])+value(L,[a,b])+value(L,[b,b])-1)%3
    assert [chord(interval(i,8)) for i in (0,6)]==[2,0]
    return overlaps,leak6
def main():
    L,stats=generate()
    c=check(L)
    o,b=prove_windows(L)
    data=dict(n=13,d=7,columns=len(terms),pivots=stats,rows_tested=c,
        reflection_checks=len(terms),normalized=True,simultaneous_targets=len(allp),
        orbits=len(R),width=7,windows=13,overlaps=o,zero_fill_failure=b,
        window8_chord=[2,0],moment_order="bitmask 0..8191; positions of z in walk order, null above degree 7",
        moments=[L[m] if m.bit_count()<=D else None for m in range(1<<N)])
    print(json.dumps(data,separators=(',',':')))
if __name__=='__main__':main()

