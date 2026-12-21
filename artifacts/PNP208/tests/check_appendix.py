"""Exact small polynomial checks supporting the paper arguments. Not a general theorem prover."""
from itertools import combinations_with_replacement as cw, product
from family import graph
from collections import Counter
# sparse polynomials on three variables X_a, X_b, X_c
def summ(*fs):
    z=Counter()
    for f in fs:z.update(f)
    return {t:r%3 for t,r in z.items() if r%3}
def prod(*fs):
    z={():1}
    for f in fs:
        out=Counter()
        for s,c in z.items():
            for t,d in f.items():out[tuple(sorted(s+t))]+=c*d
        z=summ(out)
    return z
def C(c):return summ({():c})
def neg(f):return prod(C(-1),f)
one=C(1)
X=[{(x,):1} for x in range(3)]
Z=summ(X[1],neg(X[0]))
def H(x):return summ(prod(x,x),neg(one))
def F(x):return summ(prod(x,x,x),neg(x))
def deg(f):return max((len(s) for s in f),default=0)
def pin_test():
    total=0
    for a,b in product(range(3),repeat=2):
        if a==b:continue
        g=C(b-a)
        Y=[prod(g,summ(x,neg(X[0]))) for x in X]
        def trans(f,p,extra=False):
            value={}
            for m,c in f.items():
                for s,d in prod(C(c),*(summ(C(a),Y[i]) for i in m)).items():
                    if extra and p==len(s)%2:continue
                    t={s:d}
                    value=summ(value,t if extra or p==len(s)%2 else prod(t,Z))
            return value
        for p in [0,1]:
            assert trans(summ(X[0],C(-a)),p)=={}
            assert trans(summ(X[1],C(-b)),p)==({} if p else prod(g,H(Z)))
            for i in range(3):
                assert trans(F(X[i]),p)==prod(one if p else Z,g,summ(F(X[i]),neg(F(X[0]))))
                for j in range(i):
                    e=H(summ(X[i],neg(X[j])))
                    assert trans(e,p)==prod(Z if p else one,e)
        for D in range(1,6):
            p=D%2
            for d in range(D):
                for m in cw(range(3),d):
                    f={m:1};t=trans(f,p);t2=trans(f,1-p)
                    assert deg(t)<=D and deg(t2)<=D-1
                    assert prod(Z,t)==summ(t2,prod(H(Z),trans(f,p,True)))
                    for i in range(3):
                        assert trans(prod(f,X[i]),p)==summ(prod(C(a),t),prod(Y[i],t2))
                        total+=1
    print(total,'multiplication identities checked on a monomial basis and six ordered pins')
def reduce_field(f):
    # Each reduction subtracts a monomial times a single field axiom.
    g=f.copy()
    while True:
        item=next(((m,i) for m in g for i in range(3) if m.count(i)>=3),None)
        if item is None:return g
        m,i=item
        lower=list(m)
        for _ in range(3):lower.remove(i)
        correction=prod({tuple(lower):g[m]},F(X[i]))
        assert deg(correction)<=6
        g=summ(g,neg(correction))
def indicator_test():
    def delta(i,c):return neg(H(summ(X[i],C(-c))))
    assert summ(*(delta(0,c) for c in range(3)))==one
    for c in range(3):
        d=prod(delta(0,c),delta(1,c))
        q=prod(H(summ(X[0],neg(X[1]))),d)
        assert deg(q)==6 and reduce_field(q)==neg(d)
    N=0
    for r in range(2,18):
        for k in range(3,30):
            bags=[{t*k+j for t in range(r) for j in {0,i-1,i}} for i in range(1,k)]
            assert all(len(B)<=3*r for B in bags)
            assert all(any({a,b}<=B for B in bags) for a,b in graph(k,r) if r*k not in (a,b))
            for v in range(k*r):
                adj=[j for j,B in enumerate(bags) if v in B]
                assert adj==list(range(min(adj),max(adj)+1))
            N+=1
    print('indicator partition, all 3 bad edge identities,',N,'bag families verified')
if __name__=='__main__':pin_test();indicator_test()
