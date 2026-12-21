"""Global signed extension of alternating C13 windows by actual 3-colourings."""
from itertools import product
from collections import Counter
if not __debug__:raise RuntimeError("run with assertions")
def proper(n):
    for x in range(3):
        for d in product((1,-1),repeat=n-1):
            z=[x]
            for a in d:z.append((z[-1]+a)%3)
            if z[0]!=z[-1]:yield ''.join(map(str,z))
def shifts(x):
    return [x[i:]+x[:i] for i in range(len(x))]
def build(n,w):
    cols=sorted((x for x in proper(n) if x==min(shifts(x))),key=lambda x:(x.count('2'),x))
    def take(x):return Counter(y[:w] for y in shifts(x))
    def sub(a,b,t):
        for k,v in b.items():
            a[k]=(a.get(k,0)-t*v)%3
            if not a[k]:del a[k]
    def norm(a):return {k:v%3 for k,v in a.items() if v%3}
    piv={}
    rhs={'0101010101010101010101010101'[:w]:2,'1010101010101010101010101010'[:w]:2}
    sol={}
    for x in cols:
        a,b=norm(take(x)),{x:1}
        while a:
            k=max(a)
            if k not in piv:
                piv[k]=(a,b);break
            c,d=piv[k]
            t=a[k]*c[k]%3
            sub(a,c,t);sub(b,d,t)
        while rhs and max(rhs) in piv:
            k=max(rhs)
            a,b=piv[k]
            t=a[k]*rhs[k]%3
            sub(rhs,a,t);sub(sol,b,-t)
        if not rhs:break
    return sol if not rhs else None,len(piv)
if __name__=='__main__':
    for n in range(3,14,2):
        sol,r=build(n,n//2+1)
        print(n,r,len(sol) if sol else None,sol if sol and n==13 else '')
