"""Replay an untrusted trace over F3 independently, using exponent vectors.
No imports from the generator. No symbolic substitutions, no implicit reductions.
"""
import json,sys
from collections import Counter
def check(file):
    with open(file) as f:k,trace,last=json.load(f)
    def req(test):
        if not test:raise ValueError('invalid proof near row '+str(len(rows)))
    rows=[];hist=Counter();rules=Counter()
    req(type(k)==int and k>=3 and k%2==1)
    o=5*k;n=o+1
    def var(x):req(type(x)==int and 0<=x<n)
    def prev(x):
        req(type(x)==int and 0<=x<len(rows))
        return rows[x]
    def adj(i,j):
        if i==j:return False
        if o in (i,j):return min(i,j)//k==4
        u,s=divmod(i,k);v,t=divmod(j,k)
        return (u==v==0 or abs(u-v)==1) and ((s-t)%k in (1,k-1))
    unit=bytes(n)
    def exponent(i,d=1):
        a=bytearray(n);a[i]=d;return bytes(a)
    def lift(m,i):
        a=bytearray(m);a[i]+=1;return bytes(a)
    for cmd in trace:
        name,*args=cmd;rules[name]+=1
        if name=='field':
            i,=args;var(i)
            r={exponent(i,3):1,exponent(i):-1}
        elif name=='edge':
            i,j=args;var(i);var(j);req(adj(i,j))
            r={exponent(i,2):1,exponent(j,2):1,lift(exponent(i),j):-2,unit:-1}
        elif name=='add':
            a,b=args;r=Counter(prev(a));r.update(prev(b))
        elif name=='neg':
            a,=args;r={m:-w for m,w in prev(a).items()}
        elif name=='x':
            a,i=args;var(i);r={lift(m,i):w for m,w in prev(a).items()}
        else:raise ValueError('unknown rule')
        r={m:w%3 for m,w in r.items() if w%3}
        d=max(map(sum,r),default=0);req(d<=7);hist[d]+=1
        rows.append(r)
    req(last==len(rows)-1 and prev(last)=={unit:1})
    print('OK k=%d r=5 n=%d rows=%d final=1 max_degree=%d'%(k,n,len(rows),max(hist)))
    print('degree counts',sorted(hist.items()),'rules',dict(rules))
if __name__=='__main__':check(sys.argv[1])
