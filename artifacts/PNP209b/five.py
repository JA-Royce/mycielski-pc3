"""Generate a strict PC3 proof trace for GM(k,5), for odd k >= 3.
A monomial is the sorted tuple of original variable ids including the apex.
No field reduction of a product is performed. Python 3 standard library.
"""
from collections import Counter
import json,sys
class P(dict):
    def __add__(self,q):
        t=P(self)
        for m,v in num(q).items():
            u=(t.get(m,0)+v)%3
            if u:t[m]=u
            else:t.pop(m,None)
        return t
    __radd__=__add__
    def __neg__(self):return P((m,3-c) for m,c in self.items())
    def __sub__(self,q):return self+-num(q)
    def __rsub__(self,q):return num(q)+-self
    def __mul__(self,q):
        t=Counter()
        for m,v in self.items():
            for n,w in num(q).items():t[tuple(sorted(m+n))]+=v*w
        return P((m,v%3) for m,v in t.items() if v%3)
    __rmul__=__mul__
    def __pow__(self,n):
        t=num(1)
        for _ in range(n):t=t*self
        return t
def num(c):
    if isinstance(c,P):return c
    return P({():c%3}) if c%3 else P()
def X(i):return P({(i,):1})
def F(t):return t**3-t
def H(t):return t*t-1
def Q(t):return 1-t*t
def S(a,b):return a+Q(a)*b
def J(a,b,c,d,e):return c*c*e+b*d*d-a*c*c-b*b*d+a*a*c+a*b*b-a*a*b-e-c

def run(k,save=None):
    if k<3 or k%2==0:raise ValueError('k must be odd and at least three')
    apex=5*k
    rows=[];log=[];ids={};hist=Counter()
    def reg(p,cmd):
        p=num(p)
        d=max(map(len,p),default=0)
        if d>7:raise ValueError(('over degree',d,cmd))
        key=tuple(sorted(p.items()))
        if key not in ids:
            ids[key]=len(rows);rows.append(p);log.append(cmd);hist[d]+=1
        return ids[key]
    def locate(p):
        return ids[tuple(sorted(num(p).items()))]
    def derive(target,*terms):
        # Expand each multiplier monomial into individual variable multiplications.
        final=None
        for u,v in terms:
            base=locate(v)
            for m,c in num(u).items():
                t=base
                for i in m:t=reg(rows[t]*X(i),['x',t,i])
                if c==2:t=reg(-rows[t],['neg',t])
                if final is None:final=t
                else:final=reg(rows[final]+rows[t],['add',final,t])
        if final is None or rows[final]!=num(target):raise ValueError(('identity mismatch',target))
        return rows[final]
    for i in range(apex+1):reg(F(X(i)),['field',i])
    U=[[X(t*k+i)-X(apex) for t in range(5)] for i in range(k)]
    for i in range(k):
        for t in range(5):
            v=t*k+i
            derive(F(U[i][t]),(1,F(X(v))),(-1,F(X(apex))))
        reg(H(U[i][4]),['edge',4*k+i,apex])
        for a,b in [(0,0)]+[(j,j+1) for j in range(4)]+[(j+1,j) for j in range(4)]:
            u=a*k+i;v=b*k+(i+1)%k
            reg(H(X(u)-X(v)),['edge',u,v])
    def telescope(lines):
        for i in range(k):
            derive(lines[i],*(((-1 if j%2==0 else 1),
                                lines[(i+j)%k]+lines[(i+j+1)%k]) for j in range(k)))
    for i in range(k):
        a,b,c,d,e=U[i];u,v,w,x,y=U[(i+1)%k]
        derive(J(a,b,c,d,e)+J(u,v,w,x,y),
            (v+e+c,H(c-x)),(-u-d-b,H(b-w)),(u+c+a,H(a-v)),
            (-v-b-a,H(a-u)),(-x-c-a,H(c-v)),(-e-c,H(e-x)),
            (x+c,H(e)),(1,F(e)),(y+d+b,H(d-w)),(-w-d,H(d-y)),
            (w+d,H(y)),(w+b+a,H(b-u)))
    telescope([J(*u) for u in U])
    for a,b,c,d,e in U:
        p=Q(b);q=Q(c)
        T=c+q*e+c*c*a-c*a*a
        R=d*d-b*d+a*b-a*a
        derive(p*T,(-p,J(a,b,c,d,e)),(-R,F(b)))
        derive(p*q*e,(q,p*T),(p*(1-c*e+c*a-a*a),F(c)))
        derive(p*q,(e,p*q*e),(-p*q,H(e)))
        L=c+a-c*a*a
        derive(p*L,(1,p*T),(a-e,p*q))
        derive(p*a*a,(a,p*L),(p*c,F(a)))
        derive(p*(c+a),(1,p*L),(c,p*a*a))
        derive(p*a,(a,p*a*a),(-p,F(a)))
        derive(p*c,(1,p*(c+a)),(-1,p*a))
        derive(H(b),(-c,p*c),(-1,p*q))
    for i in range(k):
        a,b=U[i][:2];u,v=U[(i+1)%k][:2]
        r=a*a+a*v;s=u*u+u*b
        derive(r,(1,H(a-v)),(-1,H(v)))
        derive(s,(1,H(u-b)),(-1,H(b)))
        derive(S(a,b)+S(u,v),(a+u-b-v,H(a-u)),(v+u,r),(b+a,s),
               (-a,H(v)),(-u,H(b)),(-1,F(a)),(-1,F(u)))
    telescope([S(*u[:2]) for u in U])
    a,b=U[0][:2]
    derive(a*a,(a,S(a,b)),(b,F(a)))
    derive(a+b,(1,S(a,b)),(b,a*a))
    derive(1,(1,a*a),(b-a,a+b),(-1,H(b)))
    if save:
        with open(save,'w') as out:json.dump([k,log,locate(1)],out,separators=(',',':'))
    print('k',k,'vertices',apex+1,'steps',len(log),'max degree',max(hist),'constant 1 at',locate(1))
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2] if len(sys.argv)>2 else None)
