"""Graph homomorphisms certifying the direction of the degree transfer."""
from family import graph
def maps(k,r,h=9,s=4):
    assert k>=h>=3 and (k-h)%2==0 and r>=s>=2
    def col(i):
        return i if i<h else (i-h)%2
    return [max(0,j-r+s)*h+col(i) for j in range(r) for i in range(k)]+[h*s]
def check(k,r,h=9,s=4):
    f=maps(k,r,h,s)
    E={tuple(sorted(e)) for e in graph(h,s)}
    for a,b in graph(k,r):
        assert tuple(sorted([f[a],f[b]])) in E
    return len(graph(k,r))
if __name__=='__main__':
    total=num=0
    for k in range(9,52,2):
        for r in range(4,21):
            total+=check(k,r);num+=1
    print(num,'graph maps to GM(9,4),',total,'edge images checked')
