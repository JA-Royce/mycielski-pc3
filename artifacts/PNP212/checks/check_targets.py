"""Check the 572 targets directly in vertex coordinates on the stored window table."""
import json
from pathlib import Path
from collections import Counter
from bottom import shifts, build
if not __debug__:raise RuntimeError('enable assertions')
folder=Path(__file__).resolve().parent
j=json.loads((folder/'orbits.json').read_text())
table={int(u):int(v) for u,v in (z.split() for z in (folder/'table.txt').read_text().splitlines())}
assert len(table)==18564 and table[0]==1
def poly(pairs,path):
    terms={():1}
    for a,b in pairs:
        co=Counter()
        for i,d in ((a+1,1),(a,-1),(b+1,-1),(b,1)):
            if path[i]!='o':
                col,t=map(int,path[i].split(':'))
                co[6*col+t+1]+=d
        out=Counter()
        for u,c in terms.items():
            for v,d in co.items():
                out[tuple(sorted(u+(v,)))]+=c*d
        terms={u:c%3 for u,c in out.items() if c%3}
    return sum(c*table[sum(x<<(7*i) for i,x in enumerate(u))] for u,c in terms.items())%3
basis=set()
for row in j['representatives']:
    basis.add(tuple(map(tuple,row)))
    basis.add(tuple(sorted((12-b,12-a) for a,b in row)))
assert len(basis)==572
assert all(poly(p,j['walk'])==1 for p in basis)
print('OK 572 vertex-coordinate products, each evaluated at 1. Convention z_i = X_next - X_current.')
sol,_=build(13,7)
assert len(sol)==10 and 13*sum(sol.values())%3==1
for i in range(13):
    mass=Counter()
    for row,w in sol.items():
        assert len(row)==13 and set(row)==set('012')
        assert all(row[j]!=row[(j+1)%13] for j in range(13))
        for s in shifts(row):
            mass[(s+s)[i:i+7]]+=w
    assert {a:v%3 for a,v in mass.items() if v%3}=={'0101010':2,'1010101':2}
print('OK 10 bottom cycle orbits. All 13 marginals agree.')
print(json.dumps(sol,sort_keys=True))
