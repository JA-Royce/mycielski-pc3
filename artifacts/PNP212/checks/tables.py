"""Second expansion of the window variables, in the algebra z_i^2=1."""
import json
from functools import lru_cache
from itertools import combinations_with_replacement
from pathlib import Path
import sys
from glue import value
if not __debug__:raise RuntimeError("assertions disabled")
path=Path(__file__).resolve().parent
L=json.loads((path/'glue.json').read_text())['moments']
def make(d):
    # Here i=6*column+level, ordering from the base up
    steps=[7,5,9,3,11,1,6,8,4,10,2,12]
    @lru_cache(None)
    def tab(a,word):
        if not word:return L[a]
        return sum(tab(a^(1<<i),word[1:]) for i in range(steps[word[0]]))%3
    cnt=0
    with open(sys.argv[2],'w') as f:
        for j in range(d+1):
            for w in combinations_with_replacement(range(12),j):
                z=tab(0,w)
                if j<=3:assert z==value(L,[divmod(i,6) for i in w])
                if any(w.count(x)>=(2 if x%6==5 else 3) for x in w):
                    x=next(x for x in w if w.count(x)>=(2 if x%6==5 else 3))
                    i=w.index(x)
                    assert z==tab(0,w[:i]+w[i+2:])
                assert z==tab(0,tuple(sorted((x+6)%12 for x in w)))
                print(sum((x+1)<<(7*i) for i,x in enumerate(w)),z,file=f)
                cnt+=1
    print('fold',d,cnt)
if __name__=='__main__':make(int(sys.argv[1]))
