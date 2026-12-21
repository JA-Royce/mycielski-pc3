"""Independent finite checks for the comparison note alongside PNP212/.

Run with Python >=3.10. The rank test uses the defining equations (C1).
It does not read the graph certificate or use a Bier basis for elimination.
"""
import json
from itertools import combinations
from math import comb
from pathlib import Path


def check_cycle():
    z = [1]*8 + [-1]*5
    x = [0]
    e = [1]
    for v in z:
        x.append((x[-1]+v) % 3)
        e = [(a+v*b) % 3 for a, b in zip(e+[0], [0]+e)]
    assert x[0] == x[-1] and all(u != v for u, v in zip(x, x[1:]))
    assert (e[1], e[3]) == (0, 1)
    print("C13  colors", x[:-1], " E1 =", e[1], " E3 =", e[3])


def check_matchings():
    # Ballot sets, with each closing vertex paired to the nearest free opener.
    def matching(right):
        left = set(range(13))-set(right)
        pairs = []
        for j in right:
            i = max(i for i in left if i < j)
            left.remove(i)
            pairs.append((i,j))
        return tuple(sorted(pairs))

    def mirror(p):
        return tuple(sorted((12-j, 12-i) for i,j in p))

    family = {matching(b) for b in combinations(range(13), 5)
              if all(j+1 >= 2*i for i,j in enumerate(b, 1))}
    reps = {min(p, mirror(p)) for p in family}
    assert len(family) == comb(13,5)-comb(13,4) == 572
    assert all(mirror(p) in family and p != mirror(p) for p in family)
    assert len(reps) == 286
    f = Path(__file__).parent/"PNP212"/"checks"/"orbits.json"
    if f.exists():
        data = json.loads(f.read_text(encoding="utf-8"))
        assert reps == {tuple(map(tuple,p)) for p in data["representatives"]}
        print("Matched the archived representatives.")
    print("Stack products", len(family), "reflection orbits", len(reps))


class Rank3:
    # Each row consists of two disjoint bit sets (coefficients +1 and -1).
    def __init__(self):
        self.pivots = {}

    def add(self, plus, minus):
        while plus or minus:
            i = max(plus.bit_length(),minus.bit_length())
            if i > plus.bit_length():
                plus,minus = minus,plus
            if i not in self.pivots:
                self.pivots[i] = (plus,minus)
                return
            p,m = self.pivots[i]
            # subtract the pivot row
            plus,minus = ((plus & ~(p|m)) | (m & ~(plus|minus)) | (minus & p),
                          (minus & ~(p|m)) | (p & ~(plus|minus)) | (plus & m))

    def __len__(self):
        return len(self.pivots)


def check_sign_rows(n,t,layers,pos,system):
    # Work in Y coordinates, z=1+Y and Y^2=Y. For fixed A and C disjoint
    # the coefficient of Y_(A union C) in Y_A E_s(1+Y) counts the choices
    # of h more Y's inside A, then the s-|C|-h remaining constant factors.
    static = Rank3()
    mass_rank = len(system)
    for s in range(1,t+1,2):
        for a in range(t-s+1):
            coeff = [sum(comb(a,h)*comb(n-u-h,s-u-h)
                         for h in range(min(a,s-u)+1)) % 3 for u in range(s+1)]
            for A in layers[a]:
                free = [1<<i for i in range(n) if not (A>>i)&1]
                bits = [0,0,0]
                for u,c in enumerate(coeff):
                    if c:
                        bits[c] |= sum(1 << pos[A+sum(B)] for B in combinations(free,u))
                static.add(bits[1],bits[2])
                system.add(bits[1],bits[2])
    assert len(static) == len(system) == mass_rank
    if n == 13:
        print("N=13, D =",t,"static / C1 / combined",len(static),mass_rank,len(system))


def check_mass(n,k,sign=False):
    # M_s consists of all C1 equations through size s, including their old
    # coordinates. B_s is the new block on size-s variables alone.
    layers = [[sum(1<<i for i in A) for A in combinations(range(n),s)]
              for s in range((n+1)//2+1)]
    pos = {m:i for i,m in enumerate(m for layer in layers for m in layer)}
    system = Rank3()
    for t in range(1,len(layers)):
        top = Rank3()
        old = len(system)
        for a in range(t):
            weight = (-comb(k-a,t-a)) % 3
            for A in layers[a]:
                free = [1<<i for i in range(n) if not (A>>i)&1]
                row = sum(1 << pos[A+sum(ext)] for ext in combinations(free,t-a))
                top.add(row,0)
                bit = 1 << pos[A]
                system.add(row | (bit if weight==1 else 0), bit if weight==2 else 0)
        assert len(system) == old+len(top)
        assert len(top) == comb(n,t-1)
        assert len(system) == sum(map(len,layers[:t]))
        if sign:
            check_sign_rows(n,t,layers,pos,system)
        if n == 13 and t in (6,7):
            print("Mass N,k,d,t", n,k,t-1,t, "ranks old,block,new", old,len(top),len(system),
                  "fiber dimension", comb(n,t)-len(top))
    return len(layers)-1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active.")
    check_cycle()
    check_matchings()
    cases = [(n,k) for n in range(1,10) for k in (n,n+1,n+3,n+9)]
    for n in range(1,14,2):
        power = 3
        while power <= n:
            power *= 3
        cases.append((n,(n+power)//2,True))
    print("GF(3) one-step extension checks passed:",sum(check_mass(*c) for c in cases))
