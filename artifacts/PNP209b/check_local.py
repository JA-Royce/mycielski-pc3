"""Verify a degree-six obstruction without importing the closure search or proof generator."""
import json
import pathlib
from collections import Counter

def require(condition, message):
    if not condition:
        raise ValueError(message)

def vector(word):
    v = [0]*5
    for j in word:
        require(type(j) is int and 0 <= j < 5, "bad variable")
        v[j] += 1
    return tuple(v)

def pivot(p):
    return max(p, key=lambda v:(sum(v),tuple(-x for x in v)))

def read_row(p):
    f = {}
    for word, c in p:
        m = vector(word)
        require(m not in f and len(word) <= 6 and type(c) is int and c in (1,2), "bad term")
        f[m] = c
    require(bool(f), "zero row")
    return f

def reduce(p, basis):
    f = p.copy()
    while f:
        m = pivot(f)
        if m not in basis:
            return f
        c = f[m]
        for t, w in basis[m].items():
            q = (f.get(t,0)-c*w)%3
            if q:
                f[t] = q
            else:
                f.pop(t, None)
    return f

def check(path):
    data = json.loads(pathlib.Path(path).read_text())
    basis = {}
    for row in data:
        f = read_row(row)
        m = pivot(f)
        require(m not in basis and f[m] == 1, "non-echelon pivot")
        basis[m] = f
    def poly(terms):
        return {vector([ord(c)-97 for c in m]):coef%3 for m,coef in terms.items()}
    rows = [poly({c*3:1, c:-1}) for c in 'abcde'] + [
        poly({'ee':1,'':-1}),
        poly({'cce':1, 'bdd':1, 'acc':-1, 'bbd':-1, 'aac':1,
              'abb':1, 'aab':-1, 'e':-1, 'c':-1})]
    for f in rows:
        require(not reduce(f, basis), "missing axiom")
    count = 0
    for lead, f in basis.items():
        if sum(lead) == 6:
            continue
        for j in range(5):
            g = {m[:j]+(m[j]+1,)+m[j+1:]:c for m,c in f.items()}
            require(not reduce(g, basis), "closure violation")
            count += 1
    remainder = reduce(poly({'bb':1,'':-1}),basis)
    require(bool(remainder), "target belongs to span")
    print('OK local degree 6: 7 axioms,', len(basis), 'pivots', sorted(Counter(map(sum, basis)).items()))
    print('products checked', count, 'H(b) outside span, nonzero remainder', remainder)

if __name__ == '__main__':
    check(pathlib.Path(__file__).with_name('local6.json'))
