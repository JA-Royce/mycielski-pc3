"""Exact closure of one column under bounded-degree polynomial calculus."""
from collections import Counter, deque
from five import P, X, H, J, F
import json
import pathlib

def degree(f):
    return max(map(len, f), default=0)

def order(m):
    return len(m), m

def pivot(f):
    return max(f, key=order)

def reduce_row(f, basis):
    f = P(f)
    while f:
        m = pivot(f)
        if m not in basis:
            break
        f = f - f[m] * basis[m]
    return f

def closure(D):
    variables = [X(i) for i in range(5)]
    a,b,c,d,e = variables
    pending = deque([F(v) for v in variables]+[H(e),J(*variables)])
    basis = {}
    while pending:
        f = reduce_row(pending.popleft(),basis)
        if not f:
            continue
        m = pivot(f)
        f = f[m] * f
        basis[m] = f
        if degree(f) < D:
            pending.extend(f*v for v in variables)
    test = reduce_row(H(b),basis)
    print('local', D, 'pivots', len(basis), sorted(Counter(map(len,basis)).items()), 'remainder',test)
    if D == 6 and test:
        rows = [[[list(m),w] for m,w in sorted(row.items())] for row in basis.values()]
        pathlib.Path(__file__).with_name("local6.json").write_text(json.dumps(rows,separators=(',',':')))

if __name__ == '__main__':
    for D in (5,6,7):
        closure(D)
