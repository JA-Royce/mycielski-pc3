"""Symbolic polynomial checks for the general cubic identity. No evaluation on points."""
from five import F, H, J, X


def E(a, b):
    return a*b*b


def B(a, b):
    return E(b, a) - E(a, b)


def edge_sum(a, b):
    return F(a)+F(b)-(a+b)*H(a-b)


def step(s, w, t):
    # RHS minus E(s,w)+E(w,t) in the two-edge identity.
    return t*H(s-w)-s*H(t-w)-edge_sum(t, w)


def column(levels):
    path = levels[::-2] + levels[-2::-2][::-1]
    return path[0] + sum(B(s, t) for s, t in zip(path, path[1:]))


def equal(a, b):
    if a != b:
        raise ValueError('polynomial mismatch')


def test(r):
    a = [X(i) for i in range(r)]
    b = [X(i+r) for i in range(r)]
    ranks = list(range(r))[::-1] + list(range(r))
    z = [(a if j % 2 == 0 else b)[h] for j, h in enumerate(ranks)]
    terms = sum((-1)**j * step(*z[j:j+3]) for j in range(2*r-2))
    rhs = terms + edge_sum(z[0], z[1])-z[1]*H(z[0])-z[-2]*H(z[-1])
    equal(column(a)+column(b), rhs)
    if r == 5:
        equal(J(*a), -column(a)+a[2]*H(a[-1]))


if __name__ == '__main__':
    s, w, t = X(0), X(1), X(2)
    equal(E(s, w)+E(w, s), edge_sum(s, w))
    equal(B(s, t)+s-t, E(s, w)+E(w, t)+step(s, w, t))
    for r in range(2, 65):
        test(r)
    print('OK symbolic edge and two-edge identities, telescoping r=2..64, J5 convention')
