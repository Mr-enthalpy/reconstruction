"""Rational ranks for candidate support tests. No empirical input.

Columns are the upper triangle of each second moment, its derivative in
power at positive candidates, and the nuisance basis. Pivot elimination
uses integers, with column denominators cleared and row content removed.
"""
from fractions import Fraction as Q
from math import gcd, lcm, prod

from verify_spread import atom, band, certificate, derivative, jump


def rank(columns, size):
    pivots = {}
    for column in columns:
        denominator = lcm(*(q.denominator for q in column))
        row = [q.numerator*(denominator//q.denominator) for q in column]
        for j in range(size):
            if not row[j]:
                continue
            if j not in pivots:
                pivots[j] = row
                break
            p = pivots[j]
            u, v = row[j], p[j]
            for k in range(j, size):
                row[k] = row[k]*v-u*p[k]
            div = gcd(*row[j+1:])
            if div > 1:
                for k in range(j+1, size):
                    row[k] //= div
        if len(pivots) == size:
            break
    return len(pivots)


def table(n, candidates, exterior=False):
    keys = [(i, j) for i in range(n) for j in range(i, n)]
    columns = [[Q(j-i == r) for i, j in keys] for r in range(n)]
    if exterior:
        outside = atom(n, Q(0), -Q(1, 9))
        columns.append([outside[key] for key in keys])
    for t in candidates:
        for s in range(1, 2*n):
            z = -Q(s, 8*n)
            for f in ([atom, derivative] if t else [atom]):
                column = f(n, t, z)
                columns.append([column[key] for key in keys])
    return len(keys)-rank(columns, len(keys))


def mul(p, q):
    r = [Q(0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i+j] += a*b
    return r


def evaluate(p, x):
    return sum(c*x**i for i, c in enumerate(p))


def factored(m, roots):
    """FactorRows with no extension beyond the exact acquisition window."""
    n = max(j for _, j in m)+1
    assert len(roots)+4 <= n
    q = [jump(m, i, 0) for i in range(len(roots)+1)]
    z = [Q(0)]*len(q)
    start = end = Q(1)
    for v in reversed(roots):
        slope = end-start
        q = [q[i+1]-v*q[i] for i in range(len(q)-1)]
        z = [z[i+1]-v*z[i]-(slope*band(m, i) if slope else 0)
             for i in range(len(z)-1)]
        start *= -v
        end *= 1-v
    return q[0], z[0]


def balanced(m, roots, other):
    p0 = prod(v*v for v in roots)
    p1 = prod((1-v)**2 for v in roots)
    gain = (p1-p0)/prod(1-v for v in other)
    w, z = factored(m, roots*2)
    a = m[0, 0]-m[1, 1]
    return w, p0*a+z-gain*factored(m, [Q(0), *other])[1]


def witness(candidates):
    poly = [Q(1)]
    for v in candidates:
        poly = mul(poly, [v*v, -2*v, Q(1)])
    kappa = 1-poly[0]/sum(poly)
    target = mul(poly, [Q(1), -kappa])
    # target = target[0] + X(1-X)*coeff
    coeff = []
    for a in target[1:-1]:
        coeff.append(a+(coeff[-1] if coeff else 0))
    assert target[-1] == -coeff[-1]
    n = 2*len(candidates)+5
    z = -Q(1, 5)
    for x in [*candidates, Q(0), Q(1, 80), Q(1, 4)]:
        m = atom(n, x, z)
        val = target[0]*(m[0, 0]-m[1, 1])+sum(a*band(m, i) for i, a in enumerate(coeff))
        assert val == (1-z*z)*evaluate(target, x)
        assert balanced(m, candidates, candidates*2)[1] == val
        short = atom(n-1, x, z)
        w, h = balanced(short, candidates, candidates)
        root = prod(x-v for v in candidates)
        gain = (sum(poly)-poly[0])/prod(1-v for v in candidates)
        assert w == x*(1-x)*root**2
        assert h == (1-z*z)*(root**2-gain*x*root)
        assert (w == h == 0) == (x in candidates)
        zero = atom(n-3, x, z)
        q = factored(zero, candidates[:-1]*2)[0]
        assert (q == 0) == (x == 0 or x in candidates[:-1])
        assert Q(9, 16)*evaluate(poly, x) <= val <= evaluate(poly, x)
        if len(candidates) == 1:
            assert val*(1-candidates[0])**2 == certificate(m, candidates[0])
        # The first exact test uses only the jump at r=0.
        assert sum(a*jump(m, i, 0) for i, a in enumerate(poly)) == x*(1-x)*evaluate(poly, x)


if __name__ == "__main__":
    for count in (1, 2, 3, 4):
        positive = [Q(j, 64*(count+1)) for j in range(1, count+1)]
        witness(positive)
        d = 2*count
        codim = [table(d+i, positive) for i in (3, 4, 5)]
        assert codim == [0, 1, 4]
        assert table(d+4, positive, exterior=True) == 1
        zero = [Q(0), *positive[:-1]]
        codim_zero = [table(d+i, zero) for i in (1, 2, 3)]
        assert codim_zero == [0, 1, 3]
        print(count, codim, codim_zero)
