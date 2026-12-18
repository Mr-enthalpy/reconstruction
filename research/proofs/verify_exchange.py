"""Finite E and four equally spaced unit roots. Exact Gaussian rationals."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random


class Z:
    def __init__(self, a=0, b=0):
        self.a, self.b = Q(a), Q(b)

    def __add__(self, other):
        return Z(self.a+other.a, self.b+other.b)

    def __sub__(self, other):
        return Z(self.a-other.a, self.b-other.b)

    def __mul__(self, other):
        return Z(self.a*other.a-self.b*other.b, self.a*other.b+self.b*other.a)

    def norm2(self):
        return self.a*self.a+self.b*self.b

    def __truediv__(self, other):
        q = other.norm2()
        return self*Z(other.a/q, -other.b/q)


def volume2(nodes):
    return prod((a-b).norm2() for a, b in combinations(nodes, 2))


def cardinal(nodes, i, x):
    return prod(((x-y)/(nodes[i]-y) for j, y in enumerate(nodes) if i != j), start=Z(1))


def power(x, j):
    return prod([x]*j, start=Z(1))


def check(E, n, k):
    circle = (Z(1), Z(0, 1), Z(-1), Z(0, -1))
    def optimum(j):
        return max((a+b for a, b in product(combinations(E, j), combinations(circle, n-j))),
                   key=volume2)
    nodes, dual = optimum(k), optimum(k+1)
    ratio2 = volume2(dual)/volume2(nodes)
    for x in E:
        l = [cardinal(nodes, i, x) for i in range(n)]
        assert all(c.norm2() <= ratio2 for c in l[k:])
        err = Q(0)
        for j in range(n):
            y = sum((l[i]*power(nodes[i], j) for i in range(n)), Z())
            assert (y-power(x, j)).norm2() == 0
            err += (y.a-sum(l[i].a*power(nodes[i], j).a for i in range(k)))**2
        assert err <= n*(n-k)**2*ratio2
    for i in range(k+1):
        values = [cardinal(dual, i, x) for x in circle]
        assert max(y.norm2() for y in values)*ratio2 <= 1
        coeff = [sum((values[j]/power(circle[j], p) for j in range(4)), Z())/Z(4)
                 for p in range(n)]
        assert sum(a.norm2() for a in coeff)*4 == sum(y.norm2() for y in values)
        for j in range(k+1):
            v = sum((a*power(dual[j], p) for p, a in enumerate(coeff)), Z())
            assert v.a == int(i == j) and v.b == 0


if __name__ == "__main__":
    rng = Random(20261218)
    trials = 0
    for n in (2, 3, 4):
        for k in range(1, n):
            for _ in range(5):
                E = [Z(Q(i, 256)) for i in sorted(rng.sample(range(65), 6))]
                check(E, n, k)
                trials += 1
    print("exact finite exchange", trials)
