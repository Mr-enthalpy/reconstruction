"""Independent exact checks of the two-tap counterexamples. No measured data."""
from fractions import Fraction as Q
from math import comb


def exposure(c, t, x):
    # Shift and direct images mixed before the two band outputs are added.
    f = [c*u+v for u, v in zip(x+[0], [0]+x)]
    g = [u+c*v for u, v in zip(x+[0], [0]+x)]
    return [u+t*v for u, v in zip(f, g)]


def light(c, t, d):
    x = [Q(10, 9)*(c+t), Q(10, 9)*(1+c*t)] + [0]*(d-2)
    assert min(x) >= 0 and x[0] >= 1 and sum(u*u for u in x) <= 4
    return x


def check():
    ranks = tails = aliases = 0
    for c in [Q(0), Q(1, 10), Q(9, 10), 1-Q(1, 2**24)]:
        for d in [2, 3, 6, 10]:
            for t in [Q(0), Q(1, 8), Q(1, 4)]:
                u = (c+t)/(1+c*t)
                normal = [(-u)**j for j in range(d+1)]
                for i in range(d):
                    y = exposure(c, t, [int(i == j) for j in range(d)])
                    assert y[i+1] == 1+c*t > 0
                    assert sum(x*z for x, z in zip(y, normal)) == 0
                    ranks += 1
                for k in range(1, d+1):
                    est = [sum((-1)**(j-l)*comb(j, l)*(1-u)**l
                               for l in range(min(j+1, k))) for j in range(d+1)]
                    assert sum((v-w)**2 for v, w in zip(normal, est)) <= (
                        (1-c)**k * 4**d)**2
                    tails += 1
                if c >= Q(9, 10):
                    s = Q(1, 16)
                    assert exposure(c, t, light(c, s, d)) == exposure(c, s, light(c, t, d))
                    aliases += 1
    for c, value in [(Q(0), 17), (Q(1, 10), 19)]:
        a, b = c, (c+Q(1, 8))/(1+c/8)
        assert (2+a+b)/(b-a) == value
        assert (b-a)/(1-a*b) == Q(1, 8)
    return ranks, tails, aliases


if __name__ == "__main__":
    print("Columns, truncated powers, strict aliases:", check())
