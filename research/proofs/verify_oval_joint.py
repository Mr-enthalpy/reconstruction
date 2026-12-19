"""Rational witness checks for arbitrary pairs of passive satellite strengths."""
from fractions import Fraction as Q
from itertools import combinations, product


def image(x, e, ell, t):
    # Scatter each point to its actual detector bins. Drop only the left spill.
    y = [Q(0)]*(len(x)+1)
    for j, v in enumerate(x):
        y[j+1] += v
        y[j] += (1+ell*e)*t*v
        if j:
            y[j-1] += e*v
    return [v/(1+e) for v in y]


def check_scene(x):
    assert min(x) >= 0 and x[0] >= 1 and sum(v*v for v in x) <= 4


def triple(n, e, f, v, r):
    z = Q(9, 8)*(1+e)
    return [z*(1+f+v*r), z*(r+v), z]+[Q(0)]*(n-3)


def check():
    strengths = [Q(0), Q(1, 2**48), Q(1, 1024), Q(1, 64)-Q(1, 2**48), Q(1, 64)]
    count = saturated = negative = 0
    for e, f in combinations(strengths, 2):
        gap = f-e
        for n, ell, a, span in product((3, 4, 15), (0, Q(1, 16), Q(1, 2), 1),
                                      (Q(0), Q(1, 8), Q(249, 1000)),
                                      (gap/12, gap/9, gap/8, Q(1, 8))):
            b = min(a+span, Q(1, 4))
            for w in (Q(0), min(b-a, gap/9)/2, min(b-a, gap/9)):
                t = a+w
                u, v = (1+ell*e)*t, (1+ell*f)*a
                r = (u-v)/gap
                assert -Q(1, 4) <= r <= Q(1, 8)
                x, y = triple(n, e, f, v, r), triple(n, f, e, u, r)
                check_scene(x)
                check_scene(y)
                assert image(x, e, ell, t) == image(y, f, ell, a)
                count += 1
                saturated += t == b
                negative += r < 0
    print(f"{count} exact three-point pairs, {saturated} endpoint pairs, {negative} negative r")


if __name__ == "__main__":
    check()
