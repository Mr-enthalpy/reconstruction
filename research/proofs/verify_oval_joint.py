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


def check_two():
    hits = touches = separated = 0
    for e, f in combinations([Q(0), Q(1, 1024), Q(1, 128), Q(1, 64)], 2):
        for a, ell in product((Q(0), Q(1, 8), Q(1, 5)), (Q(0), Q(1, 2), Q(1))):
            ce, cf = 1+ell*e, 1+ell*f
            v = cf*a
            contact = v/ce
            for b in (contact-Q(1, 2**32), contact, contact+Q(1, 2**32), Q(1, 4)):
                if b <= a:
                    continue
                if ce*b < v:
                    # The two-coordinate necessary identity has negative left side.
                    assert ce*b-v < 0 and 1-2*cf*b > 0
                    separated += 1
                    continue
                u = min(ce*b, v+(f-e)/8)
                r = (u-v)/(f-e)
                t = u/ce
                assert a < t <= b and min(b-a, (f-e)/9) <= t-a
                x = [(1+e)*(1+v*r), (1+e)*r]
                y = [(1+f)*(1+u*r), (1+f)*r]
                check_scene(x)
                check_scene(y)
                assert image(x, e, ell, t) == image(y, f, ell, a)
                hits += 1
                touches += ce*b == v
    a, b = Q(1, 8), Q(129, 1024)
    assert b < (1+Q(1, 64))*a and b == (1+Q(1, 128))*a
    assert 9*(b-a) <= Q(1, 64) and (b-a)/2 == Q(1, 2048)
    print(f"{hits} two-point pairs, {touches} contacts, {separated} separated intervals")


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
    check_two()
