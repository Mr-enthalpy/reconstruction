"""Exact disk fold checks, including the diagonal and reflected pairs."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt

from pathlib import Path
from runpy import run_path

import numpy as np
from mpmath import mp
from scipy.special import ellipk


def distance(x, y):
    return abs(x-y)/(1-x*y)


def disk():
    count = coincident = reflected = 0
    for s in (Q(1, 4), Q(1, 5), Q(1, 64), Q(1, 10**12)):
        r = 2*s/(1+s*s)

        def flip(x):
            return (r-x)/(1-r*x)

        def fold(x):
            return x*flip(x)

        left = [s*i/16 for i in range(17)]
        nodes = left + [flip(x) for x in reversed(left[:-1])]
        assert nodes == sorted(set(nodes)) and nodes[-1] == r
        assert [fold(x) for x in left] == sorted({fold(x) for x in nodes})
        for x, y in product(nodes, repeat=2):
            a, b = distance(x, y), distance(x, flip(y))
            c = distance(fold(x), fold(y))
            assert flip(flip(x)) == x and fold(flip(x)) == fold(x) <= s*s
            assert c == a*b
            for t in (Q(1), Q(1, 8), Q(1, 2**100)):
                assert max(t*t, c) <= max(t, a)*max(t, b) <= max(t, c)
            count += 1
            coincident += x == y
            reflected += x == flip(y)
    print(count, "ordered pairs,", coincident, "diagonal,", reflected, "reflected")


def check_periods():
    # Compare independent elliptic evaluations with the recurrence and
    # the elementary comparison bound. Use enough precision for the
    # squared radius in both complementary moduli.
    with mp.workdps(180):
        def value(r):
            k = (1-r)/(1+r)
            u = 2*mp.sqrt(r)/(1+r)
            a, b = mp.ellipk(k*k), mp.ellipk(u*u)
            assert abs(k*k+u*u-1) < mp.mpf("1e-175")
            assert -mp.log(u) <= a <= -mp.log(u)+1+mp.pi
            assert mp.pi/2 <= b <= mp.pi/(2*k)
            return mp.pi*a/b

        errors = []
        for r in [mp.mpf(1)/2, mp.mpf(1)/4, mp.mpf(1)/256] + [
                mp.power(10, -j) for j in range(1, 50, 2)]:
            s = r/(1+mp.sqrt(1-r*r))
            errors.append(abs(value(s*s)-2*value(r)))
        assert max(errors) < mp.mpf("1e-76")
        print(len(errors), "period doublings, worst difference", mp.nstr(max(errors), 5))


def check_peak():
    rule = run_path(str(Path(__file__).with_name("verify_variation.py")))["disk_rule"]
    errors = []
    for a, b in ((0, .25), (.05, .25), (.1, .2), (.2, .21), (.23, .231), (0, 1/3)):
        A, B = (1+a)/(1-a), (1+b)/(1-b)
        peak = np.pi*B/(2*ellipk(1-(A/B)**2))
        for n in (24, 48):
            x, weight = rule(a, b, n)
            direct = weight @ ((1+x)/(1-x))
            errors.append(abs(direct-peak))
            assert A < direct < B
    assert max(errors) < 2e-13
    print(len(errors), "peak integrals, worst difference", max(errors))


def check_onset():
    # Outward rounding with exact rational arithmetic. The elliptic library
    # is deliberately not used for this certificate.
    scale = 10**18
    x = X = Q(5, 3)
    y = Y = Q(1)
    for _ in range(4):
        l = Q(isqrt(int(x*y*scale**2)), scale)
        u = Q(isqrt(int(X*Y*scale**2)) + 1, scale)
        assert l*l <= x*y <= X*Y <= u*u
        x, X, y, Y = (x+y)/2, (X+Y)/2, l, u
    assert Q("1.31207850121651849") < y <= X < Q("1.31207850121651850")
    print("quarter interval AGM enclosure", y, X)

    # Direct test of the signed balancing density and the Abel obstruction.
    # At the critical ratio the density vanishes at zero. Below it a finite
    # interior radius already makes the necessary Poisson integral negative.
    rule = run_path(str(Path(__file__).with_name("verify_variation.py")))["disk_rule"]
    for a, b in ((0, .25), (.05, .25), (.1, .2), (.2, .21), (.23, .231)):
        A, B = (1+a)/(1-a), (1+b)/(1-b)
        rho = np.pi*B/(2*ellipk(1-(A/B)**2))
        x, weights = rule(a, b, 48)
        theta = 2*np.pi*np.arange(256)/256
        P = weights @ ((1-x[:, None]**2)/(1-2*x[:, None]*np.cos(theta)+x[:, None]**2))
        for offset in (-1e-5, 0., 1e-5):
            density = (rho+offset-P)/(rho+offset-1)
            assert abs(density.mean()-1) < 2e-13
            assert density.argmin() == 0
            if offset == 0:
                assert abs(density[0]) < 2e-13 and density[1:].min() > 0
            elif offset < 0:
                z = (1-1e-7)*x
                assert rho+offset < weights @ ((1+z)/(1-z))
                assert density[0] < 0
            else:
                assert density.min() > 0
            for j in range(1, 17):
                moment = np.mean(density*np.exp(1j*j*theta))
                assert abs((rho+offset-1)*moment + weights @ x**j) < 2e-13
    print("15 density checks and 240 complex moment checks")


if __name__ == "__main__":
    disk()
    check_periods()
    check_peak()
    check_onset()
