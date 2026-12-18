"""Exact checks for the two-ray examples in common.md. No measured data."""
from fractions import Fraction as Q

lo, hi = Q(1, 8), Q(1, 4)
tau, L, R = Q(1, 64), Q(2), Q(1, 16384)
M = 1/tau + L*(1 + 2*L/tau)


def image(g, gamma, x, t):
    assert 1 <= x <= 2 and lo <= t <= hi
    return g*gamma*x*t, g*x


def regular(g, gamma, bound):
    # K = g (gamma t, 1), B y = y[1]/g. Worst endpoint controls all t.
    length2 = 1 + (gamma*hi)**2
    assert 0 < g and 0 < gamma and bound >= 1
    assert g*g*length2 <= bound**2 and g*gamma <= bound
    assert 1/g <= bound and tau*tau*length2 <= (g*gamma)**2
    assert 2*tau <= hi-lo <= 1 and tau*bound*(2*bound) <= Q(1, 2)


def local(g, gamma):
    regular(g, gamma, L)
    delta = abs(g-1) + hi*abs(g*gamma-1)
    assert delta**2 >= (g-1)**2 + hi**2*(g*gamma-1)**2
    assert 0 <= R <= Q(1, 8) and 2*R <= hi-lo
    assert M*(delta+2*R*L) <= Q(1, 2) and M*(2*delta) <= R/2
    return delta


def spread2(gamma):
    # sin(angle)^2. Derivative sign for t>=0 is controlled by 1-gamma*t^2.
    assert gamma*hi*hi < 1
    return (gamma-1)**2*hi**2 / ((1+hi**2)*(1+(gamma*hi)**2))


def check():
    regular(Q(1), Q(1), L)
    cases = 0
    for i in range(28, 37):
        g = 1-Q(1, 2**i)
        assert local(g, Q(1)) > 0 and spread2(Q(1)) == 0
        for j in range(40, 57):
            gamma = 1+Q(1, 2**j)
            delta = local(g, gamma)
            s = hi/gamma
            assert image(1, 1, 1, hi) == image(g, gamma, 1/g, s)
            gap = hi-s
            assert gap > 0 and spread2(gamma) > 0
            # hi(1-1/gamma) is attained. Any equal image forces t=gamma*s.
            assert gap == hi*(1-1/gamma)
            assert delta >= 1-g and gap <= hi*(gamma-1)
            # Identical unit normals and shared width, disjoint brightness intervals.
            far = Q(1, 3)
            regular(far, gamma, Q(4))
            regular(Q(1), Q(1), Q(4))
            assert 2*far < 1
            for t in [lo, (lo+hi)/2, hi]:
                for x in [Q(1), Q(3, 2), Q(2)]:
                    for gain, factor in [(Q(1), Q(1)), (far, gamma)]:
                        u, v = image(gain, factor, x, t)
                        assert u/v/(gamma if v < 1 else 1) == t
            cases += 1
    print(f"{cases} pairs with equal normal families and different exact risks")


if __name__ == "__main__":
    check()
