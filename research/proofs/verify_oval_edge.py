"""Exact killed walks and high-precision Gram checks for the short-window limit."""
from fractions import Fraction as Q
from math import isqrt

from mpmath import mp


def walk_checks():
    count = 0
    for e in (Q(0), Q(1, 131072), Q(1, 64)):
        for z in (Q(0), Q(1, 12), Q(1, 2), Q(63, 64), Q(1)):
            s = (1+e)*z
            raw = [Q(0), Q(1)]
            weights = [Q(1)]
            for j in range(23):
                assert all(x >= 0 for x in weights) and sum(weights) <= 1
                assert sum(x*y for x, y in zip(weights, raw[1:])) == z**j
                assert abs(raw[-1])+abs(raw[-1]-raw[-2])/2 <= Q(3, 2)
                count += 1
                raw.append(s*raw[-1]-e*raw[-2])
                nxt = [Q(0)]*(len(weights)+1)
                for i, x in enumerate(weights):
                    nxt[i+1] += x/(1+e)
                    if i:
                        nxt[i-1] += e*x/(1+e)
                weights = nxt
    print(f"{count} exact walk and extrapolation checks")


def height(a, b, z):
    return mp.acosh((2*z+a+b)/(b-a))


def edge_checks():
    # n-node cosine quadrature is exact for products up to degree 2n-2.
    count = 0
    with mp.workdps(120):
        for e, ell in ((0, 0), (mp.mpf(1)/64, 1), (mp.mpf(1)/64, 0),
                       (mp.mpf(1)/131072, mp.mpf(1)/16)):
            c = 1+ell*e
            a, b = mp.mpf(0), c/4
            left, right = a/(1+e), b/(1+e)
            end = height(left, right, 1)
            reference = height(0, mp.mpf(1)/4, 1)
            if e == 0 or ell == 1:
                assert mp.almosteq(end, reference)
            else:
                assert end > reference
            for n in (4, 9, 16, 24):
                rows = []
                for j in range(n):
                    z = -(a+b)/2-(b-a)/2*mp.cos((j+mp.mpf('.5'))*mp.pi/n)
                    v = [1, z]
                    for _ in range(2, n):
                        v.append(z*v[-1]-e*v[-2])
                    rows.append(v)
                m = mp.matrix(rows)
                eig = mp.eigsy(m.T*m/n, eigvals_only=True)
                assert eig[0] > mp.mpf('1e-95')
                for missing in (1, isqrt(n)):
                    k = n-missing
                    val = mp.sqrt(eig[missing-1])/2
                    assert mp.exp(-n*end)/(4*n**3) <= val
                    for h in (0, mp.mpf(1)/2, mp.mpf(7)/8, mp.mpf(63)/64):
                        upper = 4*n**3*mp.exp(missing*height(h, 1, 1)-k*height(left, right, h))
                        assert val <= upper
                        count += 1
    print(f"{count} two-sided inequalities at 120 digits")


if __name__ == "__main__":
    walk_checks()
    edge_checks()
