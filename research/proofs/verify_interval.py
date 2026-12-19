"""Independent high-precision checks for the two interval observables."""
from itertools import combinations

from mpmath import mp


def invariants(a, b):
    # Parameter convention in mpmath. Cross-check against the AGM and
    # against bisection on radius, without using the inverse endpoints.
    A, B = (1+a)/(1-a), (1+b)/(1-b)
    m = (A/B)**2
    K, Kp = mp.ellipk(m), mp.ellipk(1-m)
    M, V = mp.pi*B/(2*Kp), mp.pi*K/Kp
    edge = mp.acosh((2+a+b)/(b-a))
    assert abs(M-mp.agm(A, B)) < mp.mpf('1e-75')
    return mp.log(M), V, edge


def recover(edge, value):
    lo, hi = mp.mpf(0), mp.mpf(1)/4
    for _ in range(240):
        r = (lo+hi)/2
        x = ((1-r)/(1+r))**2
        if mp.pi*mp.ellipk(x)/mp.ellipk(1-x) > value:
            lo = r
        else:
            hi = r
    r = (lo+hi)/2
    w = r*mp.cosh(edge)-1
    return tuple((w-v)/(w+v) for v in (1+r, 1-r))


def test():
    with mp.workdps(100):
        intervals = list(combinations([mp.mpf(i)/64 for i in range(17)], 2))
        intervals += [(mp.mpf('0.25')-mp.power(10, -j), mp.mpf('0.25'))
                      for j in (4, 8, 12, 24, 36)]
        data = [(a, b, *invariants(a, b)) for a, b in intervals]
        errors = []
        for a, b, _, value, edge in data:
            x, y = recover(edge, value)
            errors.append(max(abs(a-x), abs(b-y)))
        assert max(errors) < mp.mpf('1e-34')
        pairs = 0
        for (a, b, m, v, e), (c, d, n, w, f) in combinations(data, 2):
            dist = max(abs(a-c), abs(b-d))
            assert dist <= abs(m-n)/2+4*abs(v-w)/15
            assert dist <= 2*abs(e-f)+41*abs(v-w)/18
            pairs += 1

        # Rational witnesses for each missing observable.
        q = mp.mpf
        M, V, _ = invariants(q(0), q(1)/8)
        N, W, _ = invariants(q(1)/8, q(16)/65)
        tol = q('1e-80')
        assert abs(V-W) < tol and mp.exp(M) < q(9)/7 < mp.exp(N)
        assert abs(mp.exp(N-M)-q(9)/7) < tol
        assert abs(invariants(q(0), q(1)/9)[2]-invariants(q(1)/8, q(1)/4)[2]) < tol
        M, V, _ = invariants(q(0), q(9)/41)
        N, W, _ = invariants(q(1)/9, q(9)/73)
        assert abs(M-N) < tol and abs(2*V-W) < tol
        print(len(data), 'intervals,', pairs, 'pairs, worst endpoint error',
              mp.nstr(max(errors), 6))


if __name__ == '__main__':
    test()
