"""Scalar simulation only. Check the finite hypotheses of equation39."""
from itertools import product

import numpy as np
from mpmath import mp

from coherent_numeric import components, kernels
from split_numeric import coords, probes


def norm(a):
    return np.linalg.norm(a, 2)


def stable_cross(d, s, p, order):
    # Average u² times the remaining coefficient. The discarded term is
    # (u-s) times a constant sequence, exactly zero after averaging.
    nodes, weights = np.polynomial.legendre.leggauss(order)
    m = np.arange(-d, d+1)[:, None]
    u = s + p*nodes
    f = np.sinc(u)**2
    assert abs(u).max() < 1.e-3
    v = (np.pi*u)**2
    rem = np.pi**2*(-1/3 + v*(2/45 - v/315))
    side = abs(m) == 1
    a, b = m-1+u, m+1+u
    a, b = np.where(side, 1, a), np.where(side, 1, b)
    den = np.where(side, 2*m+u, 1)
    h = np.where(side, -m*f/den+m*u*rem-s*m*(rem-f/den**2),
                 2*f/(a*b)-s*(f/a**2-f/b**2))
    j = np.arange(d+1)[:, None]-np.arange(d)
    r = s*s+p*p/3
    assert r > 0
    return (h @ ((weights/2)*(u*u/r)))[j+d]


def reference(d, scale):
    # Evaluate the original, subtractive expression at 80 decimal digits.
    with mp.workdps(80):
        x, w = mp.gauss_quadrature(16, "legendre")
        s = mp.mpf(scale)
        vals = []
        for m in range(-d, d+1):
            parts = []
            for node, weight in zip(x, w, strict=True):
                z = m+s+s*node
                left, right = mp.sincpi(z-1), mp.sincpi(z+1)
                parts.append(weight*(2*left*right-s*(left**2-right**2)))
            vals.append(float(mp.fsum(parts)/(2*(s*s+s*s/3))))
        j = np.arange(d+1)[:, None]-np.arange(d)
        return np.array(vals)[j+d]


def check(d, mode, sign, scale, order, stable):
    eta, q = 2.**-18, 2.**-25
    s = 0. if mode == "center" else sign*scale
    p = 0. if mode == "shift" else scale
    ell = 0. if mode == "loss" else 1.
    r = s*s+p*p/3
    k = (1-ell)*s
    other = eta + ((1+eta)*s*q if mode in ("loss", "matched") else 0)
    states = [(eta, 0.), (other, q)]
    assert all(z*z <= e for e, z in states)
    S, U, G, W, *_ = components(d, s, p, order)
    if stable:
        W = stable_cross(d, s, p, order)
    op = kernels(d, s, p, order)
    mats = [op(e, z, ell) for e, z in states]
    # Evaluate differences before cancellation. The matched alpha difference
    # vanishes algebraically even if the product is tiny.
    A = 0. if mode in ("loss", "matched") else s*q*(1+eta)/(1+s*q)
    Q = -q/(1+s*q)
    B, H = ell*A-k*Q, r*Q
    delta = max(abs(A), abs(B), abs(H))
    L, tau, R = 5, 1/128, 2.**-19
    M = 1/tau + L*(1+2*L/tau)
    assert 2*tau <= .25 and 2*tau*L*L <= .5 and 2*R <= .25
    assert M*(8*L*delta+2*R*L) <= .5 and M*16*L*delta <= R/2
    assert max(norm(U), norm(.25*G), norm(W)) <= L
    main, slope = np.eye(d+1)[:, 1:], np.eye(d+1)[:, :-1]
    for (e, z), (base, deriv) in zip(states, mats, strict=True):
        alpha, v = coords(e, z, s)
        assert .5 <= 1+alpha <= 2
        assert norm(deriv-slope) <= .01
        for u in (0., .25):
            K = base+u*deriv
            numerator = S+u*G+alpha*U+(ell*alpha-k*v)*u*G+r*v*W
            assert norm((1+alpha)*K-numerator) < 5e-15
            assert norm(K-main-u*slope) <= .01
    pair, rows, scenes = probes(d, ell, k, r)
    # Independent response columns, scaled by the first entry of the normal.
    j = np.arange(d+1)[:, None]-np.arange(d)
    D = np.where(abs(j) == 1, -.5, 2/np.where(abs(j) == 1, 1, j*j-1))
    left = np.eye(d+1, d, k=1)
    errors = []
    for i in pair:
        t, x = scenes[i]
        assert min(x) >= 0 and norm(x) <= 2
        f = (-t)**np.arange(d+1)
        a, b, h = (f@T@x for T in (left, t*slope, D))
        assert norm(rows[i]-[a+ell*b, r*h-k*b]) < 1e-14
        for base, deriv in mats:
            K = base + t*deriv
            n = np.linalg.svd(K, full_matrices=True)[0][:, -1]
            n /= n[0]
            assert norm(n) <= 2 and norm(n@K) < 5e-15
            errors.extend(abs(v-n@T@x) for v, T in ((a, U), (b, t*G), (h, W)))
    return max(errors)*576/(3/16-1/16)


def check_odd():
    a = np.pi**2/3
    lam = (a+.25)/(a-.25)
    blind = np.sqrt((lam-1)/(1-lam/3))
    largest = 0.
    for ratio in (0., blind, 1., 3.):
        for exp in (12, 14, 16):
            s = 2.**-exp
            p = ratio*s
            z = s*(s*s+p*p)/(s*s+p*p/3)
            T = stable_cross(3, s, p, 32)
            y1, y2 = ((T[j, 0]-T[0, j])/2 for j in (1, 2))
            g = -9*y2/8
            h = (y1-g/4)/a
            err = max(abs((g+h)/2-s), abs((g-h)/2-z))
            largest = max(largest, err/(s+p)**2)
            assert err <= 296*(s+p)**2
            if ratio == blind:
                assert abs(y1) < 100*s**3 and abs(y2) > s
    print("odd", blind, largest)


if __name__ == "__main__":
    check_odd()
    cases = [(d, m, z) for d, m, z in product(
        (2, 8, 32, 64), ("center", "matched", "shift", "loss"), (-1, 1))
        if m != "center" or z > 0]
    for exp in (15, 16, 17):
        for stable in (False, True):
            ratios = np.array([[check(*case, 2.**-exp, order, stable) for case in cases]
                               for order in (16, 32)])
            diff = abs(ratios[0]-ratios[1]).max()
            print(exp, stable, len(cases), ratios.max(), diff)
            assert ratios.max() < 1
            if stable:
                assert diff < 1e-9
    for exp in (15, 25, 35, 45):
        s = 2.**-exp
        a = stable_cross(32, s, s, 16)
        b = stable_cross(32, s, s, 32)
        assert norm(a-b) < 1e-13
        exact = reference(32, s)
        print("reference", exp, norm(a-exact))
        assert norm(a-exact) < 1e-13
        if exp == 15:
            raw = components(32, s, s, 32)[3]
            print("subtractive", exp, norm(raw-exact))
