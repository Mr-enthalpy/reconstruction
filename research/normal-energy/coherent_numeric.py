"""Scalar simulation only. Integrate complex fields, then test (37)-(41)."""
from itertools import product

import numpy as np
from numpy.polynomial.legendre import leggauss


def components(d, s, p, order):
    nodes, weights = leggauss(order)
    m = np.arange(-d, d + 1)[:, None]
    z = m + s + p * nodes
    weights = weights / 2
    main, side = np.sinc(z - 1), np.sinc(z + 1)
    idx = np.arange(d + 1)[:, None] - np.arange(d) + d

    def integrate(v):
        return (v @ weights)[idx]

    G = integrate(np.sinc(z)**2)
    S, L = integrate(main**2), integrate(side**2)
    C = integrate(main * side)
    r = s*s + p*p/3
    T = (2*C - s*(S-L))/r
    j = np.arange(d + 1)[:, None] - np.arange(d)
    D = np.where(abs(j) == 1, -.5, 2/np.where(abs(j) == 1, 1, j*j-1))
    assert np.max((1+j*j)*abs(T-D)) < 40*(abs(s)+p)

    return S, L, G, T, integrate, main, side


def kernels(d, s, p, order):
    S, L, G, T, integrate, main, side = components(d, s, p, order)
    r = s*s + p*p/3

    def operator(eta, q, ell):
        amp = q + 1j*np.sqrt(eta-q*q)
        B = integrate(abs(main + amp*side)**2)/(1+eta)
        A = G * ((1+ell*eta)/(1+eta))
        alpha = (eta-s*q)/(1+s*q)
        beta = (1+ell*eta)/(1+s*q)
        gamma = r*q/(1+s*q)
        assert abs(B-(S+alpha*L+gamma*T)/(1+alpha)).max() < 3e-15
        assert abs(A-beta*G/(1+alpha)).max() < 3e-15
        return B, A

    return operator


def collision(op, other, d):
    # Real Euclidean inner products. Jacobian in (scene, ratio) at (x, t).
    B, A = op
    B2, A2 = other
    x = .05/(1+np.arange(d))**2
    x[0] += 1.25
    x[1] += .25
    t = .125
    y = (B+t*A)@x
    v = (-.7)**np.arange(d+1)
    assert abs(v@y - x@(B.T@v+t*(A.T@v))) < 2e-15
    z, u = x.copy(), t
    for _ in range(5):
        M = B2 + u*A2
        J = np.column_stack((M, A2@z))
        delta = np.linalg.solve(J, y-M@z)
        assert abs(v@(J@delta) - delta@(J.T@v)) < 1e-15
        z += delta[:-1]
        u += delta[-1]
    residual = np.max(abs(y - (B2+u*A2)@z))
    assert residual < 2e-15 and min(z) > 0 and z[0] > 1
    assert np.linalg.norm(z) < 2 and 0 < u < .25
    return abs(u-t)


if __name__ == "__main__":
    eta0, q0 = 1/256, 1/32
    for d, mode in product((2, 8, 32, 64), ("shift", "center", "matched", "loss")):
        gaps = []
        for h in (1/128, 1/256, 1/512, 1/1024):
            s = 0. if mode == "center" else h
            p = 0. if mode == "shift" else h
            ell = 0. if mode == "loss" else 1.
            eta1 = eta0 + ((1+eta0)*s*q0 if mode in ("matched", "loss") else 0.)
            op = kernels(d, s, p, 32)
            alt = kernels(d, s, p, 16)
            a, b = op(eta0, 0., ell), op(eta1, q0, ell)
            for t1, t2 in zip(b, alt(eta1, q0, ell), strict=True):
                assert abs(t1-t2).max() < 3e-15
            gaps.append(collision(a, b, d))
        slope = np.log2(np.array(gaps[:-1])/gaps[1:])
        print(d, mode, slope)
        err = abs(slope - (2 if mode in ("matched", "center") else 1))
        assert err[2] < err[1] < err[0] and err[2] < .04
