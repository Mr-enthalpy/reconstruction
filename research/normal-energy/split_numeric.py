"""Conditional scalar model. Check the hypotheses of Passive.Coherent.witness."""
from itertools import combinations, product
import numpy as np
from coherent_numeric import kernels


def coords(eta, q, s):
    return np.array([(eta-s*q)/(1+s*q), q/(1+s*q)])


def probes(d, ell, k, r):
    i = np.arange(d+1)
    f = np.where(i == 1, -.5, 2/np.where(i == 1, 1, i*i-1))
    j = abs(i-1)
    g = np.where(j == 1, -.5, 2/np.where(j == 1, 1, j*j-1))
    rows = []
    scenes = []
    for t, added in ((1/16, False), (3/16, False), (1/16, True)):
        p = (-t)**i
        x = np.zeros(d)
        x[0] = 5/4
        a = 5/4*np.array([t*ell, -t*k+r*(p@f)])
        if added:
            x[1] = .25
            a += .25*np.array([1-t*t*ell, t*t*k+r*(p@g)])
        rows.append(a)
        scenes.append((t, x))
    pair = max(combinations(range(3), 2), key=lambda ij:
               abs(np.linalg.det([rows[i] for i in ij])))
    return pair, np.array(rows), scenes


def check(d, mode, sign):
    eta = 1/65536
    q = 1/512
    s = 0 if mode == "center" else sign/8192
    p = 0 if mode == "shift" else 1/8192
    ell = 0 if mode == "loss" else 1
    eta2 = eta + ((1+eta)*s*q if mode in ("matched", "loss") else 0)
    assert q*q <= eta2
    r, k = s*s+p*p/3, (1-ell)*s
    pair, rows, scenes = probes(d, ell, k, r)
    aq = coords(eta, 0, s)-coords(eta2, q, s)
    A, Q = aq
    diam = max(abs(A), abs(ell*A-k*Q), abs(r*Q))
    gap = diam/8
    F = rows@aq
    assert gap <= 48*sum(abs(F[i]) for i in pair)
    op = kernels(d, s, p, 32)
    B1, D1 = op(eta, 0, ell)
    B2, D2 = op(eta2, q, ell)
    chosen = max(pair, key=lambda i: abs(F[i]))
    tests = []
    for i in pair:
        t, x = scenes[i]
        K = B2+t*D2
        E = B1+t*D1-K
        J = np.column_stack([K, D2@x])
        # n is half of the left null vector with first entry 1.
        n = np.linalg.solve(J.T, np.eye(d+1)[-1])
        n /= 2*n[0]
        assert np.linalg.norm(n) < 1 and max(abs(K.T@n)) < 2e-15
        assert abs(F[i]-2*n@E@x) <= gap/192
        # J at (x,t), as well as the two fixed state operators, Euclidean adjoints.
        z = (-.7)**np.arange(d+1)
        for mat in (J, K, E, B1, B2, D1, D2):
            u = np.cos(np.arange(mat.shape[1]))
            assert abs(z@(mat@u) - (mat.T@z)@u) < 3e-15
        tests.append((K, E, J))
    delta = max(np.linalg.norm(E, 2) for _, E, _ in tests)
    L = np.linalg.norm(D2, 2)
    M = max(1/np.linalg.svd(J, compute_uv=False)[-1] for _, _, J in tests)
    R = 4*M*delta
    assert M*(delta+2*R*L) <= .5 and delta*R <= gap/768 and R < 1/16
    for i in pair:
        assert M*delta*np.linalg.norm(scenes[i][1]) <= R/2
        assert np.linalg.norm(scenes[i][1])+R <= 2
    K, E, J = tests[pair.index(chosen)]
    t, x = scenes[chosen]
    w, u = np.zeros(d), 0.
    for _ in range(8):
        joint = np.linalg.solve(J, E@(x+np.maximum(-w, 0))-u*(D2@np.maximum(w, 0)))
        w, u = joint[:-1], joint[-1]
    assert gap <= 1536*L*abs(u) and max(np.linalg.norm(w), abs(u)) <= R
    left, right = x+np.maximum(-w, 0), x+np.maximum(w, 0)
    for obj in (left, right):
        assert min(obj) >= 0 and obj[0] >= 1 and np.linalg.norm(obj) <= 2
    y = (B1+t*D1)@left
    yp = (B2+(t+u)*D2)@right
    assert 0 < t+u < .25 and max(abs(y-yp)) < 3e-15
    return pair, abs(u)/diam, max(abs(y-yp))


if __name__ == "__main__":
    results = [check(d, mode, sign) for d, mode, sign in
               product((2, 8, 32, 64), ("center", "matched", "shift", "loss"), (-1, 1))
               if not (mode == "center" and sign == -1)]
    print(len(results), sorted({p for p, _, _ in results}),
          "min gap/diameter", min(g for _, g, _ in results),
          "largest residual", max(r for _, _, r in results))
