"""Exact checks for the one-column boundary result. No measured PSF inputs."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def energy(x):
    return dot(x, x)


def ray(n, eta, z):
    p = [Q(0), Q(1)]
    for _ in range(n-1):
        p.append(z*p[-1]-eta*p[-2])
    return p[1:], p[:-1]


def fold(eta, b, x):
    out = [Q(0)]*len(x)
    for i, bi in enumerate(b):
        for j in range(i):
            w = eta**j*x[i-j-1]
            out[j] += w*bi
            out[i] -= w*b[j]
    return out


def transformed(eta, b, z):
    n = len(b)
    p, prev = ray(n, eta, z)
    w = fold(eta, b, p)
    u = [a+eta*t for a, t in zip(p, w, strict=True)]
    assert u == [(1+eta*dot(b, prev))*a-eta*dot(b, p)*t
                 for a, t in zip(p, prev, strict=True)]
    return u


def two_tap(n, eta, z):
    # H = I + a S. Normalization by 1/(1+a) cancels in b.
    a = Q(63, 64)
    b = [a*(-a)**i for i in range(n)]
    assert [b[i]+(a*b[i-1] if i else 0) for i in range(n)] == [a]+[0]*(n-1)
    assert 2*eta**2*sum(map(abs, b))**2 > 1
    assert eta**2*energy(b) < (1-eta**2)/100
    u = transformed(eta, b, z)
    assert energy(u) > 0
    # Solve H^T v = u, then test against the original pixel columns.
    v = u.copy()
    for i in reversed(range(n-1)):
        v[i] -= a*v[i+1]
    h = {0: Q(1), 1: a}
    def column(j):
        return [h.get(i-j-1, 0)-z*h.get(i-j, 0)+eta*h.get(i-j+1, 0)
                for i in range(n)]
    assert all(dot(v, column(j)) == 0 for j in range(n-1))
    # Directly convolve the full uncropped object and compare the adjoint.
    x = [Q(j % 7, 7) for j in range(n-1)]
    t = [Q((i*3) % 11, 11) for i in range(n)]
    y = [Q(0)]*n
    for j, val in enumerate(x):
        for shift, c in ((-1, eta), (0, -z), (1, 1)):
            for k, response in h.items():
                i = j+shift+k
                if 0 <= i < n:
                    y[i] += val*c*response
    assert dot(t, y) == dot(x, [dot(t, column(j)) for j in range(n-1)])
    assert dot(v, y) == 0


def sharp(m, eta):
    n = 2*m
    p, v = ray(n, eta, Q(0))
    b = [-x/(eta*energy(v)) for x in v]
    assert eta**2*energy(b)*(1-eta**(2*m)) == 1-eta**2
    assert not any(transformed(eta, b, Q(0)))
    assert p[:2] == [1, 0] and v[:2] == [0, 1]
    if m % 2 == 0:
        # Nonnegative unnormalized kernel, H = eta I + (S^T)^2.
        h = {-2: Q(1), 0: eta, n: eta*b[-1]}
        assert min(h.values()) > 0
        for i in range(n):
            assert sum(h.get(i-j, 0)*b[j] for j in range(n)) == h.get(i+1, 0)
        def dual(w):
            out = []
            for j in range(n):
                out.append((w[j]-(out[j-2] if j >= 2 else 0))/eta)
            return out
        x, y = dual(p), dual(v)
        assert x[0]*y[1]-x[1]*y[0] != 0
        for j in range(n-1):
            col = [h.get(i-j-1, 0)+eta*h.get(i-j+1, 0) for i in range(n)]
            assert dot(x, col) == dot(y, col) == 0
    for w in [p, v]:
        assert w[1]+eta*dot(b, w) == 0
        assert all(w[j+1]+eta*w[j-1] == 0 for j in range(1, n-1))


if __name__ == "__main__":
    rng = Random(20261218)
    trials = 0
    for n, eta, _ in product((1, 2, 3, 7, 23), (Q(0), Q(1, 64), Q(1, 2), Q(1)), range(12)):
        b, x = ([Q(rng.randrange(-8, 9), 8) for _ in range(n)] for _ in range(2))
        w = fold(eta, b, x)
        assert dot(b, w) == 0
        assert energy(w) <= sum(eta**(2*j)*energy(x[:n-j-1]) for j in range(n))*energy(b)
        transformed(eta, b, Q(-1, 4))
        trials += 1
    for size, z in product((96, 128), (Q(0), Q(-1, 8), Q(-65, 256))):
        two_tap(size, Q(1, 64), z)
    for m, eta in product((1, 2, 4, 8, 16), (Q(1, 64), Q(1, 2), Q(9, 10))):
        sharp(m, eta)
    print("skew", trials, "two-tap", 6, "singular", 15, "nonnegative singular", 12)
