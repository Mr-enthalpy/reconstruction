"""Exact scalar checks for the ray extrapolation and the finite pencil identity."""

from fractions import Fraction as Q
from math import comb, prod


def check(n):
    # Product reciprocal has alternating, individually enormous residues.
    a = [-Q(i, 4 * n) for i in range(n)]
    c = [Q(1) / prod(t - u for u in a if u != t) for t in a]
    x = Q(1, 1) - Q(1, 8 * n**3)
    h = Q(1, 4 * n**3)
    assert h * n**3 < min(x - t for t in a)
    points = [x + j**2 * h for j in range(1, n + 1)]
    assert min(points) > 1
    weights = [prod((x - z) / (y - z) for z in points if z != y)
               for y in points]
    for i, w in enumerate(weights, 1):
        assert w == (-1)**(i - 1) * Q(2 * comb(n, i), comb(n + i, i))

    def denom(z):
        return prod(z - t for t in a)

    def kernel(z):
        return sum(b / (z - t) for b, t in zip(c, a))

    assert kernel(x) * denom(x) == 1
    values = [kernel(y) for y in points]
    assert kernel(x) == sum(w * v * denom(y) for w, v, y in
                            zip(weights, values, points)) / denom(x)
    assert abs(kernel(x)) <= 6 * n * max(map(abs, values))

    # F is one right shift, G appends a zero. v(t)=(1,t,...,t^d).
    d = n + 2
    u = [Q((-1)**i, i + 1) for i in range(d)]
    z = points[-1]
    g = u + [Q(0)]
    y = [Q(2)] + u
    y = [v - z * w for v, w in zip(y, g)]

    def dot(vec, t):
        return sum(v * t**i for i, v in enumerate(vec))

    lhs = sum(b * dot(y, t) / (z - t) for b, t in zip(c, a))
    rhs = 2 * kernel(z) - sum(b * dot(g, t) for b, t in zip(c, a))
    assert lhs == rhs
    return sum(abs(b / (x - t)) for b, t in zip(c, a)) / abs(kernel(x))


if __name__ == "__main__":
    ratios = [check(n) for n in range(1, 33)]
    assert ratios[-1] > 10**40
    print(f"32 rational checks, cancellation factor {float(ratios[-1]):.4g}")
