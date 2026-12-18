"""Exact lower examples for the five/six/seven purity tests.

All weights are strictly positive. Both Toeplitz terms are strictly
diagonally dominant. No device data. No floating point equalities.
"""
from fractions import Fraction as Q

from verify_moment_split import base, jump, ray, sample, solve


def atom(n, x, z):
    p = ray(n, x, z)
    return {(i, j): p[i]*p[j] for i in range(n) for j in range(i, n)}


def derivative(n, x, z):
    p = ray(n, x, z)
    d = [Q(0), Q(0)]
    for i in range(2, n):
        d.append(z*d[i-1]-x*d[i-2]-p[i-2])
    return {(i, j): p[i]*d[j]+d[i]*p[j] for i in range(n) for j in range(i, n)}


def band(m, i):
    return jump(m, i, 0)-jump(m, i, 2)-jump(m, i+1, 0)


def tests(m, v):
    first = band(m, 0)-v*(1-v)*(m[0, 0]-m[1, 1])
    second = jump(m, 2, 0)-2*v*jump(m, 1, 0)+v**2*jump(m, 0, 0)
    return first, second


def certificate(m, v):
    return (1-2*v)*(band(m, 1)-v*band(m, 0))-v*(1-v)*tests(m, v)[0]


def expand(n, v, nodes, target):
    """Use independent entries to solve, and check EVERY remaining entry."""
    columns = [atom(n, v, z) for z in nodes]
    m = [*target]
    # Remove one pivot for each independent equation killing the pure subspace.
    m.remove((2, 4))
    if n == 6:
        m.remove((3, 5))
        m.remove((2, 5))
        m.remove((1, 5))
    matrix = [[p[i, j] for p in columns]+[Q(j-i == r) for r in range(n)] for i, j in m]
    assert len(matrix) == len(matrix[0])
    solution = solve(matrix, [target[ij] for ij in m])
    w, t = solution[:-n], solution[-n:]
    for (i, j), value in target.items():
        assert sum(c[i, j]*u for c, u in zip(columns, w, strict=True))+t[j-i] == value
    return w, t


def evaluate(n, ensemble, lag):
    assert all(w > 0 and 0 <= x <= Q(1, 64) and -Q(1, 4) <= z <= 0 for w, x, z in ensemble)
    cols = [(w, atom(n, x, z)) for w, x, z in ensemble]
    return {ij: lag[ij[1]-ij[0]]+sum(w*c[ij] for w, c in cols) for ij in cols[0][1]}


def lower(n, v):
    weights = base(n)
    nodes = list(weights)
    z0 = Q(-1, 8)
    z = nodes[:3]
    target = atom(n, 0, z0)
    shifts = dict.fromkeys(nodes, Q(0))
    if n == 6:
        rhs = v*(1-v)*(1-z0*z0)/(1-2*v)
        r = solve([[Q(1)]*3, z, [1-y*y for y in z]], [Q(0), Q(0), rhs])
        for y, c in zip(z, r, strict=True):
            shifts[y] = c/weights[y]
            for key, value in derivative(n, v, y).items():
                target[key] += c*value
        assert tests(target, v) == (0, 0)
    w, t = expand(n, v, nodes, target)
    lag = [Q(3)]+[Q(0)]*(n-1)
    old = None
    moving = {}
    for power in (96, 120, 144):
        a = Q(1, 2**power)
        mix = [(weights[y], v+a*shifts[y], y) for y in nodes]+[(a, Q(0), z0)]
        m = evaluate(n, mix, lag)
        pure = {y: weights[y]+a*c for y, c in zip(nodes, w, strict=True)}
        shifted = [l+a*c for l, c in zip(lag, t, strict=True)]
        p = sample(n, v, pure, shifted)
        e = max(abs(m[key]-p[key]) for key in p)
        spread = sum(u*(x-v)**2 for u, x, _ in mix)
        assert spread >= a*v*v > 0
        if n == 5:
            assert e == 0
        else:
            assert tests(p, v) == (0, 0)
            f, g = tests(m, v)
            assert abs(f) <= 13*e and 0 < g <= 7*e
            assert (spread+3*v*f)**2 <= 36*jump(m, 0, 0)*g
            if old is not None:
                assert old/2 < e/a**2 < 2*old
            old = e/a**2
            # A nonzero atom of mass a = radius**alpha, with no other
            # atom below v/2. The same tangent compensation is used.
            for num, den in ((1, 2), (1, 1), (2, 1), (3, 1)):
                radius = Q(1, 2**(power*den//num))
                assert radius**num == a**den and 0 < radius < v/2
                moved = mix[:-1]+[(a, radius, z0)]
                assert all(x > v/2 for _, x, _ in moved[:-1])
                obs = evaluate(n, moved, lag)
                error = max(abs(obs[key]-p[key]) for key in p)
                loss = sum(u*(x-v)**2 for u, x, _ in moved)
                assert a*v*v/4 <= loss <= 2*a*v*v
                assert 3*radius*loss/4 <= 3*radius*a/4+tests(obs, v)[1]
                quotient = error/(a*radius+a*a)
                assert quotient > 0
                if (num, den) in moving:
                    prior = moving[num, den]
                    assert prior/2 < quotient < 2*prior
                moving[num, den] = quotient
            # Keep the same physical atoms and offsets and extend the table.
            p7 = sample(7, v, pure, shifted+[Q(0)])
            m7 = evaluate(7, mix, lag+[Q(0)])
            assert certificate(p7, v) == 0
            assert Q(3, 16)*spread <= certificate(m7, v) <= spread
            assert max(abs(m7[key]-p7[key]) for key in p7) >= 3*spread/304


def seven(v):
    lag = [Q(2)]+[Q(0)]*6
    for k in (9, 18, 36, 72):
        t = Q(1, 2**k)
        mix = [(Q(1, 2), v+s*t, -Q(1, 7)) for s in (-1, 1)]
        m = evaluate(7, mix, lag)
        p = sample(7, v, {-Q(1, 7): Q(1)}, lag)
        assert Q(3, 16)*t*t <= certificate(m, v) <= t*t
        assert t*t <= max(abs(m[key]-p[key]) for key in p) <= 8*t*t


if __name__ == "__main__":
    for candidate in (Q(1, 128), Q(1, 256)):
        lower(5, candidate)
        lower(6, candidate)
        seven(candidate)
    print("6 exact five-coordinate mixtures, 6 tangent pairs at 6 and 7, 8 symmetric splits, 24 moving atoms")
