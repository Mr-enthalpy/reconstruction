"""Exact finite calibration ambiguity and exposure test. Synthetic only.

Weights are masses of sin²(pi*u)/pi² times pixel sensitivity, before a
single common normalization. Reflection makes that normalization identical.
"""
from fractions import Fraction as Q
from itertools import product


def solve(matrix, target):
    """Gauss-Jordan over the rationals, with a residual check."""
    n = len(target)
    a = [row + [b] for row, b in zip(matrix, target, strict=True)]
    for j in range(n):
        i = next(i for i in range(j, n) if a[i][j])
        a[i], a[j] = a[j], a[i]
        pivot = a[j][j]
        a[j] = [t/pivot for t in a[j]]
        for i, row in enumerate(a):
            if i != j and row[j]:
                a[i] = [t-row[j]*u for t, u in zip(row, a[j], strict=True)]
    answer = [row[-1] for row in a]
    for row, b in zip(matrix, target, strict=True):
        assert sum(t*u for t, u in zip(row, answer, strict=True)) == b
    return answer


def direct(x, j):
    return 1/(x+j)**2


def fringe(x, j):
    return 1/(x+j-1)-1/(x+j+1)


def samples(weights, m, v, c):
    def evaluate(f, j):
        return sum(w*f(x, j) for x, w in weights.items())

    y = {j: evaluate(direct, j) for j in range(-m-1, m+2)}
    z = {j: evaluate(fringe, j) for j in range(-m, m+1)}
    mixed = {j: (1-v)*y[j-1]+v*y[j+1]+c*z[j] for j in z}
    return y, mixed, z


def contrast(y, i):
    a = y[0]*y[-1]-y[-2]*y[1]
    b = y[0]*y[1]-y[2]*y[-1]
    det = y[0]**2-y[2]*y[-2]
    return a*i[1]+b*i[-1]-det*i[0]


def verify(y, i, z, h, c):
    d = contrast(y, i)
    base = (y[0]**2-y[2]*y[-2])*(y[1]+y[-1])
    assert d == c*contrast(y, z)
    assert abs(contrast(y, z)-base) <= 24*h*h*base
    assert (d > 0) == (c > 0) and (d == 0) == (c == 0)
    for a, b in [(Q(13, 7), Q(1, 19)), (Q(1, 43), Q(491))]:
        assert contrast({j: a*u for j, u in y.items()},
                        {j: b*u for j, u in i.items()}) == a*a*b*d
    six = (y[1]-y[-1])/(y[1]+y[-1])*(i[1]-y[0])/(y[2]-y[0])-(i[0]-y[-1])/(y[1]+y[-1])
    assert abs(six-c) <= 10*abs(c)*h*h


def example(m, h):
    n = 2*m+2
    grid = [h*i/n for i in range(1, n+1)]
    # Complete the two disconnected parity chains by one added edge.
    # Multiplication by x times the squared pole product gives polynomials
    # in x² of degree <= 2*m+1. All 2*m+2 rows are independent.
    def link(x, _):
        return 1/x-1/(x+1)

    def odd(f, j):
        return [f(u, j)-f(-u, j) for u in grid]

    mat = [odd(direct, j) for j in range(1, m+2)]
    mat += [odd(fringe, j) for j in range(1, m+1)]
    mat.append(odd(link, 0))
    weights = {sign*x: Q(1) for x in grid for sign in (-1, 1)}
    v, c = h/4, h/8
    y, image, z = samples(weights, m, v, c)
    target = [Q(0)]*(m+1)+[y[j-1]-y[j+1] for j in range(1, m+1)]+[Q(0)]
    tilt = solve(mat, target)
    step = 1/(2*max(Q(1), *map(abs, tilt)))
    other = {sign*x: 1+sign*step*w for x, w in zip(grid, tilt, strict=True)
             for sign in (-1, 1)}
    assert min(other.values()) >= Q(1, 2)
    assert all(weights[u]+weights[-u] == other[u]+other[-u] for u in grid)
    v2 = v+step*c
    for a in (v, v2):
        eta, q = a/(1-a), c/(1-a)
        assert 0 < q*q < eta <= h
    y2, image2, z2 = samples(other, m, v2, c)
    assert (y, image) == (y2, image2) and z != z2 and v != v2
    verify(y, image, z, h, c)
    verify(y2, image2, z2, h, c)
    # Identical shapes, gain lost, ell=0. Same image at two different ratios.
    t2 = Q(1, 4)
    t = t2*(1-v2)/(1-v)
    assert Q(1, 8) < t < t2
    for j in image:
        assert image[j]+(1-v)*t*y[j] == image2[j]+(1-v2)*t2*y2[j]
    # The next direct sample breaks this particular ambiguity.
    assert samples(weights, m+1, v, c)[0][m+2] != samples(other, m+1, v2, c)[0][m+2]
    return t2-t


if __name__ == "__main__":
    for h in (Q(1, 8), Q(1, 2**64)):
        for m in range(1, 6):
            gap = example(m, h)
            print(m, h, "gap bits", gap.denominator.bit_length()-gap.numerator.bit_length())
    count = 0
    for x, y, v, c in product([Q(-1, 8), Q(1, 10)], [Q(1, 32), Q(-1, 17)],
                               [Q(1, 96), Q(1, 8)], [Q(-1, 16), Q(0), Q(1, 16)]):
        verify(*samples({x: Q(2, 3), y: Q(1, 3)}, 2, v, c), Q(1, 8), c)
        count += 1
    print("exposure checks", count)
