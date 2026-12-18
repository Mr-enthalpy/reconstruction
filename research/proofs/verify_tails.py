"""Exact rational checks for the two reflected calibration rows. Synthetic only."""
from fractions import Fraction as Q
from math import factorial, prod

from verify_shapes import direct, fringe, samples, solve


def row(n):
    # Partial fractions before the unit translation, poles at -j.
    poles = [j for j in range(-n, n+1) if abs(j) >= 2]
    power = 4*n-8
    b, a = {}, {}
    harmonic = [Q(0)]
    for j in range(1, 2*n+1):
        harmonic.append(harmonic[-1]+Q(1, j))
    for j in poles:
        if j == -n:
            a[j] = b[j] = Q(0)
            continue
        missing = j*(j*j-1)
        der = Q(factorial(n-j)*factorial(n+j), missing)
        b[j] = j**power*(j+n)**2/der**2
        slope = harmonic[n+j]-harmonic[n-j]-sum(Q(1, j-i) for i in (-1, 0, 1))
        a[j] = b[j]*(2*slope-Q(power, j)-Q(2, j+n))
    scale = sum(b.values())
    assert sum(a.values()) == 0
    a = {j: w/scale for j, w in a.items()}
    b = {j: w/scale for j, w in b.items()}
    # Difference along each parity chain represented by a single prefix sum.
    h = {}
    running = Q(0)
    for j in range(-n, n):
        running += a.get(j, 0)
        h[j+1] = running
    for j in range(-n, n+2):
        assert h.get(j+1, 0)-h.get(j-1, 0) == a.get(j, 0)+a.get(j-1, 0)
    assert sum(map(abs, h.values())) < 8

    def kernel(u):
        return u**power*(u-n)**2/prod((u+j)**2 for j in poles)/scale

    def check(u):
        residual = sum(a[j]/(u+j)+b[j]/(u+j)**2 for j in poles)
        assert residual == kernel(u)
        return residual
    return h, b, check


def evaluate(n, weights):
    h, b, check = row(n)
    c, v = Q(-1, 20), Q(1, 80)
    y, image, _ = samples(weights, n, v, c)
    mass = sum(weights.values())
    rows = []
    for sign in (1, -1):
        p = sum(hj*(y[sign*(j-1)]-y[sign*(j+1)]) for j, hj in h.items())
        d = sum(bj*(y[sign*j]+y[sign*(j+1)]) for j, bj in b.items())
        z = sum(hj*(y[sign*(j-1)]-image[sign*j]) for j, hj in h.items())
        # Reflection interchanges the two pure orders.
        if sign < 0:
            z -= p
            p = -p
        r = sum(w*(check(sign*x)+check(1+sign*x)) for x, w in weights.items())
        assert z == v*p+c*d-c*r
        assert -sign*p*n**3 > mass/4 and d*n**2 > mass/4
        assert 0 <= r < mass*Q(8, n)**(4*n)
        rows.append((p, d, z, r))
    (p, d, z, r), (q, f, t, s) = rows
    det = p*f-q*d
    assert det < 0
    # Saturate the mixed-channel bound on the first row in both directions.
    # Check both inferred parameters using the observed column margins.
    e = mass*Q(1, n**5)
    for flip in (1, -1):
        yy = {j: y[j]+e*(-1 if j % 3 == 0 else 1) for j in y}
        ii = {j: image[j]+flip*e*(1 if h[j] >= 0 else -1) for j in h}
        ii[-n] = image[-n]+e
        assert abs(sum(h[j]*(ii[j]-image[j]) for j in h)) == e*sum(map(abs, h.values()))
        def noisy(sign):
            left = sum(hj*(yy[sign*j-1]-ii[sign*j]) for j, hj in h.items())
            first = sum(hj*(yy[sign*j-1]-yy[sign*j+1]) for j, hj in h.items())
            second = sum(bj*(yy[sign*j]+yy[sign*(j+1)]) for j, bj in b.items())
            return first, second, left
        u, w, g = noisy(1)
        l, m, o = noisy(-1)
        assert u < 0 < l and min(w, m) > 0
        vh = (g*m-o*w)/(u*m-l*w)
        ch = (u*o-l*g)/(u*m-l*w)
        budget = abs(c)*max(r, s)+(2*sum(map(abs, h.values()))+2*abs(c))*e
        assert abs(vh-v)*min(-u, l) <= budget
        assert abs(ch-c)*min(w, m) <= budget
    return (float(sum(map(abs, h.values()))), float(-p*n**3/mass), float(d*n*n/mass),
            (r.denominator.bit_length()-r.numerator.bit_length()))


def check_lower(n, h):
    """Compare the residue formula against an independent linear solve."""
    N = n+1
    grid = [h*i/(2*N) for i in range(1, 2*N+1)]
    poles = range(1, N+1)
    weights = {sign*x: Q(1) for x in grid for sign in (-1, 1)}
    y, image, _ = samples(weights, n, h/4, h/8)

    def residue(x, j):
        # Value and logarithmic derivative of (u-j)^2 F_i(u) at u=j.
        rest = [t for t in grid if t != x]
        other = [l for l in poles if l != j]
        leading = x*prod((1-x*x/(l*l))**2 for l in poles)
        leading *= prod((j*j-t*t)/(x*x-t*t) for t in rest)
        leading *= Q(j, 4)/prod((1-Q(j*j, l*l))**2 for l in other)
        slope = Q(-2, j)+sum(2*j/(j*j-t*t) for t in rest)
        slope -= sum(Q(4*j, j*j-l*l) for l in other)
        return leading*slope

    tilt = [sum((y[j]-y[j % 2])*residue(x, j) for j in poles) for x in grid]
    mat = [[direct(x, j)-direct(-x, j) for x in grid] for j in poles]
    mat += [[fringe(x, j)-fringe(-x, j) for x in grid] for j in range(1, N)]
    mat.append([2/x-1/(1+x)+1/(1-x) for x in grid])
    rhs = [Q(0)]*N+[y[j-1]-y[j+1] for j in range(1, N)]+[Q(0)]
    assert tilt == solve(mat, rhs)
    step = 1/(2*max(Q(1), *map(abs, tilt)))
    other = {sign*x: 1+sign*step*w for sign in (-1, 1)
             for x, w in zip(grid, tilt, strict=True)}
    assert min(other.values()) >= Q(1, 2)
    y2, image2, _ = samples(other, n, h/4+step*h/8, h/8)
    assert y == y2 and image == image2


if __name__ == "__main__":
    for size in (1, 2, 4, 8, 12):
        for radius in (Q(1, 64), Q(1, 256)):
            check_lower(size, radius)
    print("10 residue formulas agree with direct solves and exact collisions")
    print("n  prefix-l1  scaled-v  scaled-c  residual-bits")
    for size in (6, 8, 12, 16, 24, 32, 48, 64, 96):
        for pixels in ({Q(-1, 8): Q(1)}, {Q(1, 8): Q(1)},
                       {Q(-1, 9): Q(1, 3), Q(1, 17): Q(2, 3)}):
            result = evaluate(size, pixels)
        print(size, *result)
