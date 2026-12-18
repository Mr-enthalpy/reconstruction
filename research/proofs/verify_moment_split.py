"""Exact synthetic checks of a structured second-moment calibration.
No physical measurements. All comparisons use rational arithmetic.
"""
from fractions import Fraction as Q

from verify_shapes import solve


def ray(n, eta, z):
    p = [Q(1), z]
    while len(p) < n:
        p.append(z*p[-1]-eta*p[-2])
    return p[:n]


def sample(n, eta, weights, lag):
    assert min(weights.values()) > 0 and all(-Q(1, 4) <= x <= 0 for x in weights)
    # Strict diagonal dominance is sufficient for this synthetic nuisance.
    assert lag[0] > 2*sum(map(abs, lag[1:]))
    rays = [(w, ray(n, eta, z)) for z, w in weights.items()]
    g = {(i, j): sum(w*x[i]*x[j] for w, x in rays)
         for i in range(n) for j in range(i, n)}
    return {ij: x+lag[ij[1]-ij[0]] for ij, x in g.items()}


def diff(m, i, r):
    return m[i+1, i+1+r]-m[i, i+2+r]


def jump(m, i, r):
    return diff(m, i, r)-diff(m, i+1, r)


def signal(m):
    return m[1, 1]-m[0, 2]-2*m[2, 2]+m[1, 3]+m[0, 4]-m[1, 5]+m[3, 3]


def recover_lags(n, m, eta):
    t = [m[0, r]-jump(m, 0, r)/(eta*(1-eta)) for r in range(n-3)]
    assert len(t) >= 2
    for r in range(n-5, n-2):
        t.append(eta*m[0, r]+(1-eta)*t[r]-diff(m, 0, r))
    return t


def recover_weights(n, m, eta, nodes, lag):
    # One monic product of every degree through 2n-2.
    entries = [(0, j) for j in range(n)]+[(i, n-1) for i in range(1, n)]
    p = [ray(n, eta, z) for z in nodes]
    a = [[v[i]*v[j] for v in p] for i, j in entries]
    b = [m[i, j]-lag[j-i] for i, j in entries]
    ans = dict(zip(nodes, solve(a, b), strict=True))
    assert sample(n, eta, ans, lag) == m
    return ans


def base(n):
    return {-Q(i+1, 8*n): Q(1, 2*n-1) for i in range(2*n-1)}


def five(eta):
    n = 5
    lag = [Q(3)]+[Q(0)]*4
    weights = base(n)
    m = sample(n, eta, weights, lag)
    assert recover_lags(n, m, eta) == lag
    delta = eta*Q(1, 2**96)
    beta = eta+delta
    other = dict(m)
    other[3, 3] -= jump(m, 0, 0)*delta
    assert jump(other, 1, 0) == beta*jump(other, 0, 0)
    lag2 = recover_lags(n, other, beta)
    weights2 = recover_weights(n, other, beta, weights, lag2)
    assert weights != weights2 and lag != lag2
    # M33 lies in the four-coordinate block. Change M24 instead below.
    err = max(abs(m[ij]-other[ij]) for ij in m)
    assert err == eta*(1-eta)*delta
    assert abs(lag2[0]-lag[0])*eta**2 >= err/2
    same4 = dict(m)
    same4[2, 4] += jump(m, 0, 0)*delta
    assert jump(same4, 1, 0) == beta*jump(same4, 0, 0)
    lag4 = recover_lags(n, same4, beta)
    w4 = recover_weights(n, same4, beta, weights, lag4)
    assert sample(4, beta, w4, lag4[:4]) == sample(4, eta, weights, lag[:4])


def nuisance(n, eta):
    # A signed tilt of the node weights represents evaluation outside the
    # physical interval. Neither actual set of weights has exterior nodes.
    weights = base(n)
    lag = [Q(3)]+[Q(0)]*(n-1)
    m = sample(n, eta, weights, lag)
    mat = [[z**i for z in weights] for i in range(2*n-1)]
    tilt = solve(mat, [(1+eta)**i for i in range(2*n-1)])
    scale = 1/(4*n*max(map(abs, tilt)))
    w = {z: weights[z]+scale*t for z, t in zip(weights, tilt, strict=True)}
    t = [x-scale for x in lag]
    other = sample(n, eta, w, t)
    err = max(abs(m[ij]-other[ij]) for ij in m)
    assert eta*scale <= err <= 3*eta*scale
    if eta == 0:
        assert m == other and t != lag


def six(n, eta):
    weights = base(n)
    lag = [Q(3)]+[Q((-1)**i, 2**(i+2)) for i in range(1, n)]
    m = sample(n, eta, weights, lag)
    assert signal(m) == eta*(1-eta)*(m[0, 0]-m[1, 1])
    assert jump(m, 0, 0) == eta*(1-eta)
    if eta:
        assert jump(m, 1, 0)/jump(m, 0, 0) == eta
        assert recover_lags(n, m, eta) == lag
    delta = Q(1, 2**48)
    other = sample(n, eta+delta, weights, lag)
    err = max(abs(m[ij]-other[ij]) for ij in m)
    assert delta <= err <= 8*delta
    assert delta*abs(m[0, 0]-m[1, 1]) <= 18*err


if __name__ == "__main__":
    for u in (7, 12, 24, 64):
        five(Q(1, 2**u))
    print("4 exact four-coordinate collisions and five-coordinate close pairs")
    for size in (6, 7, 10, 15):
        for power in (None, 7, 12, 24, 64):
            coefficient = Q(1, 2**power) if power else Q(0)
            six(size, coefficient)
            nuisance(size, coefficient)
    print("20 six-or-more coordinate comparisons and 20 nuisance tilts")
