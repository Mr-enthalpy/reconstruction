"""Exact critical-window checks with and without the spectral endpoint.
All data are synthetic. The position formula is used only for comparison.
"""
from fractions import Fraction as Q
from itertools import combinations

from verify_jets import rank
from verify_masks import coords, mandatory, pivot_columns
from verify_spread import atom, derivative, solve


def columns(n, powers, places):
    sites = [(x, -Q(2*n+j, 16*n)) for x in powers for j in range(1, 2*n)]
    lags = [[Q(j-i == r) for i, j in places] for r in range(n)]
    rays = []
    slopes = []
    for v, y in sites:
        a = atom(n, v, y)
        d = derivative(n, v, y)
        rays.append([a[p] for p in places])
        slopes.append([d[p] for p in places])
    return sites, lags+rays, slopes


def audits(k):
    """Exact quotient rank of individual zero-power coefficients."""
    n = 2*k+4
    v = [Q(i+1, 64*(k+1)) for i in range(k)]
    universe = coords(n)
    _, fixed, _ = columns(n, v, universe)
    even = [p for p in universe if (p[1]-p[0]) % 2 == 0]
    origin = [[Q(p == (0, 0)) for p in universe]]
    zero = [[Q(i+j == m) for i, j in universe] for m in range(2*n-1)]
    count = 0
    def check(places):
        nonlocal count
        idx = [universe.index(p) for p in places]

        def dimension(c):
            return rank([[row[j] for j in idx] for row in c], len(idx))

        size = dimension(fixed)
        visible = [(0, 0) in places]+[
            sum(j-i == r for i, j in places) >= k+1 for r in range(4, n, 2)]
        assert (dimension(fixed+origin) > size) == (visible[0] and any(visible[1:]))
        if set(places) <= set(even):
            assert dimension(fixed+zero)-size == max(0, sum(visible)-1)
        count += 1

    check(universe)
    base = mandatory(n)
    free = [p for p in even if p not in base]
    if k <= 2:
        for r in range(len(free)+1):
            for subset in combinations(free, r):
                check(base+list(subset))
    else:
        for lag in range(4, k+4, 2):
            group = [p for p in even if p[1]-p[0] == lag]
            for r in (k, k+1):
                for extra in ([], [(0, 0)]):
                    check(base+group[-r:]+extra)
        check(even[1:])
    # Even giving all odd lags cannot replace a missing even test at z=0.
    check(base+[(0, 0)]+[p for p in universe if (p[1]-p[0]) % 2])
    print(k, count, "rank checks")


def moving(k, h, alpha):
    """Two high even lags, no origin. Build a separate solution at each scale."""
    n = 2*k+4
    powers = [Q(i+1, 64*(k+1)) for i in range(k)]
    keys = mandatory(n)+[(i, i+d) for d in (2*h+2, 2*h+4) for i in range(k+1)]
    sites, fixed, slopes = columns(n, powers, keys)
    matrix = fixed+slopes
    # Delete one row to solve an independent system. Check the omitted row too.
    keep = pivot_columns([col[1:] for col in matrix])
    square = [[matrix[j][i] for j in keep] for i in range(1, len(keys))]
    basis = []
    for m in range(n):
        col = [Q(i+j == 2*m) for i, j in keys]
        out = solve(square, col[1:])
        assert all(sum(a*matrix[j][i] for a, j in zip(out, keep, strict=True)) == col[i]
                   for i in range(len(keys)))
        if m < h:
            assert all(a == 0 for a, j in zip(out, keep, strict=True) if j >= len(fixed))
        basis.append(out)
    assert any(a and j >= len(fixed) for a, j in zip(basis[h], keep, strict=True))
    # A fixed linear correction absorbs the lower powers of z. To avoid
    # products of weight and shift, put all weight corrections on the reference.
    weight = Q(1, len(sites))
    previous = None
    for exponent in (128, 144, 160):
        rho = Q(1, 2**exponent)
        t = rho**alpha/2
        ans = [Q(0)]*len(matrix)
        for j, vals in zip(keep, zip(*basis, strict=True), strict=True):
            ans[j] = t*sum(val*rho**(2*m) for m, val in enumerate(vals))
        lag = [Q(3)]+[Q(0)]*(n-1)
        shifted = [l+a for l, a in zip(lag, ans[:n], strict=True)]
        assert shifted[0] > 2*sum(map(abs, shifted[1:]))
        m = len(fixed)
        old = [weight+c for c in ans[n:m]]
        assert min(old) > 0 and Q(1, 2) <= sum(old) <= 2
        ref = [shifted[j-i] for i, j in keys]
        mix = [lag[j-i]+t*(-rho)**(i+j) for i, j in keys]
        spread = t*powers[0]**2
        for s, ((v, y), w) in enumerate(zip(sites, old, strict=True)):
            x = v-ans[m+s]/weight
            assert 0 < x < Q(1, 64) and abs(y) > Q(1, 8)
            spread += weight*min((x-a)**2 for a in powers)
            new = atom(n, x, y)
            for j, key in enumerate(keys):
                ref[j] += w*fixed[n+s][j]
                mix[j] += weight*new[key]
        err = max(abs(a-b) for a, b in zip(ref, mix, strict=True))
        ratio = err/(t*rho**(2*h))**2
        assert 0 < ratio and t*powers[0]**2 <= spread <= 2*t*powers[0]**2
        if previous is not None:
            assert previous/2 < ratio < 2*previous
        previous = ratio
    print(k, h, alpha, "exact tangent examples at three scales")


if __name__ == "__main__":
    for k in (1, 2, 3, 4):
        audits(k)
    for exponent in (0, 2):
        moving(3, 1, exponent)
        moving(5, 2, exponent)
