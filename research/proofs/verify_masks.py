"""Rational positive collisions for missing normal-moment entries. No device input."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod

from verify_jets import factored, rank
from verify_spread import atom, evaluate, solve


def coords(n):
    return [(i, j) for i in range(n) for j in range(i, n)]


def mandatory(n):
    return [(i, i) for i in range(1, n-1)]+[(i, i+2) for i in range(n-2)]


def pivot_columns(columns):
    """Select a square minor by exact row elimination."""
    pivots = {}
    for j, column in enumerate(columns):
        row = column[:]
        for i, val in enumerate(row):
            if val:
                if i not in pivots:
                    pivots[i] = j, [q/val for q in row]
                    break
                basis = pivots[i][1]
                for t in range(i, len(row)):
                    row[t] -= val*basis[t]
        if len(pivots) == len(row):
            return [v[0] for v in pivots.values()]
    raise ArithmeticError("not onto")


def collision(vs, n, erase=None):
    """Solve on exactly the observed entries, with a prescribed split width."""
    h = Q(1, 2**144)
    keys = [key for key in coords(n) if key != erase]
    sites = [(v, -Q(i, 8*n)) for v in vs for i in range(1, 2*n)]
    w = Q(1, len(sites))
    cols = [[Q(j-i == r) for i, j in keys] for r in range(n)]
    centers = [atom(n, v, z) for v, z in sites]
    cols.extend([m[key] for key in keys] for m in centers)
    target = atom(n, Q(1, 96), -Q(1, 7))
    rhs = [-h*target[key] for key in keys]
    for (v, z), m in zip(sites, centers, strict=True):
        if not v:
            continue
        a, b = atom(n, v+h, z), atom(n, v-h, z)
        cols.append([(a[k]-b[k])/(2*h) for k in keys])
        for j, k in enumerate(keys):
            rhs[j] -= w*(a[k]+b[k]-2*m[k])/(4*h)
    use = pivot_columns(cols)
    sol = solve([[cols[i][j] for i in use] for j in range(len(keys))], rhs)
    coeff = [Q(0)]*len(cols)
    for i, val in zip(use, sol, strict=True):
        coeff[i] = val
    lag = [Q(3)]+[Q(0)]*(n-1)
    shifted = [t+h*c for t, c in zip(lag, coeff[:n], strict=True)]
    assert shifted[0] > 2*sum(map(abs, shifted[1:]))
    reference = [(w, v, z) for v, z in sites]
    mixed = [(h*h, Q(1, 96), -Q(1, 7))]
    j = n+len(sites)
    for i, (v, z) in enumerate(sites):
        middle = w/2 if v else w
        mixed.append((middle+h*coeff[n+i], v, z))
        if v:
            for sign in (-1, 1):
                mixed.append((w/4+sign*coeff[j]/2, v+sign*h, z))
            j += 1
    assert Q(1, 2) <= sum(t for t, _, _ in mixed) <= 2
    assert any(v not in vs for t, v, _ in mixed)
    old, new = evaluate(n, reference, lag), evaluate(n, mixed, shifted)
    assert [k for k in old if old[k] != new[k]] == ([] if erase is None else [erase])


def second_test(vs, n):
    z = -Q(1, 6)
    r0 = prod(-v for v in vs)
    c = 1-r0/prod(1-v for v in vs)
    mask = set(mandatory(n)+[(0, 0)]+[(i, i+4) for i in range(len(vs)+1)])
    assert len(mask) == 5*len(vs)+6
    for x in [Q(0), *vs, Q(1, 96)]:
        ray = atom(n, x, z)
        m = {key: ray[key]+Q(1, 2**(key[1]-key[0])) for key in mask}
        # No access to other entries. Evaluate the repeated jump directly.
        j = [m[i+1, i+1]-m[i, i+2]-m[i+2, i+2]+m[i+1, i+3] for i in range(n-3)]
        for v in vs*2:
            j = [j[i+1]-v*j[i] for i in range(len(j)-1)]
        t = (r0*(m[0, 0]-m[1, 1])+factored(m, vs)[1]
             -c*factored(m, [Q(0), *vs])[1])
        assert t == (1-z*z)*(1-c*x)*prod(x-v for v in vs)
        assert (j == [0] and t == 0) == (x in vs)


def sparse_rank(vs):
    """Every choice of k positions fails on each nontrivial extra lag."""
    k = len(vs)
    for subset in combinations(range(2*k+3), k):
        cols = [[v**(i+1) for v in vs]+[Q(1)] for i in subset]
        assert rank(cols+[[Q(1)]*k+[Q(0)]], k+1) == k+1


def other_masks(vs, n):
    """All minimal coordinate layouts of the theorem at the sampled powers."""
    count = 0
    k = len(vs)
    for lag in range(4, k+4, 2):
        for places in combinations(range(n-lag), k+1):
            system = [[v**(i+1) for i in places] for v in vs]+[[Q(1)]*(k+1)]
            b = solve(system, [-Q(1)]*k+[Q(0)])
            assert all(b)
            mask = set(mandatory(n)+[(0, 0)]+[(i, i+lag) for i in places])
            row = dict.fromkeys(mask, Q(0))
            row[0, 0] = Q(1)
            mid = lag//2-1
            row[mid, mid] = -Q(1)
            for i, val in zip(places, b, strict=True):
                row[i, i+lag] += val
                row[i, i+2] -= val
                row[i+lag//2, i+lag//2] -= val
                row[i+1, i+1] += val
            assert row.keys() == mask
            for r in (0, 2, lag):
                assert sum(c for (i, j), c in row.items() if j-i == r) == 0
            for v in [*vs, Q(0)]:
                z = -Q(1, 6)
                ray = atom(n, v, z)
                out = sum(c*ray[ij] for ij, c in row.items())
                assert out == (0 if v else 1-z**(lag-2))
            count += 1
    return count


if __name__ == "__main__":
    for k in range(1, 5):
        powers = [Q(i, 64*(k+1)) for i in range(1, k+1)]
        n = 2*k+4
        sparse_rank(powers)
        second_test(powers, n)
        if k <= 2:
            collision(powers, n-1)
            collision([Q(0), *powers[:-1]], n-3)
            for missing in mandatory(n):
                collision(powers, n, missing)
        print(k, other_masks(powers, n), "minimal masks checked")
    print("4 full shorter-window collisions and 20 single-erasure collisions")
