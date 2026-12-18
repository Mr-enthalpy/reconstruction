"""Exact scalar test of elliptical angular Gram laws. No image data."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, prod

from verify_determinant import arcsine


def moment(eta, i, j):
    # Constant Laurent coefficient of (w+eta/w)^i (1/w+eta*w)^j.
    return sum(comb(i, r) * comb(j, s) * eta ** (r+s)
               for r in range(i+1) for s in range(j+1)
               if i-2*r == j-2*s)


def signed_perms(n):
    for p in permutations(range(n)):
        yield p, (-1)**sum(i > j for i, j in combinations(p, 2))


def det(matrix):
    return sum(sign * prod(matrix[i][j] for i, j in enumerate(p))
               for p, sign in signed_perms(len(matrix)))


def check():
    count = 0
    for n in range(1, 5):
        indices = range(n)
        perms = list(signed_perms(n))
        for eta in (Q(0), Q(1, 8), Q(31, 32), Q(1)):
            outer = [[moment(eta, i, j) for j in indices] for i in indices]
            scale = prod(1+eta**(2*i) for i in range(1, n))
            assert det(outer) == scale
            for a, b in ((Q(0), Q(1, 4)), (Q(7, 32), Q(15, 64))):
                inner = [[arcsine(a, b, i+j) for j in indices] for i in indices]
                slots = {}
                for mask in product((0, 1), repeat=n):
                    # Column-by-column integration of the squared Vandermonde.
                    value = sum(sp * sq * prod((outer, inner)[mask[l]][p[l]][q[l]]
                                                for l in indices)
                                for p, sp in perms for q, sq in perms)
                    assert value > 0 and value == slots.setdefault(sum(mask), value)
                    count += 1
                assert slots[0] == factorial(n)*scale
                # Distinct evaluation points determine the degree-n polynomial.
                for x in range(n+1):
                    pencil = [[outer[i][j]+x*inner[i][j] for j in indices] for i in indices]
                    assert factorial(n)*det(pencil) == sum(
                        comb(n, j)*v*x**j for j, v in slots.items())
    return count


if __name__ == "__main__":
    print("Exact elliptical Gram and mixed column checks:", check())
