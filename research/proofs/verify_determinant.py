"""Exact regression for (8). Two scalar mathematical laws, no capture data."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, prod


def arcsine(a, b, k):
    # X = -center - radius*cos(theta). Odd cosine moments vanish.
    center, radius = -(a + b) / 2, -(b - a) / 2
    return sum(comb(k, 2 * i) * center ** (k - 2 * i) * radius ** (2 * i)
               * Q(comb(2 * i, i), 4 ** i) for i in range(k // 2 + 1))


def principal(moments, indices):
    """Gram principal minor, via the signed permutation formula."""
    return sum((-1) ** sum(i > j for i, j in combinations(p, 2))
               * prod(moments[i + j] for i, j in zip(indices, p))
               for p in permutations(indices))


def distance_integral(mask, moments):
    """Expand distances directly as a Laurent polynomial, without determinants."""
    n = len(mask)
    poly = {(0,) * n: 1}
    for i, j in combinations(range(n), 2):
        terms = defaultdict(int)
        # On the circle conjugation reverses the exponent, on the line it does not.
        for r, s in product((i, j), repeat=2):
            for power, weight in poly.items():
                out = list(power)
                out[r] += 1
                out[s] += 1 if mask[s] else -1
                terms[tuple(out)] += weight if r == s else -weight
        poly = {key: v for key, v in terms.items() if v}
    return sum(c * prod(moments[k] if line else int(k == 0)
                        for k, line in zip(power, mask))
               for power, c in poly.items())


def check():
    count = 0
    for a, b in ((Q(0), Q(1, 4)), (Q(1, 9), Q(2, 9)), (Q(7, 32), Q(15, 64))):
        for n in range(1, 6):
            moments = [arcsine(a, b, k) for k in range(2 * n - 1)]
            coeff = [sum(principal(moments, s) for s in combinations(range(n), j))
                     for j in range(n + 1)]
            den = distance_integral((False,) * n, moments)
            assert den == factorial(n)
            for mask in product((False, True), repeat=n):
                j = sum(mask)
                integral = distance_integral(mask, moments)
                assert integral > 0 and coeff[j] * den == comb(n, j) * integral
                count += 1
    return count


if __name__ == "__main__":
    print("Exact Laurent and Gram comparisons:", check())
