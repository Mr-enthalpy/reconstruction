"""Exact scalar checks of the clipped product inequality, including coincident tests."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod


def dist2(u, v):
    return sum((x-y)**2 for x, y in zip(u, v))


def clipped(points, z, cutoff2):
    return prod(max(cutoff2, dist2(z, p)) for p in points)


def check():
    line = [(-Q(i, 16), Q(0)) for i in range(5)]
    circle = [(Q(1), Q(0)), (Q(-1), Q(0)), (Q(3, 5), Q(4, 5)), (Q(0), Q(-1))]
    count = hits = 0
    for k in (1, 2, 3):
        for m in (0, 1, 2):
            for inside in (k, k+1):
                points = line[:inside] + circle[:k+1+m-inside]
                cutoff2 = min(dist2(u, v) for u, v in combinations(points, 2))
                for x in points:
                    for z in line + circle + [(Q(-1, 32), Q(0))]:
                        num = prod(dist2(z, y) for y in points if x != y)
                        den = prod(dist2(x, y) for y in points if x != y)
                        assert den > 0 and num * clipped(points, x, cutoff2) <= (
                            den * clipped(points, z, cutoff2))
                        hits += int(num == 0)
                        count += 1
    # Without separation a two-node cardinal can be arbitrarily large.
    points = line[:2]
    x, z = points[0], circle[0]
    assert dist2(z, points[1]) / dist2(x, points[1]) > (
        clipped(points, z, Q(1)) / clipped(points, x, Q(1)))
    return count, hits


if __name__ == "__main__":
    print("Clipped product checks and zero numerators:", check())
