"""Exact disk fold checks, including the diagonal and reflected pairs."""
from fractions import Fraction as Q
from itertools import product


def distance(x, y):
    return abs(x-y)/(1-x*y)


def disk():
    count = coincident = reflected = 0
    for s in (Q(1, 4), Q(1, 5), Q(1, 64), Q(1, 10**12)):
        r = 2*s/(1+s*s)

        def flip(x):
            return (r-x)/(1-r*x)

        def fold(x):
            return x*flip(x)

        left = [s*i/16 for i in range(17)]
        nodes = left + [flip(x) for x in reversed(left[:-1])]
        assert nodes == sorted(set(nodes)) and nodes[-1] == r
        assert [fold(x) for x in left] == sorted({fold(x) for x in nodes})
        for x, y in product(nodes, repeat=2):
            a, b = distance(x, y), distance(x, flip(y))
            c = distance(fold(x), fold(y))
            assert flip(flip(x)) == x and fold(flip(x)) == fold(x) <= s*s
            assert c == a*b
            for t in (Q(1), Q(1, 8), Q(1, 2**100)):
                assert max(t*t, c) <= max(t, a)*max(t, b) <= max(t, c)
            count += 1
            coincident += x == y
            reflected += x == flip(y)
    print(count, "ordered pairs,", coincident, "diagonal,", reflected, "reflected")


if __name__ == "__main__":
    disk()
