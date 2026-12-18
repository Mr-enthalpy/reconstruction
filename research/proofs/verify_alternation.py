"""Check signed cardinal polynomials and all vertices, using rational nodes."""
from fractions import Fraction as Q
from itertools import combinations, product


def basis(nodes, i):
    row = [Q(1)]
    for j, t in enumerate(nodes):
        if i == j:
            continue
        parts = [Q(0)] * (len(row) + 1)
        for l, c in enumerate(row):
            parts[l] -= t * c / (nodes[i] - t)
            parts[l + 1] += c / (nodes[i] - t)
        row = parts
    return row


def check():
    count = 0
    for n in range(2, 6):
        for nodes in combinations([Q(-i, 24) for i in range(7)], n):
            rows = [basis(nodes, i) for i in range(n)]
            for i, row in enumerate(rows):
                for j, t in enumerate(nodes):
                    assert sum(c * t**l for l, c in enumerate(row)) == int(i == j)
            bounds = [sum((-1)**i * x for i, x in enumerate(col)) for col in zip(*rows)]
            for signs in product([-1, 1], repeat=n):
                for bound, col in zip(bounds, zip(*rows)):
                    assert abs(sum(x*y for x, y in zip(signs, col))) <= bound
                count += 1
    # Crossing zero destroys coefficient domination, even in the unit disk.
    rows = [basis([Q(1, 4), Q(-1, 4)], i) for i in range(2)]
    assert rows[0][0] - rows[1][0] == 0 and rows[0][0] + rows[1][0] == 1
    for t, sign in [(Q(0), 1), (Q(1, 8), -1), (Q(1, 4), 1)]:
        assert 1 - 32*t + 128*t*t == sign
    return count


if __name__ == "__main__":
    print("Signed vertex checks:", check())
