"""High-precision scalar tests of the moment bounds with asymmetric pixels."""

from itertools import product
from mpmath import mp


def check(nodes, weights, h):
    masses = [mp.mpf(w)/sum(weights) for w in weights]
    pts = [x*h/4 for x in nodes]

    def average(f):
        return mp.fsum(w*f(x) for w, x in zip(masses, pts, strict=True))

    s = average(lambda u: u)
    r = average(lambda u: u*u)
    z = average(lambda u: u**3)/r
    a = mp.pi**2/3

    def b(j):
        return 1/mp.mpf(j) if j else 0

    def even(j):
        return b(j)**2 if j else -a

    def cross(m):
        def residual(u):
            left, right = mp.sincpi(u+m-1), mp.sincpi(u+m+1)
            return 2*left*right-s*(left**2-right**2)
        return average(residual)/r

    def rem(m, t):
        p = m*(mp.mpf(1)/4-a) if abs(m) == 1 else -4*mp.mpf(m)/(m*m-1)**2
        d = b(m-1)-b(m+1)
        return t-d-z*p+s*(even(m-1)-even(m+1))

    def weight(j):
        return b(j)**2 if j else 1

    values = {m: cross(m) for m in range(-32, 33)}
    errors = {m: abs(rem(m, t)) for m, t in values.items()}
    for m, error in errors.items():
        assert error <= 14*h*h*(weight(m-1)+weight(m+1))
    assert mp.fsum(errors.values()) <= 140*h*h
    for sign, flip in product((-1, 1), repeat=2):
        delta = h*h/7
        y = (values[1]-values[-1])/2 + sign*delta
        w = (values[2]-values[-2])/2 + flip*delta
        g, j = -9*w/8, (y+9*w/32)/a
        assert max(abs((g+j)/2-s), abs((g-j)/2-z)) <= 35*h*h+2*delta


if __name__ == "__main__":
    with mp.workdps(110):
        laws = [([4], [1]), ([-4, 4], [1, 1]), ([-2, 4], [2, 1]),
                ([-4, 0, 1], [1, 19, 2]), ([-4, 1, 2, 4], [1, 4, 6, 2])]
        for (nodes, weights), j in product(laws, (2, 6, 12, 25, 48)):
            check(nodes, weights, mp.mpf(2)**(-j))
        print("25 atomic laws, 1625 orders, 100 noisy pairs")
