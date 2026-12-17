"""Rational regressions for the joint gain problem. No RAW or estimated device parameters."""
from fractions import Fraction as F
from itertools import product


def pair_formula(B, l, h, delta):
    return max(min(h - l, ((c - b)*h + delta) / c)
               for b, c in product(B, repeat=2) if b <= c and c*l-b*h <= delta)


def vertex_reference(B, l, h, delta):
    # Enumerate all vertices in the (t,s) square clipped by the diagonal strip.
    best = F(0)
    for b, c in product(B, repeat=2):
        pts = list(product((l, h), repeat=2))
        for x, sign in product((l, h), (-1, 1)):
            pts.extend(((x, (b*x+sign*delta)/c), ((c*x+sign*delta)/b, x)))
        for t, s in pts:
            if l <= t <= h and l <= s <= h and abs(b*t-c*s) <= delta:
                best = max(best, abs(t-s))
    return best


def frame(x, u):
    padded = [F(0), *x, F(0)]
    return [a+u*b for a, b in zip(padded[:-1], padded[1:], strict=True)]


def transpose(y, u):
    return [a*u+b for a, b in zip(y[:-1], y[1:], strict=True)]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def rational_collision():
    # The two witnesses in Satellite.collision use different normalized X0.
    def image(eta, ell, t, x):
        y = frame(x, (1+ell*eta)*t)
        return [(v+eta*w)/(1+eta) for v,w in zip(y,x[1:]+[0,0],strict=True)]

    n = 0
    for d, a, b, ell, eta, width in product((2,3,20), (0,F(1,16)), (F(5,64), F(1,4)),
                                             (0,F(1,2),1), (0,F(1,128)), (F(0),F(1,256), F(1,128))):
        delta = min(width, (b-a)/4)
        t = (a+b)/2
        u = (1+ell*eta)*t
        v = u-2*delta/5
        s = v/(1+ell*(eta+delta))
        def two(k,z):
            return [(1+k)*(F(5,4)+z/2),(1+k)*F(1,2)]+[0]*(d-2)
        x,xp = two(eta,v),two(eta+delta,u)
        assert all(min(w)>=0 and w[0]>=1 and dot(w,w)<=4 for w in (x,xp))
        assert a<=s<=t<=b and delta<=3*(t-s)
        assert image(eta,ell,t,x)==image(eta+delta,ell,s,xp)
        n += 1
    print("rational satellite pairs",n)


def check():
    n = 0
    for mask in range(1, 16):
        B = [F(j+1, 2) for j in range(4) if mask & (1 << j)]
        for i, j in product(range(4), range(4)):
            l, h = F(i, 64), F(i+j, 64)
            deltas = {F(0), F(1, 128), F(1, 8)}
            for b, c in product(B, repeat=2):
                for offset in (-1, 0, 1):
                    deltas.add(max(F(0), c*l-b*h+F(offset, 4096)))
            for delta in deltas:
                assert pair_formula(B, l, h, delta) == vertex_reference(B, l, h, delta)
                n += 1
    a = F(1, 32)
    assert pair_formula([1,3], a, 2*a, 0) == 0
    assert pair_formula([1,2,3], a, 2*a, 0) == a
    assert pair_formula([1,3], a, 2*a, a) == a
    m = 0
    for d, u, z in product((1, 2, 4, 16, 63), (0, a, 6*a), (0, a, 5*a/2, F(1,4))):
        x = [F(5,4)] + [F(1, j+2) for j in range(1,d)]
        assert x[0] >= 1 and min(x) >= 0 and dot(x,x) <= 4
        y = frame(x,u)
        w = [(-z)**j for j in range(d+1)]
        test = [F((-1)**j, j+1) for j in range(d+1)]
        assert dot(y,test) == dot(x,transpose(test,u))
        assert dot(y,w) == (u-z)*dot(x,w[:-1])
        assert 1 <= 3*dot(x,w[:-1]) <= 8
        m += 1
    print("exact polygon comparisons", n, "frames, adjoints and readouts", m)


if __name__ == "__main__":
    check()
    rational_collision()
