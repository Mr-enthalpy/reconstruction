"""Finite checks for shared-readout theorems. Python >= 3.10, standard library."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def check(test):
    if not test:
        raise ArithmeticError("certificate failed")


def legal(x, m, i, target):
    return (max(map(abs, x)) <= max(3, 2*m-1)
            and x[m*i+i] == target and abs(target) <= 1
            and all(x[m*j+i] <= target <= x[m*i+j] for j in range(m)))


def collide(u, m):
    """Construct a full-contrast secant parallel to u, including diagonal pivots."""
    k = max(range(m*m), key=lambda a: abs(u[a]))
    u = [Q(e, u[k]) for e in u]
    i, j = divmod(k, m)
    x, y = {}, {}
    for a in range(m):
        x[m*i+a] = 1
        if i == j:
            if a != i:
                y[m*a+i] = -1
        else:
            y[m*j+a] = -1
            if a not in (i, j):
                x[m*a+i], y[m*a+j] = -1, -1
    for a, value in enumerate(u):
        if a not in x:
            x[a] = y[a]+2*value if a in y else value
        if a not in y:
            y[a] = x[a]-2*value
        check(x[a]-y[a] == 2*value)
    x = [x[a] for a in range(m*m)]
    y = [y[a] for a in range(m*m)]
    check(legal(x, m, i, 1) and legal(y, m, j, -1))
    return x, y


def decode(y, m, radius):
    active = set(range(m))
    values = [y[i*m+i] for i in range(m)]
    count = m
    while True:
        i, j = max(active, key=values.__getitem__), min(active, key=values.__getitem__)
        if values[i]-values[j] <= 4*radius:
            return Q(values[i]+values[j], 2), count
        count += 1
        if y[i*m+j] < values[i]-2*radius:
            active.remove(i)
        else:
            active.remove(j)


def test_branches():
    rng = Random(20261217)
    for m in (1, 2, 3):
        count = 0
        for u in product((-1, 0, 1), repeat=m*m):
            if not any(u):
                continue
            x, y = collide(u, m)
            for data, target in ((x, 1), (y, -1)):
                check(max(min(data[i*m:(i+1)*m]) for i in range(m)) == target)
                estimate, calls = decode(data, m, 0)
                check(estimate == target and calls <= 2*m-1)
            count += 1
        check(count == 3**(m*m)-1)
        print("ternary", m, count)
    for m in range(2, 9):
        for _ in range(100):
            u = [rng.randrange(-999, 1000) for _ in range(m*m)]
            x, y = collide(u, m)
            # Check the adjoint of rank-one null-direction elimination
            # A_i z = u[p]*z[i]-u[i]*z[p], including the redundant p row.
            p = max(range(m*m), key=lambda a: abs(u[a]))
            z = [a-b for a, b in zip(x, y)]
            def forward(v):
                return [u[p]*e-a*v[p] for a, e in zip(u, v)]
            def adjoint(w):
                t = [u[p]*e for e in w]
                t[p] -= sum(a*b for a, b in zip(u, w))
                return t
            check(not any(forward(z)))
            check(sum(a*b for a,b in zip(x,adjoint(y))) ==
                  sum(a*b for a,b in zip(forward(x),y)))
            # Independent valid scene, recentered to an arbitrary branch.
            label = rng.randrange(m)
            t = Q(rng.randrange(-50, 51), 50)
            scene = [rng.randrange(-3, 4) for _ in u]
            for a in range(m):
                scene[label*m+a] = max(t, scene[label*m+a])
                scene[a*m+label] = min(t, scene[a*m+label])
            check(legal(scene, m, label, t))
            e = Q(1, 32)
            data = [v+e*rng.choice((-1, 1)) for v in scene]
            estimate, calls = decode(data, m, e)
            check(calls <= 2*m-1 and abs(estimate-t) <= 3*e)
            check(abs(max(min(data[i*m:(i+1)*m]) for i in range(m))-t) <= e)
    print("rational directions, adjoints, noisy adaptive tests", 700)


def det(x, y):
    return x[0]*y[1]-x[1]*y[0]


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


def mix(p, q, h):
    return tuple((1-h)*a+h*b for a, b in zip(p, q))


def test_plane():
    # Coordinates = (L, M, target); anchors shared by the two hulls.
    count = 0
    signs = set()
    for a, b, c, d in product((-1, 0, 1), repeat=4):
        plus, minus = (1+Q(a,4), 1+Q(b,4), 1), (-1+Q(c,4), -1+Q(d,4), -1)
        u = sub(plus, minus)
        for i, j, k, l in product((-1, 0, 1), repeat=4):
            x1, x2 = (1, -1+Q(j,64), 1), (-1, 1+Q(l,64), -1)
            y1, y2 = (1+Q(i,64), -1, -1), (-1+Q(k,64), 1, 1)
            gap = sub(x1, y1)
            v = sub(x1, x2)
            if det(u, gap)/det(u, v) < 0:
                v = sub(y1, y2)
            alpha = det(gap, v)/det(u, v)
            beta = det(u, gap)/det(u, v)
            signs.add((alpha > 0, beta > 0))
            x = mix(x1, x2, max(beta, 0))
            y = mix(y1, y2, max(-beta, 0))
            h = abs(alpha)/(1+abs(alpha))
            x = mix(x, minus if alpha >= 0 else plus, h)
            y = mix(y, plus if alpha >= 0 else minus, h)
            check(x[:2] == y[:2] and x[2]-y[2] > Q(3, 2))
            count += 1
    check(len(signs) == 4)
    print("planar exact collisions", count)


def cheb(n, x):
    a, b = 1, x
    for _ in range(n):
        a, b = b, 2*x*b-a
    return a


def gate(m, s):
    # sin(m arcsin(s/2)) / (m*s/2), m odd.
    x = 1-s*s/2
    return (1+2*sum(cheb(i, x) for i in range(1, (m+1)//2)))/m


def test_edges():
    g, h = Q(1, 8), Q(1, 1024)
    width = Q(1, 16)*g
    G, U = 2*g-h-width, 1-g+h+width
    power = 12
    def w(s):
        return (U*U+G*G-2*s*s)/(U*U-G*G)
    scale = cheb(power, 1+g*h/4)
    divisor = cheb(power, w(width))
    for i in range(-1152, 1153):
        s = Q(i, 1024)
        z = 1-(s-h)*(s+g)/2
        penalty = 2*(cheb(power, z)/scale)**2
        if s >= h or s <= -g:
            check(0 <= penalty <= 2/scale**2)
        if -3*g/4 <= s <= -h:
            check(penalty >= 2)
        q = 8*(s/h)*(U*U-s*s)*gate(9, s)**2*cheb(power, w(s))/divisor
        if h <= s <= width:
            check(q >= 2)
        if -width <= s <= -h:
            check(q <= -2)
        if 0 <= s <= G or s <= -U:
            check(q >= 0)
        if -G <= s <= 0 or s >= U:
            check(q <= 0)
    print("edge checks", 2305)

if __name__ == "__main__":
    test_branches()
    test_plane()
    test_edges()
