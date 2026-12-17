"""Exact arithmetic checks for pencil.md and width.md. No optical data."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random


def check(ok):
    if not ok:
        raise ArithmeticError("certificate failed")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def solve(a, b):
    n = len(b)
    m = [list(map(Q, u)) + [Q(t)] for u, t in zip(a, b, strict=True)]
    for j in range(n):
        p = next(i for i in range(j, n) if m[i][j])
        m[j], m[p] = m[p], m[j]
        m[j] = [x/m[j][j] for x in m[j]]
        for i in range(n):
            if i != j and m[i][j]:
                m[i] = [x-m[i][j]*y for x,y in zip(m[i], m[j])]
    return [row[-1] for row in m]


def image(t, x):
    return [a+t*b for a,b in zip([0]+x,x+[0])]


def adjoint(t, y):
    return [a*t+b for a,b in zip(y,y[1:])]


def check_pair(d, t, p):
    # p is the discarded direction. Normalization cancels in the projection.
    n = [(-t)**j for j in range(d+1)]
    a = dot(n, p)
    if not a:
        return 0
    delta = abs(a)/64 * (1 if t <= Q(1, 8) else -1)
    check(0 <= t+delta <= Q(1, 4))

    def op(x):
        v = x+[0]
        rhs = [delta*(u-z*dot(n,v)/a) for u,z in zip(v,p)]
        w = [0]*d
        for i in reversed(range(d)):
            w[i] = rhs[i+1] - (t*w[i+1] if i+1 < d else 0)
        check(image(t, w) == rhs)
        return w

    columns = [op([int(i == j) for i in range(d)]) for j in range(d)]
    active = [False]*d
    for _ in range(20):
        mat = [[int(i == j)+columns[j][i]*active[j] for j in range(d)]
               for i in range(d)]
        w = solve(mat,columns[0])
        new = [x < 0 for x in w]
        if new == active:
            break
        active = new
    else:
        raise ArithmeticError("active signs did not stabilize")
    x = [int(i == 0)+max(0,u) for i,u in enumerate(w)]
    xp = [int(i == 0)+max(0,-u) for i,u in enumerate(w)]
    check(w == op(xp) and dot(w,w) <= Q(1,9))
    for scene in (x, xp):
        check(scene[0] >= 1 and min(scene) >= 0 and dot(scene,scene) <= 4)
    y = image(t,x)
    yp = image(t+delta,xp)
    check(dot(y,p) == dot(x,adjoint(t,p)))
    check(dot(n,y) == 0 and y != yp)
    diff = [u-v for u,v in zip(y,yp)]
    check(all(v*dot(p,p) == u*dot(diff,p) for v,u in zip(diff,p)))
    return 1


def test_secants():
    rng = Random(20261217)
    count = 0
    for d,t in product((1,2,3,6,10,16), (Q(0),Q(1,16),Q(1,8),Q(1,4))):
        for _ in range(5):
            p = [rng.randrange(-91,92) for i in range(d+1)]
            scale = sum(map(abs,p))
            count += check_pair(d,t,[Q(x,scale) for x in p])
    print("nonnegative compressed collisions",count)
    check(count >= 115)
    t, u = Q(1,8), Q(1,4)
    check(image(t,[u,1]) == image(u,[t,1]))


def test_kernel():
    for k in range(1,10):
        ts = [Q(i,4*k+4) for i in range(k)]
        gram = [[1/(1-t*u) for t in ts] for u in ts]
        for s in (Q(1,4), Q(1,13), Q(1,19)):
            col = [1/(1-s*t) for t in ts]
            residual = 1-(1-s*s)*dot(col,solve(gram,col))
            check(residual == prod(((s-t)/(1-s*t))**2 for t in ts))
    print("Gram ratios",27)
    # T_k(8*z+1) on [-1/4,0]. q_edge < 1/16 follows by squaring.
    check((9-Q(1,16))**2 < 80)
    p, cur = [1],[1,8]
    for k in range(1,41):
        check(min(cur) >= 0)
        f = [2*a+16*b-c for a,b,c in zip(cur+[0], [0]+cur,p+[0,0])]
        check(sum(f) == 18*sum(cur)-sum(p))
        p,cur = cur,f
        if k in (4,10,20,40):
            print("degree",k,"inverse coefficient norm to power 1/k",
                  float(dot(p,p))**(-.5/k))


def test_alternation():
    for m in range(4,25):
        delta = Q(1,100*m*m)
        nodes = [Q(i,m+1) for i in range(1,m+1)]
        check(min(b-a for a,b in zip(nodes,nodes[1:])) > Q(4,10*m))
        for j in range(1,m+1):
            slope = 2*delta*(-1)**j
            t = nodes[j-1]
            for i,ti in enumerate(nodes,1):
                value = (t-ti)**2-delta+slope*(-1)**i
                check(value-(1+abs(slope))*delta/8 > delta/2)
    print("alternation checks",21)


if __name__ == "__main__":
    test_secants()
    test_kernel()
    test_alternation()
