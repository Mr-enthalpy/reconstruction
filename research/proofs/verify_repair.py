"""Independent rational evaluation of the finite nonlinear recurrence in theorem 15."""
from fractions import Fraction as F
from itertools import product
from random import Random


def norm2(x):
    return sum(a*a for a in x)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def image(x, t, eta, ell):
    u = (1+ell*eta)*t
    z = [F(0)] + x + [F(0), F(0)]
    return [(z[i]+u*z[i+1]+eta*z[i+2])/(1+eta) for i in range(len(x)+1)]


def adjoint(p, t, eta, ell):
    u = (1+ell*eta)*t
    return [((p[i-1]*eta if i else 0)+u*p[i]+p[i+1])/(1+eta)
            for i in range(len(p)-1)]


def check_pair(x, xp, t, s, eta, ell, e, ep, eps):
    d = len(x)
    assert len(xp) == d and len(e) == len(ep) == d+1
    assert max(norm2(e), norm2(ep)) <= eps**2 and t-s > 128*eps
    for a in (x, xp):
        assert min(a) >= 0 and a[0] >= 1 and norm2(a) <= 4
    y = [a+b for a,b in zip(image(x,t,eta,ell),e,strict=True)]
    yp = [a+b for a,b in zip(image(xp,s,eta,ell),ep,strict=True)]
    v = (1+ell*eta)*s
    delta = (1+ell*eta)*(t-s)/1024
    w = [(1+eta)*(a-b) for a,b in zip(y,yp,strict=True)]
    h = [F(0)]*(d+2)
    for j in reversed(range(d)):
        h[j] = w[j+1]-v*h[j+1]-delta*max(h[j+1],0)-eta*h[j+2]
    A = w[0]-v*h[0]-delta*max(h[0],0)-eta*h[1]
    assert norm2(w) <= 512 and norm2(h) <= 4096 and A >= 64*delta
    k = delta/A
    assert 0 < k <= F(1,64)
    def lift(sign):
        z = [k*max(sign*a,0) for a in h[:d]]
        z[0] += 1
        assert min(z) >= 0 and z[0] >= 1 and norm2(z) <= 4
        return z
    tnew = s+(t-s)/1024
    f = image(lift(1),tnew,eta,ell)
    g = image(lift(-1),s,eta,ell)
    assert all(a-b == k*(c-d0) for a,b,c,d0 in zip(f,g,y,yp,strict=True))
    # A basis of the orthogonal complement of the *original* frame difference.
    pivot = max(range(d+1),key=lambda j: abs(w[j]))
    assert w[pivot] != 0
    noisy = 0
    for j in range(d+1):
        if j == pivot:
            continue
        row = [F(0)]*(d+1)
        row[j],row[pivot] = w[pivot],-w[j]
        assert dot(row,y) == dot(row,yp) and dot(row,f) == dot(row,g)
        assert dot(row,image(x,t,eta,ell)) == dot(x,adjoint(row,t,eta,ell))
        noisy += dot(row,e) != dot(row,ep)
    return noisy, min(h)<0<max(h)


if __name__ == "__main__":
    rand = Random(20261218)
    total = noisy = mixed = 0
    for d,eta,ell,s,q in product((1,2,3,9,23), (F(0),F(1,128),F(1,64)),
                                  (F(0),F(1,2),F(1)), (F(0),F(1,8)), (0,1,2)):
        t = F(1,4)
        eps = (t-s)/129 if q else F(0)
        def scene():
            if q == 2:
                return [F(2)] + [F(0)]*(d-1)
            return [F(rand.randrange(8,13),8)] + [
                F(rand.randrange(5),16) for _ in range(d-1)]
        e,ep = [F(0)]*(d+1), [F(0)]*(d+1)
        e[0],ep[d] = -eps,eps
        n,m = check_pair(scene(),scene(),t,s,eta,ell,e,ep,eps)
        total += 1
        noisy += n
        mixed += m
    assert mixed > 0 and noisy > 0
    print("rational pairs",total,"rows needing noise",noisy,"mixed signs",mixed)
