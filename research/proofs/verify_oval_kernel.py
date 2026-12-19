"""Independent Decimal checks for the scalar model in satellite.md (27)."""
from decimal import Decimal as D, localcontext
from itertools import product
from fractions import Fraction as Q


def powers(e, s):
    row = [D(2), s]
    for _ in range(119):
        row.append(s*row[-1] - e*row[-2])
    return row


def kernel(e, s, t, v):
    x, y = powers(e, s), powers(e, t)
    return -sum(v**j*x[j]*y[j]/(j*(1+e**j)) for j in range(1, 121))


def block(e, s, t, v):
    return (1-v*v*e*e)**2-v*(1+v*v*e*e)*s*t+v*v*e*(s*s+t*t)


def pulled(e, s, t):
    def move(x):
        return x-e*x**3+e*e*(2*x+x**5)
    slope = 1-e*(s*s+s*t+t*t) + e*e*(2+sum(
        (s**i if i else 1)*(t**(4-i) if i < 4 else 1) for i in range(5)))
    assert slope >= D(1)/2
    assert abs((s-t)*slope-(move(s)-move(t))) < D("1e-74")
    return ((1-move(s)*move(t))/slope).ln()


def check_flux():
    count = 0
    for a, b in [(0, Q(1, 4)), (Q(1, 10), Q(1, 5)), (Q(249, 1000), Q(1, 4))]:
        star = (a*a+a*b+b*b-a*a*b*b)/(1+a*b)
        assert 0 < star < 1
        for l in (0, star-Q(1, 10**8), star, star+Q(1, 10**8), 1):
            def speed(x):
                return l*x-x**3

            def acc(x):
                return 2*x+x**5-3*l*x**3

            f = (b-a)*(1+a*b)*(l-star)
            g = (acc(b)-acc(a))*(1-a*b)+(b-a)*(
                a*acc(b)+speed(a)*speed(b)+acc(a)*b)
            if l == star:
                assert g > 0 and f == 0
            for e in (Q(1, 64), (abs(f) or g)/12000, (abs(f) or g)/1200000):
                def image(x):
                    y = (1+l*e)*x
                    return y-e*y**3+e*e*(2*y+y**5)

                u, v = image(a), image(b)
                delta = (v-u)/(1-u*v)-(b-a)/(1-a*b)
                change = delta*(1-u*v)*(1-a*b)
                assert abs(change-e*f-e*e*g) <= 2209*e**3
                if 12000*e <= (abs(f) or g):
                    assert (delta > 0) == (l >= star)
                    assert abs(delta) >= 3649*e**3 + e*(abs(f) or e*g)/2
                count += 1
    print(f"{count} exact endpoint checks")


def check():
    with localcontext() as ctx:
        ctx.prec = 78
        tiny = D("1e-68")
        count = 0
        worst = worst_change = D(0)
        for e in (D(0), D(1)/4096, D(1)/256, D(1)/64):
            # Includes a double root, its two sides and the scaled endpoint.
            r = 2*e.sqrt()
            samples = sorted({D(0), D(65)/256, D(1)/4, r,
                              max(D(0), r-tiny.sqrt()), r+tiny.sqrt()})
            for s, t in product(samples, repeat=2):
                target = kernel(e, s, t, D(1))
                err = abs(target-pulled(e, s, t))
                assert err <= 3649*e**3+tiny
                if e:
                    worst_change = max(worst_change, err/e**3)
                partial, v = D(0), D(1)
                for n in range(7):
                    b = block(e, s, t, v)
                    assert b >= D(3)/4
                    err = abs(target-partial)
                    assert err <= 2*v/7+tiny
                    if v:
                        worst = max(worst, err/v)
                    tail = kernel(e, s, t, v*e)
                    partial += (-1)**n*b.ln()
                    assert abs(target-partial-(-1)**(n+1)*tail) < tiny
                    count += 1
                    v *= e
        print(f"largest normalized deformation error {worst_change:.8f}")
        print(f"{count} kernel identities, largest normalized tail {worst:.8f}")


if __name__ == "__main__":
    check_flux()
    check()
