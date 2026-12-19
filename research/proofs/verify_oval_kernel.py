"""Independent Decimal checks for the scalar model in satellite.md (27)."""
from decimal import Decimal as D, localcontext
from itertools import product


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


def check():
    with localcontext() as ctx:
        ctx.prec = 78
        tiny = D("1e-68")
        count = 0
        worst = D(0)
        for e in (D(0), D(1)/4096, D(1)/256, D(1)/64):
            # Includes a double root, its two sides and the scaled endpoint.
            r = 2*e.sqrt()
            samples = sorted({D(0), D(65)/256, D(1)/4, r,
                              max(D(0), r-tiny.sqrt()), r+tiny.sqrt()})
            for s, t in product(samples, repeat=2):
                target = kernel(e, s, t, D(1))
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
        print(f"{count} kernel identities, largest normalized tail {worst:.8f}")


if __name__ == "__main__":
    check()
