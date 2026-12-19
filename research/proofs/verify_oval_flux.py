"""Off-line checks using the original cosine solver for (27)."""
from pathlib import Path
from runpy import run_path

from scipy.optimize import brentq


energy = run_path(str(Path(__file__).resolve().parents[1] /
                      "normal-energy" / "satellite_numeric.py"))["kernel_energy"]


def predicted(a, b):
    s = (a*a+a*b+b*b-a*a*b*b)/(1+a*b)

    def u(t):
        return s*t-t**3

    def w(t):
        return 2*t+t**5-3*s*t**3

    g = (w(b)-w(a))*(1-a*b)+(b-a)*(a*w(b)+b*w(a)+u(a)*u(b))
    return s, g/((b-a)*(1+a*b))


def check():
    roots = 0
    for a, b in ((0, .25), (.05, .25), (.1, .2), (.2, .21)):
        star, speed = predicted(a, b)
        last = float("inf")
        for i in range(9, 14):
            e = 2.**-i
            estimates = []
            for n in (24, 40):
                base = energy(a, b, 0, 0, n)

                def curve(x):
                    return energy(a, b, x, e, n)-base

                root = brentq(curve, 0, star)
                estimates.append(root)
                roots += 1
                for x, y in ((0, root), (root, star), (star, 1)):
                    slope = (curve(x)-curve(y))/((y-x)*e)
                    assert .25 < slope < 3
            assert abs(estimates[0]-estimates[1]) < 2e-10
            err = abs((star-root)/e-speed)
            assert err < 4*e and err < last
            last = err
        print(f"[{a}, {b}] drift {speed:.9g}, final error {last:.3g}")
    print(f"{roots} threshold estimates")
    for i in range(13, 17):
        e = 2.**-i
        for b in (e**.5, e, e/16):
            for n in (24, 40):
                base = energy(0, b, 0, 0, n)
                gain = base-energy(0, b, 0, e, n)
                assert gain > 0 and gain >= e**2/2-3649*e**3
    print("24 shrinking interval checks")
    for ratio in (0, .25, .75, .99):
        offsets = []
        for i in range(13, 17):
            e = 2.**-i

            def axis(t):
                b = (e*t/(1+ratio+ratio**2))**.5
                a = ratio*b
                return energy(a, b, 0, e)-energy(a, b, 0, 0)

            lo, hi = 2-9606*e, 2+9701*e
            assert axis(lo) < 0 < axis(hi)
            # Root in T/e at zero flux, not a uniqueness assertion in T.
            t = brentq(axis, lo, hi, xtol=1e-10)
            assert abs(t-2) < 8*e
            offsets.append(f"{t:.8f}")
        print(f"a/b={ratio:g}, T/e: " + " ".join(offsets))


if __name__ == "__main__":
    check()
