"""Disk law from the closed log kernel vs the original ellipse power sums."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path

import numpy as np
from scipy.optimize import brentq

energy = run_path(str(Path(__file__).resolve().parents[1] /
                      "normal-energy" / "satellite_numeric.py"))["kernel_energy"]
predicted = run_path(str(Path(__file__).with_name("verify_oval_flux.py")))["predicted"]


def disk_rule(a, b, n):
    # Solve the disk equilibrium directly, with log(1-st) integrated at
    # cosine nodes and the singular real-line energy diagonal in cosine.
    z = np.pi * (np.arange(n) + .5) / n
    x = (a + b + (b - a) * np.cos(z)) / 2
    modes = np.arange(1, n)
    c = np.cos(np.outer(modes, z)) / n
    st = np.outer(x, x)
    smooth = np.log1p(-st)
    modes_cost = np.diag(.5 / modes) + c @ smooth @ c.T
    w = 1 / n - c.T @ np.linalg.solve(modes_cost, c @ smooth.mean(axis=1))
    assert abs(w.sum() - 1) < 1e-13 and w.min() > 0
    return x, w


def means(a, b, n):
    x, w = disk_rule(a, b, n)
    st = np.outer(x, x)
    aa = st + (x[:, None]**2 + x**2) / (1-st)
    bb = (1+st) / (1-st)
    return w @ aa @ w, w @ bb @ w


def check():
    count = 0
    for l in (0, Q(1, 16), Q(1, 2), 1):
        for i in range(17):
            x = Q(i, 64)
            u = (l*x - x**3) / (1-x*x)

            def flow(e):
                return (x+e*u) / (1+e*u*x)

            def cayley(t):
                return (1+t) / (1-t)

            for e in (Q(1, 64), Q(1, 1024)):
                assert cayley(flow(e))*cayley(flow(-e)) == cayley(x)**2
                count += 1
    print(count, "exact endpoint reflections")
    for a, b in ((0, .25), (.05, .25), (.1, .2), (.2, .21), (.23, .231)):
        star, drift = predicted(a, b)
        ma, mb = means(a, b, 48)
        ua, ub = means(a, b, 24)
        assert max(abs(ma-ua), abs(ma-star*mb), abs(mb-ub)) < 2e-13 and mb >= 1
        base = energy(a, b, 0, 0)
        for l in (0, star, .5, 1):
            target = ma - l*mb
            for j in range(7, 14):
                e = 2.**-j
                diff = energy(a, b, l, e) - base
                assert abs(diff-e*target) < 8*e**2
                if l == star:
                    loss = drift*mb
                    assert abs(diff+e**2*loss) < 12*e**3
                    root = brentq(lambda x: energy(a, b, x, e)-base, 0, star)
                    assert abs(diff/(e*(root-star))-mb) < 8*e
                    for tau in (-1, 0, loss/2, loss, 2*loss):
                        gamma = base-tau*e**2
                        delta = min(base, gamma)-min(base+diff, gamma)
                        assert abs(delta/e**2-np.clip(loss-tau, 0, loss)) < 12*e
        print(f"[{a}, {b}] A/B={ma/mb:.12f}, B={mb:.12f}, quadratic={-drift*mb:.12f}")


if __name__ == "__main__":
    check()
