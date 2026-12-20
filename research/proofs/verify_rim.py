"""Scalar simulation. Compare the potential difference to the weighted gap."""

from pathlib import Path
import sys

import numpy as np
from scipy.special import roots_legendre

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "normal-energy"))
from equilibrium import equilibrium


def check(a, b, n=48):
    t = (a+b)/2+(b-a)/2*np.cos((np.arange(n)+.5)*np.pi/n)
    y = (1+t)/(1-t)
    shape = ((1+a)/(1-a))**2+((1+b)/(1-b))**2-2
    mass = equilibrium(1., n, a, b, True)
    peak = mass @ y
    plateau = equilibrium(1., n, a, b)[1]
    assert abs(2*(mass @ y**3) - (shape+2)*peak) < 2.e-13

    # theta=arc*(1-s²) resolves the opening square root at the arc edge.
    s, w = roots_legendre(64)
    s = (s+1)/2
    errors = []
    for h in [.6, .2, .04, .005, .001, .0001, .00001]:
        u = 1-h
        rho, q, _, c = equilibrium(u, n, a, b)
        p = equilibrium(u, n, a, b, True)
        angle = np.arccos(u)
        x = np.cos(angle*(1-s*s))
        weights = w*s*angle/np.pi
        r = ((1+t)/np.sqrt(1-2*t*u+t*t))[:, None]
        z = np.sqrt((x-u)/(x+1))
        gap = p @ (np.arctanh(r*z)-r*np.arctanh(z))
        T = t[:, None]
        density = mass @ ((1-T*T)/(1-2*T*x+T*T))
        height = weights @ gap
        loss = weights @ (gap*density)
        assert abs(height+c) < 5.e-14
        assert abs(loss-(q-plateau)) < 5.e-13
        assert (peak-2*h)*height <= loss <= peak*height
        errors.append(abs(shape*loss/(peak-rho)**2-1))
    assert errors[-1] < 3.e-5 and errors[-1] < errors[-2]
    return errors[-1]


if __name__ == "__main__":
    intervals = [(0., .25), (.05, .2), (.12, .14), (.249, .25), (0., .002)]
    print("35 weighted gaps, largest relative error at h=1e-5:",
          max(check(a, b) for a, b in intervals))
