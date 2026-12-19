"""Scalar checks for (26), (27) and the compensated outer distribution.

The quadrature is on the full circle. It evaluates complex distances directly.
"""
import numpy as np
from scipy.integrate import quad


def roots(e, s):
    d = np.sqrt(complex(s*s - 4*e))
    return (s+d)/2, (s-d)/2


def coefficients(e, s, j):
    x, y = roots(e, s)
    return (x**j + y**j).real / (1+e**j)


def check():
    j = np.arange(1, 49)
    theta = 2*np.pi*(np.arange(257)+.31)/257
    phase = np.exp(1j*theta)
    modes = phase[:, None]**j
    count = walls = balances = 0
    worst = 0
    for e in (0., 1/1024, 1/128, 1/64):
        w = phase + e*phase.conj()
        samples = sorted(set([0, .125, 2*np.sqrt(e), .25, 65/256]))
        laws = []
        for s in samples:
            c = coefficients(e, s, j)
            density = 1+2*modes.real@c
            laws.append(density)
            assert .1 < density.min() and density.max() < 1.9
            assert abs(density.mean()-1) < 1e-14
            assert np.max(abs(density@modes/len(theta)-c)) < 1e-14
            for t in samples:
                reg = np.mean(density*np.log(abs(w-t)))
                expected = -np.sum(c*coefficients(e, t, j)*(1+e**j)/j)
                assert abs(reg-expected) < 2e-14
                count += 1
            for y in (0., .67, np.pi):
                z = np.exp(1j*y)
                point = z+e*z.conjugate()

                def integrand(r):
                    u = np.pi*r**4
                    v = z*np.expm1(1j*u)
                    a = z*np.expm1(-1j*u)
                    plus = (1+2*np.cos(j*(y+u))@c)*np.log(abs(v+e*v.conjugate()))
                    minus = (1+2*np.cos(j*(y-u))@c)*np.log(abs(a+e*a.conjugate()))
                    return 2*r**3*(plus+minus)

                # Fourth power substitution on both sides of the logarithmic pole.
                actual, _ = quad(integrand, 0., 1., epsabs=1e-11, epsrel=1e-11)
                worst = max(worst, abs(actual-np.log(abs(point-s))))
                walls += 1
        mass = np.arange(1, len(samples)+1, dtype=float)
        mass /= mass.sum()
        moments = mass @ np.array([coefficients(e, s, j) for s in samples])
        for t in (0, .07, .25, .5):
            outer = (1-t*(mass @ laws))/(1-t)
            assert outer.min() > .1 and outer.max() < 1.9
            observed = outer @ modes/len(theta)
            assert np.max(abs(t*moments+(1-t)*observed)) < 1e-14
            balances += 1
    assert worst < 5e-11
    print(f"{count} regular terms, {walls} boundary integrals, "
          f"{balances} compensated laws, max boundary error {worst:.3g}")


if __name__ == "__main__":
    check()
