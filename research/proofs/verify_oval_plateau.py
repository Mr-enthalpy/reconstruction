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


def wall_energy(e, phase, density):
    # Average over pairs with fixed angular separation before integrating
    # the log singularity. sumMode includes the ellipse distortion.
    def integrand(r):
        u = np.pi*r**4
        total = 0.
        for sign in (-1, 1):
            rotation = np.exp(sign*1j*u)
            v = phase*rotation
            d = phase*np.expm1(sign*1j*u)
            pair = density(phase)*density(v)
            total -= np.mean(pair*np.log(abs(d+e*d.conj())))
        return 2*r**3*total

    return quad(integrand, 0., 1., epsabs=3e-12, epsrel=3e-12)[0]


def check_gap(e, phase, j, samples, mass, moments, t):
    # Compare an independent distance-based wall integral to the sum of
    # squares.  Both odd and even modes are perturbed.
    def density(z):
        return 1-2*t/(1-t)*((z[:, None]**j).real@moments)

    m = moments*(1+e**j)
    reg = -np.sum(m*m/(j*(1+e**j)))
    source = -np.log(abs(phase[:, None]+e*phase.conj()[:, None]-samples))@mass
    for a, b in ((0., 0.), (.019, -.023)):
        def law(z):
            return density(z)+2*(a*z.real+b*(z*z).imag)

        assert law(phase).min() > 0
        coupling = np.mean(law(phase)*source)
        cost = wall_energy(e, phase, law)
        gap = 2*t*(1-t)*coupling+(1-t)**2*cost-t*t*reg
        predicted = (1-t)**2*((1+e)*a*a+(1-e*e)*b*b/2)
        assert abs(gap-predicted) < 3e-11, (e, t, gap, predicted)
        yield abs(gap-predicted)


def check():
    j = np.arange(1, 49)
    theta = 2*np.pi*(np.arange(257)+.31)/257
    phase = np.exp(1j*theta)
    modes = phase[:, None]**j
    count = walls = balances = 0
    worst = 0
    gaps = []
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
            if t in (.25, .5):
                gaps.extend(check_gap(e, phase, j, samples, mass, moments, t))
    assert worst < 5e-11
    print(f"{len(gaps)} energy gaps, max error {max(gaps):.3g}")
    print(f"{count} regular terms, {walls} boundary integrals, "
          f"{balances} compensated laws, max boundary error {worst:.3g}")


if __name__ == "__main__":
    check()
