"""Scalar simulation. Integrate log singularities on the actual interval."""
import numpy as np
from scipy.integrate import quad


def check():
    errors = []
    for a, b in [(0., .25), (.12, .14), (.249, .25)]:
        c, h = (a+b)/2, (b-a)/2
        for y in [0., .07, 1.1, np.pi/2, np.pi]:
            t = c+h*np.cos(y)
            for z in [1., 1j, np.exp(.79j), -1., -1j]:
                root = z*np.sqrt(1-a/z)*np.sqrt(1-b/z)
                pole = h/(z-c+root)

                def integrand(x):
                    # Half-angle product avoids subtracting nearby cosines.
                    gap = 2*h*abs(np.sin((x+y)/2)*np.sin((x-y)/2))
                    return np.log(gap)*(root/(z-c-h*np.cos(x))).real/np.pi

                value = sum(quad(integrand, l, u, epsabs=2e-11, epsrel=2e-11)[0]
                            for l, u in [(0., y), (y, np.pi)] if l < u)
                errors.append(abs(value-np.log(abs(z-t))-np.log(abs(pole))))
    print(f"{len(errors)} sweep potentials, maximum discrepancy {max(errors):.3g}")
    assert max(errors) < 1.e-10


if __name__ == "__main__":
    check()
