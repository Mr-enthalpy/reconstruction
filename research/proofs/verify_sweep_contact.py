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


def check_gap():
    errors = []
    for t in [0., .13, .25]:
        for u in [-.999, -.2, .95, 1.]:
            D = lambda x: 1-2*t*x+t*t
            R = (1+t)/np.sqrt(D(u))
            r = (R-1)/(R+1)
            base = np.log(D(u))+(R-1)*np.log((u+1)/4)-2*np.log1p(-r)
            for x in sorted({-1., (u-1)/2, u, (u+1)/2, 1.}):
                h = np.sqrt((x-u)/(x+1)) if x > u else 0.
                gap = 2*(np.arctanh(R*h)-R*np.arctanh(h))
                assert gap >= 2/3*(R**3-R)*h**3-1e-13

                def integrand(y):
                    X = (u-1)/2+(u+1)/2*np.cos(y)
                    return np.log(abs(x-X))*(u-X)*2*t*R/D(X)/np.pi

                value = sum(quad(integrand, lo, hi, epsabs=2e-11)[0]
                            for lo, hi in [(0., np.pi/2), (np.pi/2, np.pi)])
                errors.append(abs(value+np.log(D(x))-base+gap))
    print(f"{len(errors)} arc potentials, maximum discrepancy {max(errors):.3g}")
    assert max(errors) < 1.e-10


if __name__ == "__main__":
    check()
    check_gap()
