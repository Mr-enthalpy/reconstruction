"""Simulation only. Check the boundary transform and the conformal distance."""
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import ellipk
from satellite_numeric import kernel_energy


def check_crop(d):
    j = np.arange(d+1)
    u, weights = leggauss(32)
    def h(m):
        return np.sinc(m[..., None]+.02+.08*u)**2 @ (weights/2)
    H = h(j[:, None]-j)
    b = np.linalg.solve(H, h(j+1))
    eta = 1/64
    W = np.zeros_like(H)
    for i in j:
        for l in j:
            if i != l:
                W[l,abs(i-l)-1] += np.sign(i-l)*eta**int(min(i,l))*b[i]
    assert np.linalg.norm(W, 2) <= np.sqrt(2)*np.linalg.norm(b, 1)
    for z in [0, -.125, -.25, .14+.5j]:
        P = [1, z]
        while len(P) <= d:
            P.append(z*P[-1]-eta*P[-2])
        N = np.linalg.solve(H.T, (np.eye(d+1)+eta*W)@P)
        m = j[:, None]-j[:-1]
        K = h(m-1)-z*H[:, :-1]+eta*h(m+1)
        assert abs(N@K).max() < 2e-15


def check_two_steps(d):
    lam = .125
    j = np.arange(d+1)
    m = j[:, None]-j[:-1]
    for z in [-.25, -.125, 0, .15j]:
        u = 2*(1+lam)*z/(1+np.sqrt(1+4*lam*(1+lam)*z))
        v = -1/lam-u
        N = u**j-u**(d+1)*v**(j-d-1)
        K = ((m == 1)+lam*(m == 2))/(1+lam)-z*(m == 0)
        assert abs(N@K).max() < 3e-15
        assert np.linalg.norm(N-u**j) <= abs(u)**(d+1)+1.e-15


def amplitude(p, n):
    # Fold both tails onto the angular grid, not onto the physical sensor.
    u, wt = leggauss(24)
    z = np.arange(-8192, 8193)[:, None]+p*u
    def fold(values):
        return np.fft.ifft(np.bincount(np.arange(-8192, 8193) % n,
                                        weights=values@(wt/2)))*n
    return fold(np.sinc(z-1)*np.sinc(z+1))/fold(np.sinc(z)**2)


def distance(n, eta, q, ell, ratio, endpoint=.25):
    # Real-part collocation of log(psi(z)/z) on the perturbed boundary.
    w = np.exp(2j*np.pi*np.arange(n)/n)
    boundary = (w+eta/w+2*q*ratio)/(1+ell*eta)
    M = np.vander(boundary[:n//2+1], n//2+1, increasing=True).real
    coeff = np.linalg.solve(M, -np.log(abs(boundary[:n//2+1])))
    return np.arctanh(endpoint*np.exp(np.polynomial.polynomial.polyval(-endpoint, coeff)))


def compare(n):
    def D(m):
        return -.5 if m == 1 else 2/(m*m-1)
    g = D(1)+sum((D(i-1)+D(i+1))*(-.25)**i for i in range(1, 40))
    assert -.20 < g < -.19
    for ell in (0, .5, 1):
        dist = distance(n, 1/128, 0, ell, 0)
        t = np.exp(-4*dist)
        V = np.pi*ellipk(t)/ellipk(1-t)
        assert abs(V-kernel_energy(0., .25, ell, 1/128)) < 1e-12
    slopes = []
    for p in (1/8, 1/16, 1/32):
        eta = (p*p/3)**2
        ratio = amplitude(p, n)
        for sign in (-1, 1):
            dist = distance(n, eta, sign*np.sqrt(eta), 1/16, ratio)
            slope = (dist-np.arctanh(.25))*(15/4)/eta
            slopes.append(slope)
            print(n, p, sign, slope, "limit", -g*sign)
    return np.array(slopes), g


def phase_difference(n, p):
    # Two known static states. Compare once with a=0, then with a=15/64.
    eta = (p*p/3)**2
    ratio = amplitude(p, n)
    def half_difference(t):
        args = (1/16, ratio, t)
        return (distance(n, eta, np.sqrt(eta), *args)
                - distance(n, eta, -np.sqrt(eta), *args))/(2*eta)
    wide = half_difference(.25)
    return np.array([wide, wide-half_difference(15/64)])


def response(t):
    return 1-(1/t+t)*np.log1p(t)


if __name__ == "__main__":
    for d in (2, 8, 32, 64):
        check_crop(d)
        check_two_steps(d)
    coarse, _ = compare(128)
    fine, target = compare(256)
    assert abs(coarse-fine).max() < .001
    assert abs(fine[-2:]-[target, -target]).max() < .001
    expected = np.array([response(.25), response(.25)-response(15/64)])
    for n in (128, 256):
        for p in (1/8, 1/16, 1/32):
            actual = phase_difference(n, p)
            print("phase", n, p, actual, "limit", expected)
            assert actual[0] > 0 > actual[1]
        assert max(abs(actual/expected - 1)) < .02
