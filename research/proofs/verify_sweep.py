"""Scalar simulation only. Integrate the original two kernels on split arcs."""
import numpy as np
from scipy.special import roots_legendre


def check():
    s, w = roots_legendre(80)
    s, w = (s+1)/2, w/2
    n = 32
    theta = (np.arange(n)+.5)*np.pi/n
    worst = 0.
    count = 0
    for a, b in [(0., .25), (.12, .14), (0., .0001), (.249, .25)]:
        t = (a+b)/2+(b-a)/2*np.cos(theta)
        T = t[:, None]
        previous = None
        for u in [-1., -.99999, -.9, -.25, 0., .5, .99999, 1.]:
            h = np.arccos(u)
            y = np.r_[h*s, h+(np.pi-h)*s*s]
            q = np.r_[w*h, 2*s*w*(np.pi-h)]/np.pi
            x, z = np.cos(y), np.exp(1j*y)
            R = (1+t)/np.sqrt(1-2*t*u+t*t)
            D = 1-2*T*x+T*T
            free = R[:, None]*2*T/D*np.sqrt((1-x)*np.maximum(u-x, 0))
            kept = R[:, None]-free
            assert kept.min() > 0
            if u == 1.:
                np.testing.assert_allclose(kept, (1-T*T)/D, atol=2e-14)
            beta = (np.sqrt(1-a/z)*np.sqrt(1-b/z)/(1-T/z)).real
            K = (kept*q) @ beta.T/n
            X = (u-1)/2+(1+u)/2*np.cos(theta)
            r = (R-1)/(R+1)
            P = (1-r[:, None]**2)/(1-2*r[:, None]*np.cos(theta)+r[:, None]**2)
            for j in [0, 1, 2, 7]:
                err = abs(free @ (q*x**j) - (R[:, None]-P) @ (X**j/n)).max()
                worst = max(worst, err)
                assert err < 1.e-12
            np.testing.assert_allclose(K.sum(axis=1), 1, atol=1.e-12, rtol=0.)
            p = np.ones(n)
            for _ in range(40):
                p = p @ K
            assert abs(p.mean()-1) < 1.e-12
            assert abs(p @ K - p).max() < 1.e-12
            rho = p @ R/n
            # The chart is undefined at y=0. Quadrature may include it
            # with weight zero when the first subarc degenerates.
            mask = q > 0
            Y = y[mask]
            coord = 1/np.tan(Y/2)  # avoid cancellation in 1-cos(Y)
            Z = (1-coord**2+2j*coord)/(1+coord**2)
            np.testing.assert_allclose(Z, -np.exp(-1j*Y), atol=2.e-15, rtol=0.)
            retained = p @ kept/n
            assert abs(retained @ q-1) < 1.e-12
            assert abs(beta @ (q*retained)-p).max() < 1.e-12
            for extra in ([0., .25] if u == 1. else [0.]):
                ratio = rho+extra
                rest = ratio-retained
                assert rest.min() > -1.e-12
                assert abs(q @ rest-(ratio-1)) < 1.e-12
                if u < 1.:
                    assert np.max(abs(rest[x >= u]), initial=0.) < 1.e-12
                for limit in [-1., -.1, .7, 1.]:
                    active = (-x <= limit)
                    lhs = (q*active) @ (retained+rest)
                    assert abs(lhs-ratio*(q @ active)) < 1.e-12
            if previous is not None:
                v, R0, p0, rho0 = previous
                d = (R-R0) @ p0/n
                assert abs(p-p0).mean() <= 4*d/3+1.e-12
                assert abs(rho-rho0-d) <= 4*d/9+1.e-12
                assert 5/108 <= (rho-rho0)/((u-v)*(a+b)) <= 65/18
                count += 1
            previous = u, R, p, rho
        assert 1+(a+b)/3 <= rho <= 5/3
    print(f"{count} mass comparisons, max transport error {worst:.3g}")


if __name__ == "__main__":
    check()
