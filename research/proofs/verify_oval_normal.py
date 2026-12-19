"""Check the cropped physical normal, the trace filter and finite spectral increments."""
import numpy as np


def camera(n, e, s):
    row, col = np.ogrid[:n, :n-1]
    return ((row == col+1) + s*(row == col) + e*(row == col-1))/(1+e)


def trace(n, e, s):
    root = np.sqrt(s*s - 4*e + 0j)
    j = np.arange(n)
    v = ((-s+root)/2)**j + ((-s-root)/2)**j
    return v.real / np.sqrt(1+e**(2*j)+2*(j == 0))


def check():
    worst = 0.
    cases = comparisons = 0
    for e in (0., 1/1024, 1/128, 1/64):
        for n in (2, 3, 5, 8, 16, 31):
            w = 1/np.sqrt(1+e**(2*np.arange(n)))
            w[0] = 1
            transform = w[:, None]*(np.eye(n)-e*np.eye(n, k=-2))
            sv = np.linalg.svd(transform, compute_uv=False)
            assert 63/128 <= sv[-1] <= sv[0] <= 65/64
            for s in (0., .125, 2*np.sqrt(e), .25, 65/256):
                a = camera(n, e, s)
                left, singular, _ = np.linalg.svd(a, full_matrices=True)
                v = left[:, -1]/left[0, -1]
                assert singular[-1] >= .5
                worst = max(worst, np.linalg.norm(transform@v-trace(n, e, s)))
                cases += 1
        # Midpoint cosine quadrature integrates all Gram entries in these windows.
        for lo, hi in ((0., 65/256), (.125, .25), (.249, .25)):
            x = (lo+hi)/2 + (hi-lo)/2*np.cos(np.pi*(np.arange(64)+.5)/64)
            mat = np.array([trace(32, e, s) for s in x])/8
            def spectrum(n):
                return np.linalg.svd(mat[:, :n], compute_uv=False)**2
            big = spectrum(32)
            for n in (2, 3, 5, 8, 13, 18):
                delta = big[:n]-spectrum(n)
                # Absolute roundoff allowance, no relative claim for tiny modes.
                assert np.all(delta >= -5e-15)
                assert np.all(delta <= 4.**(2-n)+5e-15)
                comparisons += n
    assert worst < 1e-13
    print(f"{cases} cropped rays, max error {worst:.3g}, {comparisons} eigenvalue comparisons")


if __name__ == "__main__":
    check()
