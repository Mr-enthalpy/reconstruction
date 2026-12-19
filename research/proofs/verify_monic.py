"""Independent finite checks for the log determinant argument in strict.md."""

from math import comb
from mpmath import mp


def gram(n):
    # X = -sin²(theta)/4 with theta uniform on [0, pi].
    moments = [mp.mpf(comb(2*j, j)) / (-16)**j for j in range(2*n-1)]
    return mp.matrix([[moments[i+j] for j in range(n)] for i in range(n)])


def check():
    grams = {n: gram(n) for n in range(1, 18)}
    logs = {}
    for n, g in grams.items():
        eigen = mp.eigsy(g, eigvals_only=True)
        logs[n] = [mp.log(eigen[j]) for j in reversed(range(n))]
    for z in (mp.mpf("1e-20"), 1, mp.mpf("1e24"), mp.mpf("1e52")):
        last_det, last_ratio = 1, mp.inf
        for n, g in grams.items():
            h = mp.eye(n) + z*g
            det = mp.det(h)
            ratio = det / last_det
            p = mp.matrix(n, 1)
            p[n-1] = 1
            if n > 1:
                p[:n-1, :] = mp.lu_solve(h[:n-1, :n-1], -h[:n-1, n-1:])
            value = mp.fdot(p, p) + z*mp.fdot(p, g*p)
            assert abs(value/ratio - 1) < mp.mpf("1e-70")
            assert ratio <= last_ratio
            last_det, last_ratio = det, ratio

    cases = 0
    for n in range(2, 18):
        for m in range((17-n)//2 + 1):
            for k in range(n+1):
                a, b, c = (mp.fsum(logs[j][:k]) for j in (n, n+m, n+2*m))
                t = -logs[n+m][min(k, n+m-1)]
                slack = mp.fsum(mp.log1p(mp.exp(t+x)) for x in logs[n+m]) - k*t - b
                assert 0 <= slack <= (n+m)*mp.log(2)
                assert a + c <= 2*(b+slack)
                cases += 1
    print(f"monic minima: {4 * len(grams)}, midpoint and envelope: {cases}")


if __name__ == "__main__":
    with mp.workdps(160):
        check()
