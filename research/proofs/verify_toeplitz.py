"""Scalar finite sections, no measured kernels. Check the first and last rows independently."""
from mpmath import mp


def matrix(coeff, rows, cols):
    return mp.matrix([[coeff(i-j) for j in range(cols)] for i in range(rows)])


def case(d, z):
    # g = (1-r²)/|1-r*w|², f = w*g. Both tails are infinite.
    r = mp.mpf(1)/3

    def g(j):
        return r**abs(j)

    def a(j):
        return g(j-1) - z*g(j)

    rect = matrix(a, d+1, d)
    unit = mp.eye(d+1)[:, 0]
    if abs(z) < 1:
        y = mp.matrix([mp.exp(1j*j) for j in range(d+1)])
        x = mp.lu_solve(matrix(lambda j: a(j+1), d, d), y[1:, :])
        b = y[0] - (rect*x)[0]
        assert mp.norm(y-b*unit-rect*x) < mp.mpf('1e-60')
        return
    x = mp.lu_solve(matrix(a, d, d), mp.eye(d)[:, 0])
    w = mp.expjpi(mp.mpf(1)/d)
    spin = mp.diag([w**i for i in range(d+1)])
    sx = spin[:d, :d]*x
    comm = rect*sx-spin*rect*x
    residual = rect*((x+sx)/2)-unit
    assert mp.norm(2*residual-comm) < mp.mpf('1e-60')
    # Sum |j*a_j| <= (1+r)/(1-r) + (1+|z|)*2*r/(1-r)^2.
    slope = (1+r)/(1-r) + (1+abs(z))*2*r/(1-r)**2
    assert 0 < mp.norm(residual) <= slope*mp.pi*mp.norm(x)/d


if __name__ == '__main__':
    mp.dps = 75
    for d in (1, 2, 7, 16, 31):
        for z in (0, -mp.mpf('0.24'), mp.mpc('0.97', '0.2'),
                  mp.mpc('1.01', '0.02'), -1.1, 2j):
            case(d, z)
    print('30 finite section checks passed')
