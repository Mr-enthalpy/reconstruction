"""Finite checks for the localized identity. Scalar simulation only."""
import numpy as np


def test(d, z, eta, theta):
    # F(w) = w + eta * sum_{j != 0} w^j / j^2, G(w) = 1.
    # The outer linear system is finite here. This tests the algebra, not convergence.
    n = 2*d+1
    i = np.arange(n)
    m = i[:, None]-i[None, :]
    F = (m == 1).astype(float)+eta*(m != 0)/np.maximum(1, m*m)
    G = np.eye(n)
    A = F-z*G
    K = A[:d+1, :d]
    v = np.zeros(n, dtype=complex)
    v[0] = 1
    v[1:d+1] = np.linalg.solve(K[1:].T, -K[0])
    u, y = (.9j)**i[:d], (.7+.2j)**i[:d+1]
    assert abs(np.vdot(y, K@u)-np.vdot(K.conj().T@y, u)) < 2e-14
    assert max(abs(v@A[:, :d])) < 2e-14
    taper = np.clip(2-3*i/d, 0, 1)
    chi = .5-.5*np.cos(np.pi*taper)
    h = .08
    symbol = np.exp(1j*theta)+eta*(np.pi**2/3-np.pi*theta+theta**2/2)
    zeta = (1+h)*symbol
    r = np.linalg.solve(zeta*G-F, G[:, 0])
    comm = (chi[:, None]-chi[None, :])*A
    defect = v@(comm@r)
    lhs = (zeta-z)*(v@(chi*(G@r)))
    assert abs(lhs-1-defect) < 3e-14
    # An uncut finite test would have an extra right-edge term.
    assert abs((zeta-z)*(v@(G@r))-1-v@(A@r)) < 3e-14
    return abs(defect), d*np.linalg.norm(comm, 2), abs((zeta-z)*(v.conj()@(chi*r))-1-defect)


if __name__ == "__main__":
    checks = [test(d, z, .02, theta)
              for d in (8, 16, 32, 64)
              for z in (-.125, .25+.64j, -.45+.35j)
              for theta in (0, 1.4)]
    assert max(v[0] for v in checks) > 1e-5
    assert max(v[2] for v in checks) > .01
    print(len(checks), "max defect, scaled commutator, conjugation error",
          np.max(checks, axis=0))
