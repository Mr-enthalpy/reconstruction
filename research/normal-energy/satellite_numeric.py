import numpy as np
from scipy.special import ellipk


def kernel_energy(a,b,ell,eta,n=40):
    # Real segment, log part diagonal in cosine basis.
    theta=np.pi*(np.arange(n)+0.5)/n
    r=np.arange(1,n)
    c=1+ell*eta
    x=c*((a+b)/2+(b-a)/2*np.cos(theta))
    M=np.cos(r[:,None]*theta[None,:])
    # Smooth term in G; sum F_j(x)F_j(y)/(j*(1+eta**j)).
    p,q=np.full(n,2.),x
    smooth=np.zeros((n,n))
    for j in range(1,51):
        smooth+=np.outer(q,q)/(j*(1+eta**j))
        p,q=q,x*q-eta*p
    C=np.vstack((np.ones(n),M))/n
    gram=np.diag(np.r_[-np.log(c*(b-a)/4),.5/r])-C@smooth@C.T
    coeff=np.r_[1.,np.linalg.solve(gram[1:,1:],-gram[1:,0])]
    assert np.min(1+coeff[1:]@M)>.8
    return coeff@gram@coeff


def predicted(a,b,ell,eta):
    def psi(t):
        s=(1+ell*eta)*t
        return s-eta*s**3+eta**2*(2*s+s**5)
    D=np.arctanh(psi(b))-np.arctanh(psi(a))
    u=np.exp(-4*D)
    return np.pi*ellipk(u)/ellipk(1-u)


def test_satellite():
    for a,b in ((0,.25),(.05,.25),(.1,.2),(.2,.21)):
        cutoff=(a*a+a*b+b*b-a*a*b*b)/(1+a*b)
        base=predicted(a,b,0,0)
        assert abs(kernel_energy(a,b,0,0)-base)<1e-12
        print("E",a,b,"cutoff",cutoff)
        for ell in (0,cutoff,.5,1.):
            prev=None
            for eta in (1/128,1/256,1/512,1/1024):
                Q=kernel_energy(a,b,ell,eta)
                assert abs(Q-kernel_energy(a,b,ell,eta,24))<1e-12
                assert abs(Q-predicted(a,b,ell,eta))<8*eta**3
                if prev is not None and ell==cutoff:
                    assert 3.7<(prev-base)/(Q-base)<4.3
                prev=Q
            assert (Q-base)*(1 if ell==0 else -1)>0
            if a==0:
                print("ell",ell,"diff",Q-base,"scaled",(Q-base)/(eta**(2 if ell==cutoff else 1)))

if __name__=="__main__":
    test_satellite()
