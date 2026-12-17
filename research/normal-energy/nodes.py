from math import sqrt
from fractions import Fraction as F
import numpy as np
from mpmath import mp
from equilibrium import equilibrium
from inertia import inertia


def nodes(d,k,base):
    rho=d/k
    lo,hi=-1.,1.
    for _ in range(46):
        u=(hi+lo)/2
        if equilibrium(u)[0]<rho:lo=u
        else:hi=u
    n=64
    mass=equilibrium((hi+lo)/2,n,return_mass=True)
    angles=(np.arange(n)+.5)*np.pi/n
    j=np.arange(1,25)
    coeff=2*(np.cos(j[:,None]*angles)@mass)/j
    theta=np.pi*(np.arange(k)+.5)/k
    for _ in range(20):
        theta=np.pi*(np.arange(k)+.5)/k-coeff@np.sin(j[:,None]*theta)
    return [int(round(s*base)) for s in (1+np.cos(theta))/8]


def upper_sq(d,k):
    base=1<<24
    pts=nodes(d,k,base)
    assert len(set(pts))==k and min(pts)>=0 and max(pts)<=base//4
    # Exact integer polynomial L = product(base*t - point).
    P=[1]
    for v in pts:
        P=[base*x-v*y for x,y in zip([0]+P,P+[0])]
    m=d+1-k
    def lag(h):
        return sum(P[i]*P[i+h] for i in range(len(P)-h))
    H=[[lag(abs(i-j)) for j in range(m)] for i in range(m)]
    mp.dps=90
    scale=1<<180
    D=base**(2*k)
    B0=mp.inverse(mp.matrix(H))
    B=[[int(mp.nint(B0[min(i,j),max(i,j)]*scale*D))
        for j in range(m)] for i in range(m)]
    error=max(sum(abs(sum(B[i][s]*H[s][j] for s in range(m))
                      -(scale*D if i==j else 0)) for j in range(m))
              for i in range(m))
    assert error*10**25<scale*D
    poly=[0]*(2*m-1)
    for i in range(m):
        for j in range(m):
            poly[i+j]+=B[i][j]

    def at(A,x,y):
        # y^(deg A) * A(x/y).
        v=A[-1]
        for i,c in enumerate(reversed(A[:-1]),1):
            v=v*x+(c<<(y*i))
        return v

    N=1<<(4*d*d).bit_length()
    y=(4*N).bit_length()-1
    G=max(at(P,i,y)**2*at(poly,i,y) for i in range(N+1))
    return F(G,((scale*D-error)<<(2*d*y)))*F(N,N-d*d)**2


if __name__=='__main__':
    for n,k,j in [(16,15,121),(33,30,241),(36,30,238),(45,30,237),
                  (66,60,483),(72,60,478),(90,60,476)]:
        bits=16*n+80
        assert inertia(n,1<<(bits-j-1),bits)>k
        ratio=upper_sq(n-1,k)*(1<<(j+1))
        assert ratio < F(253,100)**2 and ratio*F(16,15) < F(261,100)**2
        print(n,k,sqrt(float(ratio)),flush=True)
