"""Exact certificate for (28) at E=[0,1/4] and finite checks for (23)-(29)."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from functools import lru_cache

P=10**16
N=512

@lru_cache(None)
def cosine(i):
    # Bounds on P*cos(pi*i/N) for N a power of two.
    if i==0: return P,P
    if i==N//2: return 0,0
    if i>N//2:
        lo,hi=cosine(N-i)
        return -hi,-lo
    lo,hi=cosine(2*i)
    return isqrt(P*(P+lo)//2), isqrt(P*(P+hi)//2)+1

def y_bounds(i):
    # y^2=1+(8/9)(1-cos(theta)).
    lo,hi=cosine(i)
    return isqrt(P*(17*P-8*hi)//9),isqrt(P*(17*P-8*lo)//9)+1

def terms(y,z,h,j,up):
    # A,B evaluated at ((y-P)/(y+P),(z-P)/(z+P)), times P^3/(h*j).
    u,v=y-P,z-P
    d,e=y+P,z+P
    D=d*e
    V=u*v
    nA=P**3*(V*(D-V)+(u*e)**2+(v*d)**2)
    dA=h*j*D*(D-V)
    nB=P**3*(D+V)
    dB=h*j*(D-V)
    return nA//dA+up,nB//dB+up

def threshold():
    if N&(N-1): raise ArithmeticError
    bounds=[(y_bounds(i)[0],y_bounds(i+1)[1]) for i in range(N)]
    A0=A1=B0=B1=0
    for i,(a,b) in enumerate(bounds):
        for j,(c,d) in enumerate(bounds[:i+1]):
            m=1 if i==j else 2
            lo,lb=terms(a,c,b,d,0)
            hi,hb=terms(b,d,a,c,1)
            A0+=m*lo
            A1+=m*hi
            B0+=m*lb
            B1+=m*hb
    return Q(A0,B1),Q(A1,B0)

def frame(t,eta,ell,x):
    c=1+eta*ell
    v=[0]+x+[0,0]
    return [(v[i]+c*t*v[i+1]+eta*v[i+2])/(1+eta) for i in range(len(x)+1)]

def adjoint(t,eta,ell,y):
    c=1+eta*ell
    return [(y[i+1]+c*t*y[i]+eta*(y[i-1] if i>0 else 0))/(1+eta)
            for i in range(len(y)-1)]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

def examples():
    cnt=0
    for d,e,l,j in product((2,3,8,16),range(4),range(9),range(1,5)):
        eta=Q(e,512)
        ell=Q(l,8)
        t=Q(1,8)
        tau=(1+ell*eta)*t
        z=Q(j,1024)
        delta=z*(Q(5,2)-tau+z)
        ep=eta+delta
        tp=(tau-z)/(1+ell*ep)
        assert 0<=tp<t and t-tp>=delta/4 and ep<=Q(1,64)
        X=[Q(5,4),Q(1,2)]+[0]*(d-2)
        x=[(1+eta)*v for v in X]
        X[0]+=z/2
        xp=[(1+ep)*v for v in X]
        assert all(min(a)>=0 and a[0]>=1 and dot(a,a)<=4 for a in (x,xp))
        y=frame(t,eta,ell,x)
        assert y==frame(tp,ep,ell,xp)
        probe=[Q((-1)**i,i+3) for i in range(d+1)]
        assert dot(probe,y)==dot(adjoint(t,eta,ell,probe),x)
        normal=[1,-tau]
        while len(normal)<=d:
            normal.append(-tau*normal[-1]-eta*normal[-2])
        assert not any(adjoint(t,eta,ell,normal))
        cnt+=1
    print("exact joint collisions and adjoints",cnt)

if __name__=="__main__":
    lo,hi=threshold()
    assert Q(6219,100000)<lo<Q(1,16)<hi<Q(6281,100000)
    print("threshold bracket",float(lo),float(hi))
    examples()
