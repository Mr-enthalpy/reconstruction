import numpy as np

def equilibrium(u, n=64, a=0., b=.25, return_mass=False):
    t=(b+a)/2+(b-a)/2*np.cos((np.arange(n)+.5)*np.pi/n)
    x=(u-1)/2+(1+u)/2*np.cos((np.arange(n)+.5)*np.pi/n)
    r=(1+t)/np.sqrt(1-2*u*t+t*t)
    T=t[:,None]
    # Rows of B map outer omega weights to the density swept onto E.
    z=x+1j*np.sqrt(np.maximum(0,1-x*x))
    B=(np.sqrt(1-a/z)*np.sqrt(1-b/z)/(1-T/z)).real/n
    F=2*T/(1-2*x*T+T*T)
    H=(u-x)*F*r[:,None]/n
    K=r[None,:]/n-B@H.T
    assert abs(K.sum(0)-1).max()<2e-13 and np.min(K)>0
    m=np.ones(n)/n
    for step in range(100):
        nxt=K@m
        if np.max(abs(m-nxt))<2.e-16:break
        m=nxt
    else:raise ArithmeticError('fixed point')
    if return_mass:return m
    rho=r@m
    nu=H.T@m
    assert abs(nu.sum()+1-rho)<5e-13 and abs(m.sum()-1)<5e-13
    v=-np.log((b-a)/4)-.5*np.log(1-2*x*T+T*T).mean(axis=0)@nu
    c=-np.log((1+t+np.sqrt(1-2*u*t+t*t))/2)@m
    if u>-1:c-=.5*(rho-1)*np.log((1+u)/2)
    return rho,v-c, (r*2*t/(1-t)**2)@m,c

def curve(rho,n=64,a=0,b=.25):
    rc,vc,_,_=equilibrium(1,n,a,b)
    if rho>=rc:return vc
    if rho==1:return equilibrium(-1,n,a,b)[1]
    left,right=-1,1
    for _ in range(48):
        u=(left+right)/2
        r,V,_,_=equilibrium(u,n,a,b)
        if r>rho:right=u
        else:left=u
    assert abs(r-rho)<1e-12
    return V

def test_curve():
    from scipy.special import ellipk
    for a,b in ((0,.25),(.05,.25),(.12,.14)):
        A,B=(1+a)/(1-a),(1+b)/(1-b)
        rho0,V0,D,C=equilibrium(1,64,a,b)
        assert abs(rho0-np.pi*B/(2*ellipk(1-(A/B)**2)))<1e-12
        assert abs(V0-np.pi*ellipk((A/B)**2)/ellipk(1-(A/B)**2))<1e-12
        assert abs(D-rho0*(A*A+B*B-2)/4)<1e-12
        assert abs(curve(1,64,a,b)-np.arccosh((2+a+b)/(b-a)))<1e-12
        print('interval',a,b,'critical',rho0,'plateau',np.exp(-V0))
        old=0.
        for u in np.linspace(-1,1,21):
            r,v,_,_=equilibrium(u,64,a,b)
            rr,vv,_,_=equilibrium(u,32,a,b)
            assert r>old and max(abs(r-rr),abs(v-vv))<1e-12
            old=r
        if not a:
            for r in [1,1.1,1.2,1.3,1.5]:
                print("limit",r,np.exp(-curve(r)))
            for h in [1e-1,1e-2,1e-3,1e-4]:
                r,v,_,_=equilibrium(1-h)
                print('h',h,'quadratic ratio',(v-V0)/(rho0-r)**2)
            assert abs((v-V0)/(rho0-r)**2-9/16)<5.e-5

if __name__=='__main__':
    test_curve()
