from math import comb, exp2

def inertia(n, threshold, bits):
    # Matrix entries and error radii in units 2**(-bits).
    assert bits>=8*(n-1) and 0<threshold
    s=1<<bits
    m=[comb(2*r,r)<<(bits-4*r) for r in range(2*n-1)]
    A=[[m[i+j] - (threshold if i==j else 0) for j in range(i+1)] for i in range(n)]
    E=[[0]*(i+1) for i in range(n)]
    pos=0
    for i in range(n):
        a=A[i][i]
        b=E[i][i]
        if abs(a)<=b: raise ArithmeticError('increase precision')
        pos+=int(a>0)
        for j in range(i+1,n):
            x=A[j][i]
            y=E[j][i]
            q=(x<<bits)//a
            f=1+((y<<bits)+abs(q)*b+abs(a)-1)//(abs(a)-b)
            aj,ej=A[j],E[j]
            for l in range(i+1,j+1):
                z=A[l][i]
                w=E[l][i]
                aj[l]-=(q*z)>>bits
                ej[l]+=1+((abs(q)*w+f*(abs(z)+w)+s-1)>>bits)
    return pos

def test_moments():
    # Rows: k followed by (dimension, binary power). j determined in exploratory search.
    tests={
        15:[(16,121),(17,120),(18,119),(19,118),(22,118)],
        30:[(31,246),(33,241),(36,238),(39,237),(45,237)],
        60:[(61,495),(66,483),(72,478),(78,476),(90,476)],
    }
    for k,row in tests.items():
        for n,j in row:
            bits=16*n+80
            left=inertia(n,1<<(bits-j),bits)
            right=inertia(n,1<<(bits-j-1),bits)
            if not left<=k<right:
                raise ArithmeticError((n,k,left,right))
            print(n,k,j,"%.9f %.9f"%(exp2(-(j+1)/(2*k)),exp2(-j/(2*k))))

if __name__=="__main__":
    test_moments()
