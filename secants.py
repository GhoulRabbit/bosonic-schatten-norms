"""Exact rational tests of the mode and transition weights.
Use u=a**n and 1/t=b**n for theta=m/n to avoid rounding.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd

def scalar(m,n,a,b):
    def d(v,w):
        if v==w:
            return F(m,n)*v**(m-n)
        return (v**m-w**m)/(v**n-w**n)
    def pair(v):
        r = F(m,m+n) if v==1 else (v**m-1)/(v**(m+n)-1)
        return v**n*r,r
    one=F(1)
    q=d(a,one)*d(b,one)/d(a,b)
    k=q/(1+q)
    A,B=pair(a)
    M,N=pair(1/b)
    assert d(1/a,one)*d(1/b,one)/d(1/a,1/b)==q
    assert pair(1/a)==(B,A)
    assert (1-A)/A == 1/(a**n*d(a,one))
    assert (1-B)/B == a**m/d(a,one)
    assert d(a,one)/q == d(a,b)/d(b,one)
    return k,A,B,M,N

def verify():
    cnt=[0]*5
    grid=list(map(F,['1/4','1/2','2/3','4/5','1','5/4','3/2','2','4']))
    for m,n in product(range(1,8),repeat=2):
        if gcd(m,n)>1:continue
        for a,b in product(grid,repeat=2):
            if b==1:continue
            orig=scalar(m,n,a,b)
            comp=scalar(n,m,1/a,1/b)
            assert all(x+y==1 for x,y in zip(orig,comp))
            k,A,B,M,N=orig
            cnt[0]+=1
            if m>n: continue
            x,y=A-B,M-N
            alpha,beta=(A+B)/2,(M+N)/2
            if m==n:
                assert 2*k==alpha+beta==1
                cnt[1]+=1
                continue
            if A*B==M*N:
                # Differentiate in log(a), including the collision a=b.
                assert a in (b,1/b)
                dB=(m*a**m-(m+n)*B*a**(m+n))/(a**(m+n)-1)
                dA=a**n*(n*B+dB)
                R=-8*(dA*B+A*dB)/(dA+dB)
                cnt[2 if a==b else 3]+=1
            else:
                R=8*(M*N-A*B)/(A+B-M-N)
                cnt[4]+=1
            assert R>0
            assert 2*k==alpha+beta-(x-y)**2/(4*(alpha+beta)+R)
    print("weight pairs, order two, u=1/t, u=t, regular small-order:",*cnt)

if __name__=='__main__':
    verify()
