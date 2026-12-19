"""Finite rational checks of coefficient identities, not of norm optimality."""
from fractions import Fraction as F
from math import comb
from collections import Counter

def M(c):
    return c/(1-c)

def pol(c):
    return (1-c)/(1+c)

def coefficients(t, a):
    # Spectrum ratio t of the sandwiched identity. State ratio a=t^r.
    K = 2*(t-a)/((1-t)*(1+a))
    B = (t*t-a*a)/((1-t*t)*(1+a)**2)
    alpha = (1-a)/((1+a)*(1-t*t))
    assert K == 2*pol(a)*(M(t)-M(a))
    assert (4*B-K*K)*(a-t*t) >= 0
    assert (4*B == K*K) == (a == t*t)
    for u,v,z2 in [(1,0,0),(0,1,0),(1,1,1),(3,2,5),(2,4,3)]:
        tangent = alpha*(u+t*v)**2-K*(u*v-z2)
        assert tangent == ((u+a*v)/(1+a))**2+B*(u-v)**2+K*z2
    return B,K

def instance(x,a,y,b):
    m,n = M(x),M(y)
    Jp,Jq = M(a/x),M(b/y)
    k = (1+n+Jq)/(1+m+Jp)
    w = n-k*m
    gap = 1+w-k
    if min(w, gap) < 0 or (not w and not gap):
        return
    assert k*Jp == gap+Jq
    lam = k*m*(1+m)/(n*(1+n))
    v = m-lam*n
    assert v == m*gap/(1+n) and 1+v-lam == (1+m)*w/n
    assert v == M(a)-lam*M(b)
    assert m-M(a) == lam*(n-M(b))
    assert (M(y)-M(b))*(M(b/y)-M(b)) == b/(1-b)**2
    h = lam*pol(a)/pol(b)
    D,U = pol(a)*v,pol(a)*(1+v-lam)
    assert min(D,U,h)>=0 and D+U+h==1
    assert (D+b*(1-U))/(1+b)==a/(1+a)
    assert (1-D)*(1-U)-h == D*U
    B1,K1 = coefficients(x,a)
    B2,K2 = coefficients(y,b)
    assert h*K2==K1 and h*h*B2<=B1
    assert h*b/((1+b)**2*pol(a)*pol(b))==lam*b/(1-b)**2
    if not w: return 'loss'
    if not gap: return 'amplification'
    if k==1: return 'additive'
    return 'thermal loss' if k<1 else 'thermal amplification'

def spin_test(J,c):
    # Multiplicity of each excitation in the sum of spin strings
    mult = [0]*(J+1)
    mass = F(0)
    for j in range(J//2+1):
        L = J-2*j
        count = comb(J,j)-(comb(J,j-1) if j else 0)
        mass += count*c**j*(1-c**(L+1))/((1-c)*(1+c)**J)
        for h in range(L+1):
            mult[j+h]+=count
            assert (h+1)*(L-h)-h*(L-h+1)==J-2*(j+h)
    assert mass==1
    assert mult == [comb(J,j) for j in range(J+1)]

if __name__ == '__main__':
    assert instance(F(1,4),F(1,8),F(1,6),F(1,36))=='loss'
    counts=Counter()
    ratios=sorted({F(i,j) for j in range(2,10) for i in range(1,j)})
    for r in ratios:
        for y in ratios:
            for P,Q in [(3,2),(3,3),(4,3),(4,4)]:
                typ=instance(r*r,r**P,y,y**Q)
                if typ: counts[typ]+=1
        for J in range(1,22):
            spin_test(J,r)
    for key in ('loss','amplification','additive','thermal loss','thermal amplification'):
        assert counts[key]>0
        print(key,counts[key])
    print('spin decompositions',len(ratios)*21)
    print('All exact checks passed.')
