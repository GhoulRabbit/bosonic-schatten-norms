"""Numerical regression tests for the mode and perturbation comparison.

The inputs include signed, correlated modes and unrestricted finite
matrix perturbations. These tests do not establish any norm inequality.
They require Python 3 and NumPy. Run without -O.
"""
from functools import reduce
from itertools import product
from math import prod

import numpy as np

rng = np.random.default_rng(762303)
eye = np.eye
eig = np.linalg.eigvalsh

def adj(x):
    return x.conj().T

def congr(d,x):
    return d[:,None]*x*d[None,:]

def agree(x,y,tol=4e-9):
    np.testing.assert_allclose(x,y,atol=tol,rtol=tol)

def herm(x):
    agree(x,adj(x))
    return (x+adj(x))/2

def kron(xs):
    return reduce(np.kron,xs)

def draw(n,m):
    return rng.normal(size=(n,m))+1j*rng.normal(size=(n,m))

def sec(x,y,h):
    x,y = np.broadcast_arrays(x,y)
    r = np.log(x/y)
    a = np.full(x.shape,h,dtype=float)
    np.divide(np.expm1(h*r),np.expm1(r),out=a,where=(r!=0))
    return y**(h-1)*a

def odds(x,h):
    d = sec(x,1.,h)
    return (1/(x*d), x**h/d)

def modes(dims,theta,edge,paired=False):
    n = sum(dims)
    ids = np.repeat(np.arange(len(dims)),dims)
    h = np.tile(np.array(theta)[ids],2)
    z = np.tile(rng.uniform(.15,.92,n),2)
    pp = np.repeat([1.,0.],n)
    ids = np.tile(ids,2)
    ix = [np.flatnonzero(ids==i) for i in range(len(dims))]
    U = np.kron(np.array([[1,1j],[1,-1j]])/np.sqrt(2),eye(n))
    v = rng.normal(size=(2*n,2*n))
    v = (v+v.T)*(ids[:,None]!=ids[None,:])
    delta = herm(U @ v @ adj(U))
    if paired:
        assert dims == [1,1] and theta == [1.,1.]
        z[:] = .55
        delta = np.fliplr(eye(4))
    diag = 1/(1-z**(1+h))
    # Preserve the prescribed marginals and move toward a boundary
    # of physicality or of the covariance bound.
    rate = max(eig(congr(a**(-.5),b))[-1] for a,b in [
        (diag-pp,-delta),(diag-1+pp,-delta),(1/(1-z)-diag,delta)])
    H = np.diag(diag)+edge/rate*delta
    S = herm(congr(1/np.sqrt(z),eye(2*n)-np.linalg.inv(H)))
    assert eig(S)[-1]<1 and eig(S[:n,:n])[0]>0
    G = herm(np.linalg.solve(eye(2*n)-S*z,S))
    agree(eye(2*n)+congr(np.sqrt(z),G),H)
    b = (1-z**h)/(1-z**(1+h))
    W = b/(1-z)
    L = congr(1/np.sqrt(W),G)
    for ii in ix:
        agree(G[np.ix_(ii,ii)],np.diag(z[ii]**h[ii]/(1-z[ii]**(1+h[ii]))))
        L[np.ix_(ii,ii)] = 0.
    t = np.where(pp>0,1/z,z)
    oa,ob = 1/(t*sec_multi(t,h)),t**h/sec_multi(t,h)
    agree(np.diag(oa)+L,congr((z*W)**(-.5),H-np.diag(pp)))
    agree(np.diag(ob)+L,congr((z*W)**(-.5),H-np.diag(1-pp)))
    eps = (.999999* (1/edge-1))
    for test in [eye(2*n)-(1+eps)*L,np.diag(oa)+(1+eps)*L,np.diag(ob)+(1+eps)*L]:
        assert eig(test)[0]>-3e-12
    # Eliminate ell for arbitrary complex entries, then cancel the
    # whole same-party block even when the remaining blocks mix signs.
    ell = draw(2*n,4)
    r = S @ ell
    P = (ell-z[:,None]*r)/(1-z[:,None])
    agree(r,G @ ((1-z[:,None])*P))
    lhs = (r-(z**h)[:,None]*ell)/(1-z**h)[:,None]
    eta = np.sqrt(b*(1-z))
    agree(eta[:,None]*lhs,L @ (eta[:,None]*P))
    return L,t,ix,eps

def sec_multi(t,h):
    return np.expm1(h*np.log(t))/(t-1)

def matrix_power(x,t):
    d,v = np.linalg.eigh(herm(x))
    assert d.min()>0
    return (v*d**t) @ adj(v)

def tangents(dims,theta,noise,paired=False):
    n = prod(dims)
    a = draw(n,1 if noise<.5 else n)
    if paired:
        assert dims == [2,2] and theta == [1.,1.]
        a = np.array([[1.,0.,0.,1.]]).T
    sig = a @ adj(a)
    sig = (1-noise)*sig/np.trace(sig)+noise*eye(n)/n
    vec,blocks,ix,ratios,fac = [],[],[],[],[]
    for i,(d,h) in enumerate(zip(dims,theta)):
        tmp = sig.reshape(prod(dims[:i]),d,prod(dims[i+1:]),-1)
        tmp = tmp.reshape(tmp.shape[:3]*2)
        rho = np.einsum('abcadc->bd',tmp)
        blocks.append(rho)
        vals,R = np.linalg.eigh(rho)
        x = vals**(1/(1+h))
        # An orthonormal basis in the tangent norm. Choose the null
        # space of the differentiated norm for the diagonal part.
        grad = x**h / np.sqrt(sec(x,x,h))
        null = np.linalg.svd(grad[None,:],full_matrices=True)[2][1:]
        mats = [(np.diag(w/np.sqrt(sec(x,x,h))),1.) for w in null]
        for j,k in product(range(d),repeat=2):
            if j!=k:
                F = np.zeros((d,d))
                F[j,k]=1/np.sqrt(sec(x[j],x[k],h))
                mats.append((F,x[k]/x[j]))
        ix.append(np.arange(len(vec),len(vec)+len(mats)))
        for F,u in mats:
            B = R @ congr(x**(-.5),F) @ adj(R)
            agree(np.trace(rho@B),0)
            vec.append(kron([eye(prod(dims[:i])),B,eye(prod(dims[i+1:]))]))
            ratios.append(u)
            fac.append(h)
    def forms(sig):
        rt = matrix_power(sig,.5)
        X = (np.array(vec)@rt).reshape(len(vec),-1)
        Y = (rt@np.array(vec)).reshape(len(vec),-1)
        return X.conj()@X.T,Y.conj()@Y.T
    first,second = forms(sig)
    u = np.array(ratios)
    oa,ob = np.array([odds(x,h) for x,h in zip(u,fac)]).T
    T = herm(first-np.diag(ob))
    agree(T,second-np.diag(oa))
    for ii in ix:
        agree(T[np.ix_(ii,ii)],0.)
        T[np.ix_(ii,ii)] = 0.
    # Mixing in the product of the same marginals preserves the
    # diagonal forms and scales the off-diagonal Hessian exactly.
    a = min(1.,.999999/max(1e-12,eig(T)[-1]))
    T *= a
    c,d = forms(a*sig+(1-a)*kron(blocks))
    agree(c,T+np.diag(ob))
    agree(d,T+np.diag(oa))
    assert eig(c)[0]>-1e-10 and eig(d)[0]>-1e-10 and eig(T)[-1]<1
    return T,u,ix

def comparison(L,t,ix,eps,T,u,jx,theta):
    G = np.block([[np.kron(L[np.ix_(a,b)],T[np.ix_(x,y)]) for b,y in zip(ix,jx)]
                  for a,x in zip(ix,jx)])
    qs = []
    for a,x,h in zip(ix,jx,theta):
        i = 1/t[a,None]
        j = u[None,x]
        qs.extend((sec(j,1.,h)*sec(i,1.,h)/sec(j,i,h)).ravel())
    q = np.array(qs)
    assert min(q)>0
    top = eig(herm(congr(q**.5,G)))[-1]
    assert (1+eps)*top<=1+1e-9
    return top

def run():
    cases = 0
    top = 0
    for dims,ds,theta in [
        ([1,1],[2,3],[.3,.7]),
        ([2,2],[3,3],[.5,2.]),
        ([1,2],[2,3],[3.,.25]),
        ([1,2,1],[2,2,3],[1.,1.,1.]),
        ([2,1,2],[2,2,2],[.25,4.,.18]),
        ([1,1,1,1],[2,2,2,2],[.7,.6,.8,1.2])]:
        for noise in [.9,.16,.005]:
            for edge in [.5,.95,.999999]:
                for _ in range(4):
                    M = modes(dims,theta,edge)
                    T = tangents(ds,theta,noise)
                    top = max(top,comparison(*M,*T,theta))
                    cases += 1
    print("Coupled Gram tests:",cases,"largest eigenvalue:",round(top,8))
    # Near saturation, anomalous correlations of the two modes are
    # paired with an entangled state of two auxiliary qubits.
    for k in (2,4,6):
        p = 10.**(-k)
        h = [1.,1.]
        M = modes([1,1],h,1-p,True)
        T = tangents([2,2],h,p,True)
        mx = comparison(*M,*T,h)
        agree(mx,(1-p)**2)
        print("Paired boundary test:",p,"largest eigenvalue:",round(mx,12))

if __name__=="__main__":
    run()
