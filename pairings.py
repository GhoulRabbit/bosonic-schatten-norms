"""Independent finite matrix checks of the two Choi pairings and of
the signed ladder identities. Requires NumPy, run without -O.
"""
from itertools import product
from math import factorial
import numpy as np

rng = np.random.default_rng(762304)

def adj(A):
    return A.conj().T

def rand(n,m):
    return rng.standard_normal((n,m))+1j*rng.standard_normal((n,m))

def pos(n):
    a = rand(n,n)
    b = a @ adj(a)
    return b/np.trace(b)

def cp(K,X):
    return sum(A @ X @ adj(A) for A in K)

def ops(m,n):
    return [rand(m,n)/np.sqrt(3*m) for _ in range(3)]

def proj(v):
    return np.outer(v,v.conj())

def compare(x,y):
    np.testing.assert_allclose(x,y,rtol=5e-11,atol=5e-11)

def reorder(A,B,i,j,k,l):
    return np.kron(A,B).reshape((i,j,k,l)*2).transpose(0,2,1,3,4,6,5,7).reshape((i*j*k*l,)*2)

def pairings():
    # Phi maps x to y, Omega maps c to d, each with several Kraus operators.
    x,y,c,d = (int(k) for k in rng.integers(2,5,4))
    P,O = ops(y,x),ops(d,c)
    h = rng.uniform(.08,.99)
    H = np.diag(h**(np.arange(x)/2))
    J = sum(proj((K @ H).T) for K in P)
    D = sum(proj(K.T) for K in O)
    V = reorder(J,D,x,y,c,d)
    A,B = rand(x*c,x*c),rand(y*d,y*d)
    Q = [np.kron(M @ H,N) for M in P for N in O]
    compare(np.trace(V @ np.kron(A.T,B)),np.trace(B @ cp(Q,A)))

    # Use a complex square root with no privileged real eigenbasis.
    R = pos(x)
    R /= np.linalg.norm(R)
    K = sum(proj(A @ R) for A in P)
    E = sum(proj(adj(A)) for A in O)
    W = reorder(K,E,y,x,c,d)
    B,F = rand(y*c,y*c),rand(x*d,x*d)
    factors = [np.kron(R @ adj(M),N) for M in P for N in O]
    t = np.trace(F @ cp(factors,B))
    compare(np.trace(W @ np.kron(B,F.T)),t)
    # Both slots are joint. Omitting the second full transpose
    # should fail on these generic complex inputs.
    assert abs(np.trace(W @ np.kron(B,F))-t) > 1e-7

def fock_matrix(S,n):
    # Coefficients of exp(v* S v / 2), built by multiplying the
    # truncated exponential series of each quadratic monomial.
    # The independent variables here are bar z_1,bar z_2,z_1,z_2.
    H = S[:,[2,3,0,1]]
    compare(H,H.T)
    series = {(0,0,0,0):1.}
    for i in range(4):
        for j in range(i,4):
            lam = H[i,j]/(2 if i==j else 1)
            nxt = {}
            for v,a in series.items():
                u = list(v)
                for m in range(n):
                    if max(u)>=n:
                        break
                    key = tuple(u)
                    nxt[key] = nxt.get(key,0j)+a*lam**m/factorial(m)
                    u[i]+=1
                    u[j]+=1
            series = nxt
    J = np.zeros((n,n,n,n),dtype=complex)
    for v,a in series.items():
        J[v] = a*np.sqrt(np.prod([factorial(k) for k in v]))
    J = J.reshape((n*n,n*n))
    compare(J,adj(J))
    assert np.linalg.eigvalsh(J)[0]>-1.e-10
    return J

def ladder():
    # A passive complex mixer after distinct thermal states and squeezes.
    u = np.linalg.qr(rand(2,2))[0]
    O = np.block([[u.real,-u.imag],[u.imag,u.real]])
    v = rng.uniform(.55,2.55,2)
    s = np.exp(rng.uniform(-1.,1.,2))
    V = (O * np.r_[v*s,v/s]) @ O.T
    U = np.kron(np.array([[1,1j],[1,-1j]])/np.sqrt(2),np.eye(2))
    S = np.eye(4)-np.linalg.inv(U @ (V+.5*np.eye(4)) @ adj(U))
    assert min(np.linalg.norm(S[:2,2:]),abs(S[0,1])) > 1e-10
    n = 5
    J = fock_matrix(S,n)
    d,e = 2,3
    W = reorder(J,pos(d*e),n,n,d,e)
    a = np.diag(np.sqrt(np.arange(1,n)),1)
    def test(r):
        A = np.zeros((n*r,n*r),complex)
        # Empty top row and column prevent an artificial boundary term.
        A[:-r,:-r] = rand((n-1)*r,(n-1)*r)
        return A
    tests = [test(d),test(e)]
    ell,r = np.zeros(4,complex),np.zeros(4,complex)
    for i,t in enumerate([d,e]):
        D,B = np.kron(a,np.eye(t)),tests[i]
        def value(C):
            args = list(tests)
            args[i] = C
            return np.trace(W @ np.kron(*args))
        ell[i],ell[2+i] = value(D@B),value(B@adj(D))
        r[i],r[2+i] = value(B@D),value(adj(D)@B)
    compare(r,S@ell)

if __name__=="__main__":
    for _ in range(48):
        pairings()
    for _ in range(24):
        ladder()
    print("48 regularized Choi, 48 weighted adjoint, 24 two-mode ladder tests")
