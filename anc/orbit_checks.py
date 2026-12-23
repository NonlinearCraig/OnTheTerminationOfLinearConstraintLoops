"""Check both reductions between affine comparisons and finite Markov orbits."""
from fractions import Fraction as F
from random import Random
import json
from solver_checks import Model, dot, plus, times
from extensions import matvec, original, bounds, sub, vec


def transpose(A):
    return [list(x) for x in zip(*A)]


def interleaving(a,u,guard,k):
    # One-dimensional integral affine loop. The extra column homogenizes it.
    M=[[a,u],[0,1]]
    W=[[g,-b] for g,b in guard]
    B=max([2]+[sum(map(abs,r)) for r in M+W])
    J=4*B**4
    m=len(W)
    size=2*m+2
    blocks=m+2
    n=size*blocks
    N=(k+1)*blocks-1
    S=[[F(0)]*n for _ in range(n)]
    for i in range(n-size): S[i+size][i]=F(1)
    for i in range(m):
        for l in range(2):
            for t in range(2):
                S[2*i+l][n-size+2*i+t]=F(M[t][l])
    S[size-2][n-2]=F(1)
    S[size-1][n-1]=F(1,J)
    v=list(map(F,sum(W,[])+[1,1]))+[F(0)]*(n-size)
    O=[[F(0)]*n for _ in range(3)]
    for i in range(m):
        O[0][i*size+2*i]=O[1][i*size+2*i+1]=F(1)
    for i in range(m+1): O[2][i*size+size-2]=F(1)
    O[1][n-1]=F(1)
    O[2][n-2]=F(-1)
    A=[row+[F(0)]*3 for row in S+[matvec(transpose(S),row) for row in O]]
    w=v+matvec(O,v)
    r=len(w)
    d=2*r
    alpha=F(1,2*d)/(1+max(abs(x) for row in A for x in row))
    beta=F(1,2*d)/(1+max(map(abs,w)))
    P=[[F(1,d)+(1 if (i<r)==(j<r) else -1)*alpha*A[i%r][j%r]
        for j in range(d)] for i in range(d)]
    p=[F(1,d)+beta*x for x in w+[-x for x in w]]
    assert min(p)>0 and sum(p)==1
    assert all(sum(row)==1 for row in P+transpose(P))
    assert all(F(1,2*d)<=x<=F(3,2*d) for row in P for x in row)
    pairs=[(i,i+r) for i in range(r-3,r)]
    # Compute actual probabilities by dense products. Check each paired observation.
    pt=p[:]
    obs=[]
    current=W
    for j in range(k+1):
        for target in [v+[1] for v in current]+[[0,0,1],[0,F(1,J**j),-1]]:
            y=[pt[i]-pt[l] for i,l in pairs]
            assert y==[2*beta*(2*alpha)**len(obs)*z for z in target]
            obs.append(y)
            pt=matvec(P,pt)
        current=[matvec(transpose(M),v) for v in current]
    assert len(obs)==N+1
    return obs


def intersects(obs):
    m=Model()
    weights=vec(m,"a",len(obs),0)
    m.eq(plus(*weights),1)
    for row in transpose(obs):
        m.eq(dot(row,weights),0)
    return m.sat()


def separator_loop(P,p,pairs,N):
    # The unknown x is constant. Include the relaxed initialization at every step.
    m=Model()
    x=vec(m,"x",len(pairs))
    s=m.var("s",1)
    t=m.var("t")
    y=vec(m,"y",len(p))
    H=[[int(i==l)-int(i==r) for i in range(len(p))] for l,r in pairs]
    for j in range(N+1):
        m.le(0,t)
        m.le(t,times(N,s))
        for row,b in zip(transpose(H),y):
            bounds(m,b,dot(row,x),t)
        m.le(1,dot(p,y))
        z=vec(m,f"z{j}",len(p))
        for row,b in zip(transpose(P),z): m.eq(b,dot(row,y))
        y,t=z,plus(t,s)
    return m.sat()


def checks():
    out={"forward_hits":0,"forward_misses":0,"reverse_hits":0,
         "reverse_misses":0,"dense_orbit_terms":0}
    for a,u,guard,k in [(1,1,[(1,0),(-1,-1)],2),(1,1,[(1,0),(-1,-4)],2),
                        (0,0,[(1,1)],1),(-1,1,[(1,0)],3),
                        (2,1,[(1,2),(-1,-1)],1),(-2,-1,[(1,0),(-1,-2)],2),
                        (1,0,[(0,0)],2),(2,1,[(0,1)],1)]:
        G=[[g] for g,b in guard]
        b=[x for g,x in guard]
        expect=not original([[a]],[u],G,b,k,False)
        obs=interleaving(a,u,guard,k)
        assert intersects(obs)==expect
        out["forward_hits" if expect else "forward_misses"]+=1
        out["dense_orbit_terms"]+=len(obs)
    rng=Random(881)
    for case in range(16):
        n=4
        perm=list(range(n))
        if case%2: rng.shuffle(perm)
        P=[[F(1,8)+(F(1,2) if j==perm[i] else 0) for j in range(n)] for i in range(n)]
        v=[rng.randrange(1,9) for _ in range(n)] if case%5 else [1]*4
        p=[F(t,sum(v)) for t in v]
        pairs=[(0,1),(2,3)] if case%3 else [(0,3)]
        N=1+case%5
        obs=[]
        y=p[:]
        for j in range(N+1):
            obs.append([y[l]-y[r] for l,r in pairs])
            y=matvec(P,y)
        expect=intersects(obs)
        assert separator_loop(P,p,pairs,N)!=expect
        out["reverse_hits" if expect else "reverse_misses"]+=1
    assert min(out.values())>0
    return out


if __name__=="__main__":
    if not __debug__: raise RuntimeError("Assertions must be enabled.")
    print(json.dumps(checks(),indent=2))
