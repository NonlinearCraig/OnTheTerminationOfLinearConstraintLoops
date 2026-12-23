#!/usr/bin/env python3
"""Exact finite checks for the accompanying manuscript. Python 3.10+."""
from fractions import Fraction as F
from itertools import product
import json

def test_r():
    checks=0
    chain_count=0
    totals=0
    for M in range(1,129):
        for g in (1,2):
            # g=1 is the displacement chain, g=2 the original path.
            N=g*M+1
            x,y=M,1
            for k in range(N):
                assert y>=1 and 0<=x<=M*y
                assert F(x,y)==M-F(k,g)
                x,y=g*x-y,g*y
            assert x<0
            chain_count+=1
            dxprev=dyprev=0
            for i in range(N+1):
                # Multiply all polynomial coefficients by g^N.
                lo=int(i==N)
                up=(i==0)*g**N
                floor=(i==0)*g**(N-1)
                dx=-g**(N-i-1) if i<N else 0
                dy=(N-1-i)*g**(N-i-2) if i<N-1 else 0
                assert min(lo,up,floor,-dx,dy)>=0
                assert lo-up+dxprev-g*dx==0
                assert M*up+floor+dx+dyprev-g*dy==0
                dxprev,dyprev=dx,dy
                checks+=1
            assert dxprev==dyprev==0
        for y in (1,2,3):
            for x in range(M*y+1):
                # Explicit first phase and its delta; lower phases are easier.
                j=max(1,M+1-((M+1)*x//(M*y)))
                f=(M+1)*x-M*(M+1-j)*y
                fx=(M+1)*(2*x-y)-M*(M+1-j)*(2*y)
                assert 1<=j<=M+1 and 0<=f<=M*y and f-fx>=1
                assert j==1 or f-M*y<0
                totals+=1
    # Degree elevation of (2t-1)^2 + 2^(-k), computed in the power basis.
    elevated=0
    for k in range(1,9):
        eps=F(1,2**k)
        for d in range(2,2**k+2):
            beta=[1+eps-4*F(i,d)+4*F(i*(i-1),d*(d-1)) for i in range(d+1)]
            assert min(beta)==eps-F(1,d if d%2 else d-1)
            assert (min(beta)>=0)==(d>=2**k+1)
            elevated+=len(beta)
    # Endpoints of the linear relaxation for each product u_i*u_j.
    pairs=0
    for i,j in product(range(65),repeat=2):
        a,b=F(i,64),F(j,64)
        for v in (max(0,a+b-1),min(a,b)):
            assert abs(v-a*b)<=a*(1-a)
            pairs+=1
    return dict(depth_and_path_cases=chain_count,dual_coefficient_checks=checks,
                first_phase_samples=totals,bernstein_coefficients=elevated,product_bounds=pairs)


def paired_examples():
    """Evaluate exact source guards, displacements and timer endpoints."""
    field_cases=integer_cases=timer_cases=0
    for t in range(1,65):
        for d in range(1,t+1):
            b=F(2*(t-d)+1,2)
            a=1+F(d-1)/b
            for depth,g,steps in [(False,a,t),(True,a-1,d)]:
                x,y=b,F(1)
                def guard(x,y):
                    return (y>=int(not depth)) and 0<=x<=b*y
                for _ in range(steps):
                    assert guard(x,y)
                    x,y=g*x-y,g*y
                assert not guard(x,y)
            field_cases+=1
        K=t+1
        for s in range(65):
            width=(t-1)*K*s
            delta=K*s-1
            count=width//abs(delta)+1
            assert count==(t if s else 1)
            timer_cases+=1
        for d in range(2,65):
            M=d-2
            x,y,s,u=t,1,t*2**t,0
            for _ in range(t):
                assert y>=1 and 0<=x<=M*y+K*s and 0<=u<=(t-1)*K*s
                x,y,u=2*x-y,2*y,u+K*s-1
            assert u>(t-1)*K*s
            # The real first edge and the exact homogeneous chain.
            x,y,s,u=M+1,1,F(1,K),0
            assert 0<=x<=M*y+K*s and 0<=u<=(t-1)*K*s
            x,y,s,u=x-y,y,0,K*s-1
            for _ in range(d-1):
                assert y>=0 and 0<=x<=M*y+K*s and 0<=u<=(t-1)*K*s
                x,y,s,u=x-y,y,0,K*s
            assert x<0
            integer_cases+=1
    return dict(field_pairs=field_cases,timer_samples=timer_cases,
                four_variable_pairs=integer_cases)

def add(a,b):
    return tuple(x+y for x,y in zip(a,b))

def mul(c,a):
    return tuple(c*x for x in a)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def sum_max(A,B):
    return {add(a,b) for a in A for b in B}

def lifted_map(components):
    # Each (P,Q) denotes max(P)-max(Q) in 3 homogeneous coordinates.
    qsum={(0,0,0)}
    for p,q in components:
        qsum=sum_max(qsum,q)
    families=[qsum]
    for i,(p,q) in enumerate(components):
        a=p
        for j,(_,other) in enumerate(components):
            if i!=j: a=sum_max(a,other)
        families.append(a)
    raw=[[(-sum(a),*a) for a in A] for A in families]
    offset=tuple(max(0,max(-a[i] for A in raw for a in A)) for i in range(4))
    lifted=[[add(a,offset) for a in A] for A in raw]
    C=max(1,max(sum(a) for A in lifted for a in A))
    rows=[[mul(F(1)/C,a) for a in A] for A in lifted]
    assert all(min(a)>=0 and sum(a)<=1 for A in rows for a in A)
    return rows,C

def tape_example():
    # A test machine always moves right. Digits 1 and 2 have base 4.
    # With homogeneous variables l,r,s and U=12r-5s the top digit is
    # s+max(0,U)-max(0,U-s) on every nonempty valid right stack at s=1.
    zero=(0,0,0)
    l,r,s=(1,0,0),(0,1,0),(0,0,1)
    U=add(mul(12,r),mul(-5,s))
    A={zero,U}
    B={zero,add(U,mul(-1,s))}
    p1={mul(F(1,4),z) for z in sum_max({add(l,s)},A)}
    q1={mul(F(1,4),z) for z in B}
    p2=sum_max({add(mul(4,r),mul(-1,s))},B)
    rows,C=lifted_map([(p1,q1),(p2,A),({s},{zero})])
    words=steps=0
    def code(xs):
        return sum((F(d,4**i) for i,d in enumerate(xs,1)),F(0))
    for length in range(1,9):
        for word in product((1,2),repeat=length):
            words+=1
            y=(0,0,code(word),1)
            scale=F(1)
            for j,d in enumerate(word):
                tau=F(11,24)
                assert (y[2]>(1-tau)*y[0]+tau*y[3])==(d==2)
                y=tuple(max(dot(a,y) for a in A) for A in rows)
                scale*=C
                actual=tuple(scale*(a-y[0]) for a in y[1:])
                assert actual==(code(reversed(word[:j+1])),code(word[j+1:]),1)
                assert 0<=min(y)<=max(y)<=1
                steps+=1
    return dict(stack_words=words,lifted_steps=steps)

def drift_example():
    checks=0
    for p in product((F(j,4) for j in range(5)),repeat=4):
        w=[8**i for i in range(1,5)]
        z=dot(w,p)
        bound=F(5,7)*sum(a*a*v*(1-v) for a,v in zip(w,p))
        for endpoint in ("lower","upper"):
            q2=sum(a*a*v for a,v in zip(w,p))
            for i in range(4):
                for j in range(i):
                    t=max(0,p[i]+p[j]-1) if endpoint=="lower" else min(p[i],p[j])
                    q2+=2*w[i]*w[j]*t
            new=(z+q2)/(1+z)
            assert (1+z)*(new-z)>=bound
            assert (new==z)==all(x in (0,1) for x in p)
            checks+=1
    return dict(normalized_drift_checks=checks)

def periodic_guards():
    """Test rotating guard bits against direct 3-CNF evaluation."""
    from random import Random
    from math import prod
    rng=Random(8827)
    cases=matching_times=0
    for n in range(1,5):
        primes=[2,3,5,7][:n]
        N=prod(primes)
        for instance in range(16):
            clauses=[[(rng.randrange(n),rng.randrange(2)) for _ in range(3)]
                     for j in range(1+instance)]
            def true(bits):
                return all(any(bits[i]==v for i,v in clause) for clause in clauses)
            wanted={x for x in product((0,1),repeat=n) if true(x)}
            cycles=[[int(j>=2) for j in range(p)] for p in primes]
            for clause in clauses:
                indices={i for i,v in clause}
                length=prod(primes[i] for i in indices)
                cycles.append([int(all(j%primes[i] in (0,1) and j%primes[i]!=v
                                       for i,v in clause)) for j in range(length)])
            observed=[]
            for k in range(N):
                if not any(block[0] for block in cycles):
                    observed.append(tuple(k%p for p in primes))
                cycles=[block[1:]+block[:1] for block in cycles]
            assert len(wanted)==len(observed) and wanted==set(observed)
            cases+=1
            matching_times+=len(observed)
    return dict(periodic_formulas=cases,matching_times=matching_times)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    results={**test_r(),**paired_examples(),**tape_example(),**drift_example(),
             **periodic_guards()}
    print(json.dumps(results,indent=2))
