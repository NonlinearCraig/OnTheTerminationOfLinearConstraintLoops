"""Exact finite sanity checks only. No numerical LP or proof claims."""
from itertools import product, combinations_with_replacement
from fractions import Fraction
from math import prod

def rot(x,j):
    j %= len(x)
    return x[-j:]+x[:-j]

def X(z):
    return (z[0],)+tuple(2*v for v in z[1:])

def Z(x):
    return (x[0],)+tuple(Fraction(v,2) for v in x[1:])

def rotation_obstruction():
    num=0
    for p in [3,5,7]:
        for w in product(range(-2,3) if p<7 else range(-1,2),repeat=p):
            d=[a-b for a,b in zip(rot(w,1),w)]
            if not any(d):
                assert len(set(w))==1
                continue
            q=min(abs(v)&-abs(v) for v in d if v)
            hits=0
            for j in range(p):
                u,v=X(rot(w,j)),X(rot(w,j+1))
                delta=[b-a for a,b in zip(u,v)]
                if any(t%(2*q) for t in delta):continue
                bad=[a+t//(2*q) for a,t in zip(u,delta)]
                z=Z(bad)
                assert any(rot(z,i)[0].denominator>1 for i in range(p))
                hits+=1
            assert hits
            num+=1
    return num

def gate():
    num=0
    for a,b in product(range(6),repeat=2):
        O,I,J,Z=a,b,0,-a*b
        L=a*(1+2*b)+b
        D=L
        for j in range(a):
            O-=1
            D-=1
            for k in range(b+1):
                assert (O,I,J,Z,D)==(a-j-1,b-k,k,-a*b+b*j+k,L-(1+2*b)*j-1-k)
                if k<b:
                    I,J,Z,D=I-1,J+1,Z+1,D-1
            assert I==0
            for k in range(b+1):
                assert (O,I,J,Z,D)==(a-j-1,k,b-k,-a*b+b*(j+1),L-(1+2*b)*j-1-b-k)
                if k<b:
                    I,J,D=I+1,J-1,D-1
            assert J==0
        assert (O,I,J,Z,D)==(0,b,0,0,b)
        num+=1
    return num

def chains():
    # Compute Q_j(S) Q_i(S) s(0) from the original triangular sequence;
    # allow arbitrary lower coefficients by testing individual basis vectors.
    num=0
    for L in range(1,9):
        for tail in combinations_with_replacement((1,2,3,7),L-1):
            r=(1,)+tail
            for h in range(L):
                f=r.index(r[h])
                for j in range(h+1):
                    d=h-max(0,j-f)
                    # s has coefficient 1 at h, so Q_j Q_d s(0) should
                    # depend only on that coefficient.
                    row=[1]+[0]*h
                    for a in r[:j]+r[:d]:
                        row=[(r[t]-a)*row[t]+(row[t-1] if t else 0) for t in range(h+1)]
                    assert row==[0]*h+[prod(r[h]-a for a in r[:min(j,f)])]
                    if d+1<L:
                        a=r[d]
                        assert not any((r[t]-a)*row[t]+(row[t-1] if t else 0) for t in range(h+1))
                    num+=1
    return num

if __name__=="__main__":
    print("PASS: nonconstant blocks",rotation_obstruction(),"multiplication gates",gate(),"Newton leading terms",chains())
