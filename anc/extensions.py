"""Exact finite checks for the affine thresholds and prescribed starts.
Dependencies and solver interface are shared with solver_checks.py.
Run with Python 3.10+ and assertions enabled.
"""
from fractions import Fraction as F
from itertools import permutations
from math import factorial, isqrt
from random import Random
import json
from solver_checks import Model, plus, times, dot, literal


def sub(a, b):
    return f"(- {a} {b})"


def bounds(model, a, b, slack):
    model.le(a, plus(b, slack))
    model.le(b, plus(a, slack))


def vec(model, name, size, lo=None, hi=None):
    return [model.var(f"{name}_{i}", lo, hi) for i in range(size)]


def step(m, v, w, A, b, flag="1"):
    for row, c, z in zip(A, b, w):
        m.eq(z, plus(dot(row, v), times(c, flag)))


def guard(m, x, G, b, flag="1"):
    for row, c in zip(G, b):
        m.le(times(c, flag), dot(row, x))


def original(A, u, G, b, k, depth):
    # Full expanded relation on x_0 through x_{k+1} or x,y_0,...,y_k.
    m = Model()
    x = vec(m, "x", len(u))
    for t in range(k+1):
        w = vec(m, f"w{t}", len(u))
        flag = "0" if depth and t else "1"
        guard(m, x, G, b, flag)
        if depth:
            for i, row in enumerate(A):
                m.eq(plus(x[i], w[i]), plus(dot(row,x), times(u[i], flag)))
        else:
            step(m, x, w, A, u)
        x = w
    return m.sat()


def depth_clock(A, u, G, b, k, length):
    m = Model()
    y = vec(m, "y", len(u))
    a = m.var("a")
    t = m.var("t")
    for j in range(length):
        m.le(0, t)
        m.le(t, k)
        bounds(m, a, "1", t)
        guard(m, y, G, b, a)
        w = vec(m, f"z{j}", len(u))
        for i,row in enumerate(A):
            m.eq(w[i], sub(plus(dot(row, y), times(u[i], a)), y[i]))
        y, a, t = w, "0", plus(t, "1")
    return m.sat()


def bounded_clock(A, u, G, b, k, length):
    # The generated inputs below have denominator dividing 2.
    n = len(u)
    M = [list(row)+[a] for row,a in zip(A,u)] + [[0]*n+[1]]
    W = [list(row)+[-c] for row,c in zip(G,b)]
    B = max([2]+[int(2*sum(map(abs, r))) for r in M+W])
    J = factorial(n)*B**(2*n)
    N = [[F(x,B) for x in r] for r in M]
    P = [[max(0,c) for c in r] for r in N]
    Q = [[max(0,-c) for c in r] for r in N]
    K = [p+q for p,q in zip(P,Q)] + [q+p for p,q in zip(P,Q)]
    assert all(min(row)>=0 and sum(row)<=1 for row in K)
    m = Model()
    a = m.var("a",0,1)
    t = m.var("t")
    d = m.var("d")
    z = vec(m, "z", 2*(n+1))
    for j in range(length):
        for x in z+[d]:
            m.le(0,x)
            m.le(x,1)
        m.le(0,t)
        m.le(t,k)
        m.le("1", plus(d,t))
        m.le(plus(d,t), plus(a,k))
        y = [sub(s,r) for s,r in zip(z,z[n+1:])]
        bounds(m,y[-1],a,t)
        guard(m,y,W,[0]*len(W))
        w = vec(m, f"w{j}", len(z))
        step(m,z,w,K,[0]*len(z))
        z, t, d = w, plus(t,1), times(F(1,J),d)
    return m.sat()


def affine_tests():
    rng = Random(211)
    out = {"loops":0,"runtime_infeasible":0,"depth_infeasible":0,"clock_queries":0}
    for case in range(32):
        n=2
        k=1+case%4
        def a(): return F(rng.randint(-4,4),2)
        A = [[a(),a()],[a(),a()]]
        u = [a(),a()]
        G = [[1,0],[-1,0],[0,1],[0,-1],[a(),a()]]
        b = [-2,-2,-2,-2,a()]
        if case%3 == 0:
            G,b = G[2:],b[2:]
        if case%8 == 1:
            b[0:2]=[3,3]
        if case%8 == 2:
            A,u = [[1,0],[0,1]],[0,0]
            b=[-2]*len(G)
        out["loops"]+=1
        for depth, check, key in [(True,depth_clock,"depth"),(False,bounded_clock,"runtime")]:
            full = original(A,u,G,b,k,depth)
            out[key+"_infeasible"]+=int(not full)
            for length in (k,k+1,k+2):
                got=check(A,u,G,b,k,length)
                assert got==(length<=k+int(full)), (case,key,full,length)
                out["clock_queries"]+=1
    assert all(0<out[k]<out["loops"] for k in ("depth_infeasible","runtime_infeasible"))
    return out


def matvec(A,v):
    return [sum(a*x for a,x in zip(row,v)) for row in A]


def bilinear(entry):
    a,M,e,b=entry
    v=list(b)
    for _ in range(e):
        v=matvec(M,v)
    return sum(x*y for x,y in zip(a,v))


def det_direct(U):
    total=0
    for perm in permutations(range(len(U))):
        t=1
        for i,j in enumerate(perm):
            t*=U[i][j]*(-1)**sum(k>j for k in perm[:i])
        total+=t
    return total


def pinned_det(U,positive,length):
    # Compile the trace equations to static unknowns and dynamic power blocks.
    n=len(U)
    k=max(1,max(entry[2] for row in U for entry in row))
    m=Model()
    h=m.var("h",1)
    p,q=m.var("p"),m.var("q")
    at=[]
    for j in range(length):
        m.le(0,p)
        m.le(p,times(k,h))
        m.le(0,q)
        m.le(q,times(k,p))
        at.append((p,q))
        p,q=plus(p,h),plus(q,times(2,p),h)
    def slack(e,j):
        p,q=at[j]
        return plus(q,times(-2*e,p),times(e*e,h))
    def pin(a,b):
        for j in range(length): bounds(m,a,b,slack(0,j))
    products=0
    def mult(entry,x):
        nonlocal products
        products+=1
        name=f"p{products}x"
        a,M,e,b=entry
        v=m.var(name+"v")
        y=vec(m,name+"0",len(b))
        for t,bi in zip(y,b): pin(t,times(bi,x))
        for j in range(length):
            bounds(m,v,dot(a,y),slack(e,j))
            yy=vec(m,name+str(j+1),len(b))
            step(m,y,yy,M,[0]*len(b))
            y=yy
        return v
    z=vec(m,"z",n+1)
    pin(z[0],"1")
    for i in range(1,n+1):
        terms=[]
        for j in range(1,i+1):
            Z=[[z[i-j] if a==b else "0" for b in range(n)] for a in range(n)]
            for s in range(1,j+1):
                ZZ=[vec(m,f"Z{i}_{j}_{s}_{a}",n) for a in range(n)]
                for a in range(n):
                    for b in range(n):
                        pin(ZZ[a][b],plus(*(mult(U[a][d],Z[d][b])
                                           for d in range(n) if Z[d][b]!="0")))
                Z=ZZ
            terms.append(times((-1)**(j-1)*factorial(i-1)//factorial(i-j),
                               plus(*(Z[d][d] for d in range(n)))))
        pin(z[i],plus(*terms))
    for j in range(length):
        if positive: m.le("1",plus(z[-1],slack(0,j)))
        else: m.le(z[-1],slack(0,j))
    return m.sat()


def determinant_tests():
    rng=Random(911)
    out={"positive":0,"zero":0,"negative":0,"pinned_queries":0}
    for case in range(15):
        n=1+(case%3)
        def ent():
            def r(): return [rng.randint(-2,2) for _ in range(2)]
            return r(),[r(),r()],rng.randrange(4),r()
        U=[[ent() for _ in range(n)] for _ in range(n)]
        if case in [4,8,10]: U[-1]=list(U[0])
        if case==0: U[0][0]=([1,0],[[2,0],[0,-1]],0,[2,3])
        k=max(1,max(entry[2] for row in U for entry in row))
        det=det_direct([[bilinear(x) for x in row] for row in U])
        out["zero" if det==0 else "positive" if det>0 else "negative"]+=1
        for pol in (True,False):
            for length in (k,k+1):
                got=pinned_det(U,pol,length)
                assert got==(length==k or pol==(det>0)),(case,pol,k,det)
                out["pinned_queries"]+=1
    assert min(out.values())>0
    return out


def pair_power(a,b,e):
    # (b+sqrt(a))**e = Q + P sqrt(a). D**e e_2 = (aP,Q).
    def mul(v,w):
        x,y=v
        p,q=w
        return x*q+y*p, y*q+a*x*p
    z,v=(0,1),(1,b)
    while e:
        if e%2: z=mul(z,v)
        e//=2
        v=mul(v,v)
    return a*z[0],z[1]


def root_sign(xs):
    # Simplify square parts, then bound the remaining sum by rational intervals.
    coeffs={}
    for x in xs:
        a=abs(x)
        d=max(t for t in range(1,isqrt(a)+1) if a%(t*t)==0)
        c=a//(d*d)
        coeffs[c]=coeffs.get(c,0)+(d if x>0 else -d)
    if not any(coeffs.values()): return 0
    v=sum(n*isqrt(c<<160) for c,n in coeffs.items())
    assert abs(v)>sum(map(abs,coeffs.values()))
    return 1 if v>0 else -1


def lower_sum(xs,k):
    b=2+max(map(abs,xs))
    z=F(0)
    for x in xs:
        a=abs(x)
        p,q=pair_power(a,b,k)
        assert 0<p*p<a*q*q and a*q<=b*p
        z+=F(p,q) if x>0 else -F(a*q,p)
    return z


def root_loop(xs,k,complement,length):
    m=Model()
    b=2+max(map(abs,xs))
    t=m.var("t")
    z=vec(m,"z",len(xs),0,b)
    d=m.var("d",0,1)
    cols=[vec(m,f"v{i}",4,0,b) for i in range(len(xs))]
    for j in range(length):
        m.le(0,t)
        m.le(t,k)
        sm=dot([1 if x>0 else -1 for x in xs],z)
        if complement:
            m.le("1",plus(t,d))
            m.le(plus(d,t),plus(sm,k))
        else:
            m.le(sm,0)
        for i,x in enumerate(xs):
            a=abs(x)
            v=cols[i]
            for c,src in zip(v,["0","1","0",z[i]]):
                bounds(m,c,src,times(b,t))
            slack=times(b*b,sub(k,t))
            if x>0: bounds(m,v[3],v[0],slack)
            else: bounds(m,v[2],times(a,v[1]),slack)
            w=vec(m,f"w{j}_{i}",4,0,b)
            for r in (0,2):
                m.eq(times(b+a,w[r]),plus(times(b,v[r]),times(a,v[r+1])))
                m.eq(times(b+a,w[r+1]),plus(v[r],times(b,v[r+1])))
            cols[i]=w
        t,d=plus(t,1),times(F(1,2),d)
    return m.sat()


def root_tests():
    rng=Random(172)
    out={"positive":0,"zero":0,"negative":0,"short_clock_queries":0}
    inputs=[[2,-2],[2,2,-8],[1,1,-4],[3,-12,3],[5,-4],[1,-2]]
    inputs += [[rng.choice((-1,1))*rng.randint(1,12) for _ in range(2+j%3)]
               for j in range(30)]
    for idx,xs in enumerate(inputs):
        m=len(xs)
        b=2+max(map(abs,xs))
        k=b*((1<<m)+2)*(8*m*b-1).bit_length()
        sign=root_sign(xs)
        out["positive" if sign>0 else "negative" if sign<0 else "zero"]+=1
        value=lower_sum(xs,k)
        assert (value>0)==(sign>0)
        assert (value>=F(1,1<<k))==(sign>0)
        if idx<12:
            k=1+idx%5
            value=lower_sum(xs,k)
            for complement in (False,True):
                full=(value>=F(1,1<<k)) if complement else (value<=0)
                for length in (k,k+1):
                    assert root_loop(xs,k,complement,length)==(length==k or full)
                    out["short_clock_queries"]+=1
    return out


def signal_value(v, mu, perm, j):
    # The action in row 2 picks either column 0 or column 1.
    y=v[:]
    for _ in range(j):
        y=[max(y[0],y[1])/2 if i==2 else y[perm[i]]/2 for i in range(4)]
    return y[2]-sum(x*z for x,z in zip(y,mu))


def test_prefix(v,mu,perm,j,integer,query):
    # Actual conjunction on all 14 variables. No branch indicator is supplied.
    # The scale clears all data, q and cost denominators through edge 2j.
    m=Model(integer)
    h=m.var("h",0)
    s=m.var("s",times(2,h))
    H=2**(2*j+8) if integer else 1
    if query!="pair": m.eq(h,H)
    length=2 if query=="pair" else 2*j+1
    states=[]
    for i in range(length+1):
        x=vec(m,f"x{i}",4,0,h)
        w=vec(m,f"m{i}",4,0,h)
        m.le(plus(*w),h)
        p=m.var(f"p{i}",0,s)
        q=m.var(f"q{i}",0)
        c=m.var(f"c{i}",0)
        b=m.var(f"b{i}",0)
        if i==0: m.eq(b,0)
        bounds(m,p,"0",b)
        bounds(m,q,h,b)
        # Each reset |t - v[a]*h| <= b is scaled by its positive denominator.
        # Avoid real division in the QF_LIA queries on strict SMT-LIB parsers.
        for a,t in enumerate(x):
            u=F(v[a])
            bounds(m,times(u.denominator,t),times(u.numerator,h),times(u.denominator,b))
        for a,t in enumerate(w): bounds(m,t,h if a==2 else "0",b)
        states.append((x,w,p,q,c,b))
    for (x,w,p,q,c,b),(z,r,pp,qq,cc,bb) in zip(states,states[1:]):
        m.eq(pp,sub(s,p))
        m.eq(q,times(2,qq))
        for a,d in zip(x+w,z+r): bounds(m,a,d,p)
        # Use an equivalent integral scaling of each relaxed row.
        relax=sub(s,p)
        for i in range(4):
            for col in ([0,1] if i==2 else [perm[i]]):
                m.le(x[col],plus(times(2,z[i]),times(4,relax)))
        # Eliminate the two local weights by summing mass and bounding the
        # two destinations below by the contributions of the fixed actions.
        for dest in range(4):
            terms=[w[i] for i in (0,1,3) if perm[i]==dest]
            slack=times(3+len(terms),relax)
            m.le(plus(*terms),plus(times(2,r[dest]),slack))
            if dest>1: m.le(times(2,r[dest]),plus(*terms,slack))
        bounds(m,times(2,plus(*r)),plus(*w),times(13,relax))
        # The inputs have denominators dividing 4. Scale for QF_LIA.
        cost=plus("4",dot([int(4*t) for t in mu],x),dot([-int(4*t) for t in v],w))
        m.le(cost,times(4,sub(c,cc)))
        m.le(plus("1",h,p),plus(s,sub(c,cc)))
    if query=="pair":
        m.test("<",sub(states[0][4],states[-1][4]),2)
    else:
        drop=sub(states[-2][4],states[-1][4])
        expected=1-H*signal_value(v,mu,perm,j)
        if integer: assert expected.denominator==1
        if query=="attain":
            m.eq(drop,expected)
            if j>=1: m.eq(states[-2][-1],states[-1][-1])
        else:
            m.test("<",drop,expected)
    return m.sat()


def initial_tests():
    rng=Random(631)
    out={"field_queries":0,"integer_queries":0,"positive":0,"zero":0,"negative":0,
         "coefficient_tests":0}
    mu=[F(1,2),0,0,F(1,2)]
    for case in range(20):
        j=case%5
        v=[F(rng.randrange(5),4) for _ in range(4)]
        perm=[rng.randrange(4) for _ in range(4)]
        if case in (0,6,12): v=[F(1,2)]*4
        if case in (1,7,13): v,perm=[F(0),F(1),F(0),F(0)],[0,1,2,3]
        g=signal_value(v,mu,perm,j)
        out["positive" if g>0 else "negative" if g<0 else "zero"]+=1
        for integer in (False,True):
            for query in ("attain","improve","pair"):
                actual=test_prefix(v,mu,perm,j,integer,query)
                assert actual==(query=="attain"),(case,j,g,integer,query)
                out["integer_queries" if integer else "field_queries"]+=1
    # For the explicit map below the positive value is 2^{-j} for j>=1.
    # A coefficient 2^{J+1} suffices through J, then fails at J+1.
    v=[F(0),F(1),F(0),F(0)]
    for J in range(1,17):
        B=2**(J+1)
        for j in range(1,J+2):
            g=signal_value(v,mu,[0,1,2,3],j)
            assert g==F(1,2**j)
            assert (F(B,2**(2*j+1))>=g)==(j<=J)
            out["coefficient_tests"]+=1
    assert min(out.values())>0
    return out


if __name__=="__main__":
    if not __debug__: raise RuntimeError("Assertions must be enabled.")
    output={"affine":affine_tests(), "determinants":determinant_tests(),
            "radicals":root_tests(), "initial":initial_tests()}
    print(json.dumps(output,indent=2))
