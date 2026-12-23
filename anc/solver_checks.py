"""Independent finite checks by exact SMT. Requires z3-solver or libz3."""
from ctypes import CDLL, c_void_p, c_char_p
from ctypes.util import find_library
from fractions import Fraction as F
from itertools import product
from random import Random
import json

def check(formula):
    """Run a fresh solver on a quantifier-free rational/integer linear formula."""
    try:
        import z3
    except ImportError:
        path = find_library("z3")
        if not path:
            raise RuntimeError("Install z3-solver or a system libz3.")
        lib = CDLL(path)
        for name,types,ret in [
            ("mk_config", [],c_void_p),
            ("mk_context",[c_void_p],c_void_p),
            ("del_config",[c_void_p],None),
            ("del_context",[c_void_p],None),
            ("eval_smtlib2_string",[c_void_p,c_char_p],c_char_p)]:
            fn = getattr(lib,"Z3_"+name)
            fn.argtypes,fn.restype=types,ret
        cfg=lib.Z3_mk_config()
        ctx=lib.Z3_mk_context(cfg)
        lib.Z3_del_config(cfg)
        try:
            out=lib.Z3_eval_smtlib2_string(ctx,(formula+"\n(check-sat)").encode()).decode().strip()
        finally:
            lib.Z3_del_context(ctx)
    else:
        solver=z3.Solver()
        solver.from_string(formula)
        out=str(solver.check())
    if out not in ("sat","unsat"):
        raise AssertionError(out)
    return out=="sat"

def literal(x):
    q=F(x)
    v=str(abs(q.numerator))
    if q.denominator!=1:
        v=f"(/ {v} {q.denominator})"
    return f"(- {v})" if q<0 else v

def times(c,x):
    return f"(* {literal(c)} {x})"

def plus(*xs):
    if len(xs)==0: return "0"
    if len(xs)==1: return str(xs[0])
    return "(+ "+" ".join(map(str,xs))+")"

def dot(a,x):
    return plus(*(times(c,z) for c,z in zip(a,x) if c))

class Model:
    def __init__(self,integer=False):
        self.sort="Int" if integer else "Real"
        self.rows=["(set-logic QF_LIA)" if integer else "(set-logic QF_LRA)"]
    def var(self,name,lo=None,hi=None):
        self.rows.append(f"(declare-const {name} {self.sort})")
        if lo is not None: self.le(lo,name)
        if hi is not None: self.le(name,hi)
        return name
    def test(self,rel,a,b):
        def term(x): return x if isinstance(x,str) else literal(x)
        self.rows.append(f"(assert ({rel} {term(a)} {term(b)}))")
    def eq(self,a,b): self.test("=",a,b)
    def le(self,a,b): self.test("<=",a,b)
    def sat(self): return check("\n".join(self.rows))

def flow_path(rows,v,mu,H,length,scale=False):
    # No initial or final state restriction. With scale=True this is the
    # displacement relation for the lifted ranking instance, in chain form.
    model=Model()
    h=model.var("h",1) if scale else "1"
    r=len(rows)
    states=[]
    for j in range(length+1):
        t=model.var(f"t{j}",0,times(H,h))
        x=[model.var(f"x{j}_{i}",0,h) for i in range(r)]
        m=[model.var(f"m{j}_{i}",0) for i in range(r)]
        model.le(plus(*m),h)
        for i in range(r):
            model.le(times(v[i],h),plus(t,x[i]))
            model.le(times(mu[i],h),plus(t,m[i]))
        model.le(plus(x[2],t),plus(dot(v,m),times(H,h)))
        states.append((t,x,m))
    for j,((t,x,m),(s,y,n)) in enumerate(zip(states,states[1:])):
        model.eq(s,plus(t,h))
        actions=[]
        for i,opts in enumerate(rows):
            weights=[]
            for a,row in enumerate(opts):
                model.le(dot(row,x),y[i])
                w=model.var(f"w{j}_{i}_{a}",0)
                weights.append(w)
                actions.append((row,w))
            model.eq(plus(*weights),m[i])
        for i in range(r):
            model.eq(n[i],plus(*(times(a[i],w) for a,w in actions if a[i])))
    return model.sat()

def flow_cases():
    rng=Random(1781)
    counts={"strict":0,"tie":0,"reverse":0}
    checks=0
    for case in range(30):
        H=2+case%5
        def row():
            dest=[rng.randrange(5) for _ in range(4)]
            return tuple(F(dest.count(i),4) for i in range(4))
        rows=[[row(),row()] for _ in range(4)]
        mu=[F(2,3),0,0,F(1,3)]
        v=[F(rng.randrange(13),12) for _ in range(4)]
        if case%6==0: v=[F(0)]*4
        if case%6==1:
            for opts in rows: opts.append((0,1,0,0))
            v=[0,1,0,0]
        y=v
        for _ in range(H):
            y=[max(sum(r*s for r,s in zip(a,y)) for a in opts) for opts in rows]
        d=y[2]-sum(r*s for r,s in zip(y,mu))
        counts["strict" if d>0 else "reverse" if d<0 else "tie"]+=1
        for scale in (False,True):
            for length in (H-1,H,H+1):
                want=length<=(H-(d>0))
                got=flow_path(rows,v,mu,H,length,scale)
                assert got==want,(case,scale,length,got,want)
                checks+=1
    assert min(counts.values())>0
    return {"comparisons":counts,"path_queries":checks}

def tile_dp(W,b,hor,ver):
    # Independent exhaustive row-by-row search. Tile 0 is required at corners.
    rows=[r for r in product(range(b),repeat=W)
          if all((a,c) in hor for a,c in zip(r,r[1:]))]
    boundary={r for r in rows if r[0]==r[-1]==0}
    reached=boundary
    for _ in range(W-1):
        reached={r for r in rows if any(all(p in ver for p in zip(s,r)) for s in reached)}
    return bool(boundary & reached)

def quotient_lemma(b):
    # Ask for equal integers with inconsistent quotient or remainder.
    m=Model(True)
    x=m.var("x",0)
    y=m.var("y",0)
    u=[m.var(f"u{i}",0,1) for i in range(b)]
    v=[m.var(f"v{i}",0,1) for i in range(b)]
    m.eq(plus(*u),1)
    m.eq(plus(*v),1)
    m.eq(plus(times(b,x),dot(range(b),u)),plus(times(b,y),dot(range(b),v)))
    neq=" ".join(f"(distinct {a} {c})" for a,c in zip(u,v))
    m.rows.append(f"(assert (or (distinct x y) {neq}))")
    assert not m.sat()

def tile_path(W,b,hor,ver,length):
    N=W*W
    m=Model(True)
    h=m.var("h",1)
    z=m.var("z")
    delta=m.var("delta",0,1)
    states=[]
    for k in range(length+1):
        t=m.var(f"t{k}",delta,N)
        p=m.var(f"p{k}",0,times(N,h))
        q=m.var(f"q{k}",0,times(N,p))
        A=m.var(f"A{k}",0)
        C=m.var(f"C{k}",0)
        u=[m.var(f"u{k}_{i}",0,1) for i in range(b)]
        v=[m.var(f"v{k}_{i}",0,1) for i in range(b)]
        barrier=plus(q,times(-2*W,p),times(N,h))
        for val,bd in ((A,barrier),(C,p)):
            m.le(val,plus(z,bd))
            m.le(z,plus(val,bd))
        states.append((t,p,q,A,C,u,v))
    for k,((t,p,q,*rest),(T,P,Q,*tail)) in enumerate(zip(states,states[1:])):
        m.eq(T,plus(t,1))
        m.eq(P,plus(p,h))
        m.eq(Q,plus(q,times(2,p),h))
    if length==N and W>=4:
        # For the largest full grids, prove the clock and digit consequences
        # first. This prevents a long branch-and-bound search in older Z3.
        m.rows.append(f"(assert (or (distinct delta 0) (distinct C0 A{W})))")
        assert not m.sat()
        m.rows.pop()
        quotient_lemma(b)
        m.eq(delta,0)
        for j in range(N-W):
            m.eq(states[j][4],states[j+W][3])
            for a,c in zip(states[j][6],states[j+W][5]): m.eq(a,c)
    slack=times(4*N+4,delta)
    def local(a,b): m.le(a,plus(b,slack))
    def equal(a,b):
        local(a,b)
        local(b,a)
    for k,((t,p,q,A,C,u,v),(T,P,Q,Ap,Cp,up,vp)) in enumerate(zip(states,states[1:])):
        m.eq(A,plus(times(b,Ap),dot(range(b),u)))
        m.eq(C,plus(times(b,Cp),dot(range(b),v)))
        equal(plus(*u),1)
        equal(plus(*v),1)
        def position(name):
            a=m.var(f"{name}{k}",0,W-1)
            f=m.var(f"f{name}{k}",0,1)
            l=m.var(f"l{name}{k}",0,1)
            local(1,plus(a,f))
            local(plus(a,times(W-1,f)),W-1)
            local(times(W-1,l),a)
            local(a,plus(W-2,l))
            return a,f,l
        r,fr,lr=position("r")
        c,fc,lc=position("c")
        equal(t,plus(times(W,r),c))
        for i,j in product(range(b),repeat=2):
            if (i,j) not in hor: local(plus(u[i],up[j]),plus(1,lc))
            if (i,j) not in ver: local(plus(u[i],v[j]),plus(1,lr))
        local(plus(fr,lr,fc,lc),plus(1,u[0]))
    return m.sat()

def tile_cases():
    rng=Random(2573)
    counts={"tileable":0,"impossible":0}
    checks=0
    for W in (2,3,4):
        for case in range(8):
            b=2 if case<4 else 3
            pairs=set(product(range(b),repeat=2))
            if case==0: hor=ver=pairs
            elif case==1: hor=ver={(0,1),(1,0)}
            elif case==2: hor,ver=pairs,set()
            elif case==3: hor,ver=set(),pairs
            else:
                hor={p for p in sorted(pairs) if rng.randrange(3)}
                ver={p for p in sorted(pairs) if rng.randrange(3)}
            yes=tile_dp(W,b,hor,ver)
            counts["tileable" if yes else "impossible"]+=1
            for length in (W*W-1,W*W,W*W+1):
                want=length<=W*W-1+int(yes)
                got=tile_path(W,b,hor,ver,length)
                assert got==want,(W,b,hor,ver,length,want,got)
                checks+=1
    assert min(counts.values())>0
    return {"tilings":counts,"path_queries":checks}


def graph_cycle(edges):
    # Iterative deletion of vertices with no surviving successor.
    active=set(edges)
    while active:
        smaller={v for v in active if edges[v] & active}
        if smaller==active: return True
        active=smaller
    return False

def residue_cycle(h,box):
    # M has rows (1+z,0), (-1+z,0), (1+z,h(4z-1)).
    # U selects the differences row1-row2 and row3-row1.
    # E=diag(2,h(4z-1)), C=2h, and the identity P0(sigma)b=0
    # is b1+b2=next_b1-next_b2. The resulting word memory is one.
    C=2*h
    alphabet=list(product(*(range(a,b+1) for a,b in box)))
    future={}
    for a in alphabet:
        future.setdefault(a[0]-a[1],[]).append(a)
    edges={}
    for a in alphabet:
        b1,b2,b3=a
        for x,y in product(range(C),repeat=2):
            xp=(b1-x)%C
            if (xp-x-b2)%C: continue
            for yp in range(C):
                if (h*(4*yp-y)-b3+b1)%C: continue
                for nxt in future.get(b1+b2,[]):
                    edges.setdefault((x,y,a),set()).add((xp,yp,nxt))
    return graph_cycle(edges)

def direct_word_system(h,box,length=7):
    # Literal original inequalities, with entirely free integer states.
    model=Model(True)
    xs=[model.var(f"x{j}") for j in range(length+1)]
    ys=[model.var(f"y{j}") for j in range(length+1)]
    for j in range(length):
        b1=plus(xs[j],xs[j+1])
        b2=plus(times(-1,xs[j]),xs[j+1])
        b3=plus(b1,times(-h,ys[j]),times(4*h,ys[j+1]))
        for expr,(lo,hi) in zip((b1,b2,b3),box):
            model.le(lo,expr)
            model.le(expr,hi)
    return model.sat()

def graph_cases():
    # Each x is in [-3,3]. Seven edges force a repeated x. Repeating
    # the corresponding block of letters and solving for y backwards
    # therefore gives every length. Conversely all lengths include seven.
    rng=Random(1097)
    counts={"bounded":0,"unbounded":0}
    for h in (1,2,3):
        for k in range(32):
            box=[tuple(sorted(rng.sample(range(-3,4),2))) for _ in range(3)]
            if k==0: box=[(1,1),(0,0),(1,1)]  # fractional x
            if k==1: box=[(0,0),(0,0),(h,h)]  # no infinite integer y
            if k==2: box=[(0,0),(0,0),(1,1)]  # impossible when h>1
            if k==3: box=[(0,0),(1,1),(0,1)]  # incompatible signs
            got=residue_cycle(h,box)
            expected=direct_word_system(h,box)
            assert got==expected,(h,box,got,expected)
            counts["unbounded" if got else "bounded"]+=1
    return counts


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    output={"value_iteration":flow_cases(),"integer_words":tile_cases(),
            "integer_graph":graph_cases()}
    print(json.dumps(output,indent=2))
