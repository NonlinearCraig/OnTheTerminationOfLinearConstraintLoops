"""Checks for OP4 (tex/support.tex). Python >=3.10, z3-solver.

The symbolic part checks scalar identities and implications. The finite part
uses actual machine programs and checks the reverse path against the entire
polytope of every branch, using exact rational arithmetic. It does not certify
the general reduction or its induction on path length.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import prod
import z3


def symbolic_checks():
    z = z3
    done = []
    def verify(name, assumptions, goal):
        test = z.SolverFor("QF_NRA")
        test.set(timeout=15000)
        test.add(*assumptions, z.Not(goal))
        answer=test.check()
        if answer != z.unsat:
            raise AssertionError((name, answer, test.model() if answer == z.sat else test.reason_unknown()))
        done.append(name)

    x,q,u,y,g,r,R,d = z.Reals("x q u y g r R d")
    E = lambda x,q,u:q-2*u*x+u*u
    grid = [z.RealVal(j)/4 for j in range(5)]
    box = [0<=x,x<=1,0<=q,q<=1,0<=u,u<=1]+[q>=2*a*x-a*a for a in grid]
    verify("squared graph in box",[x>=0,x<=1],z.And(*[x*x>=2*a*x-a*a for a in grid]))
    verify("lower envelope",box,64*(q-x*x)>=-1)
    verify("universal error range",box,z.And(64*E(x,q,u)>=-1,E(x,q,u)<=2))
    verify("wrong positive branch",box+[8*x<=1,u==1],64*E(x,q,u)>=48)
    verify("wrong zero branch",box+[x==1,q==1,8*u<=1],64*E(x,q,u)>=49)
    verify("multiplication of errors",[],E(g*x,g*g*q,g*u)==g*g*E(x,q,u))
    verify("exact weight cancellation",[d==g*g*y],d*E(x,q,u)==y*E(g*x,g*g*q,g*u))
    costs = z.Reals("v0 v1 v2 v3")
    constraints=[bound for a in costs for bound in (64*a>=-1,a<=2)]
    total=sum(costs)
    verify("universal four terms",constraints,z.And(16*total>=-1,total<=8))
    verify("label mismatch",constraints,16*(total+z.RealVal(1)/2)>=7)
    verify("branch mismatch",constraints+[64*costs[0]>=48],64*total>=45)
    verify("wrong label beats next upper bound",[16*x>=7,128*y<=17],x>y)
    verify("wrong branch beats next upper bound",[64*x>=45,128*y<=17],x>y)
    # For k>=1, 64**k >= 64*k, by induction from equality at k=1.
    k,h=z.Reals("k h")
    verify("exponential induction",[k>=1,h>=64*k],64*h>=64*(k+1))
    verify("terminal bound",[k>=1,h>=64*k,16*y>=7],h*y-k+1>=0)
    verify("first reversed edge",[16*y>=-1],y+1>=0)
    verify("ordinary reversed edge",[h>0,x>=y],h*x-k+1>=h*y-(k-1))
    verify("propagating the supporting rows",
           [k>=1, R>=r, r>=0, x+R>=y, y+(k-1)*r>=0],x+k*R>=0)
    verify("terminal supporting row",[R>=0,x+R>=0],x+9*R>=0)
    verify("contradicting a ranking",[x>=1,k*x>x+y],x*(1-k)+y<1)
    verify("timer midpoint predecessor",[x>=y+1],z.And(x-y-1>=0,x-y-1+y+1==x))
    print("PASS: %d scalar implications, Z3 %s"%(len(done),z.get_version_string()))


# Tiny compiler. Instructions are ('inc', register, next) or
# ('dec', register, positive_next, zero_next). -1 is halt.
HALT = (-1,0,0,False,None)

def start(pc,bank=0):
    return HALT if pc<0 else (pc,bank,0,True,None)

def rule(program,label,positive):
    if label==HALT:
        return None
    pc,bank,i,first,pending=label
    kind,reg,*dests=program[pc]
    active=2*bank+i
    other=2*(1-bank)+i
    if i==reg and first:
        pending=dests[0] if kind=="inc" or positive else dests[1]
    write=(positive and not (i==reg and kind=="dec" and first)) or (
           not positive and i==reg and kind=="inc")
    factor=[F(1)]*4
    if write:
        factor[other]=F(1,8)
    if positive:
        factor[active]=F(8)
        nxt=(pc,bank,i,False,pending)
    elif i==0:
        nxt=(pc,bank,1,True,pending)
    else:
        assert pending is not None
        nxt=start(pending,1-bank)
    return nxt,active,tuple(factor)

def graph(program):
    # Include a halt component even if the example never visits it.
    todo=[start(0),HALT]
    edges={}
    while todo:
        label=todo.pop()
        if label in edges:continue
        edges[label]={}
        if label!=HALT:
            for positive in (False,True):
                step=rule(program,label,positive)
                edges[label][positive]=step
                todo.append(step[0])
    return edges

def trajectory(program,initial,limit):
    graphmap=graph(program)
    label=start(0)
    counts=list(initial)+[0,0]
    code=lambda counts:tuple(F(1,8**n) for n in counts)
    trace=[]
    for t in range(limit):
        x=code(counts)
        if label==HALT:
            trace.append((label,x,None,None))
            return trace
        pc,bank,i,first,pending=label
        if i==0 and first:
            assert counts[2*(1-bank):2*(1-bank)+2]==[0,0]
        a=2*bank+i
        positive=counts[a]>0
        nxt,active,factor=graphmap[label][positive]
        assert active==a
        trace.append((label,x,a,factor))
        for b,f in enumerate(factor):
            counts[b]+=1 if f<1 else (-1 if f>1 else 0)
        assert min(counts)>=0 and code(counts)==tuple(t*g for t,g in zip(x,factor))
        label=nxt
    return trace

# Polygons are represented by rows A*x+B*q >= c.
def rows():
    return [(1,0,0),(-1,0,-1),(0,1,0),(0,-1,-1)]+[
        (-2*a,1,-a*a) for a in (F(i,4) for i in range(5))]

@lru_cache(None)
def vertices(kind,g):
    if kind=="zero":return ((F(1),F(1)),)
    cons=rows()
    if kind!="terminal":
        cons+= [(a*g,b*g*g,c) for a,b,c in rows()]
    if kind=="positive":cons.append((-8,0,-1))
    points=set()
    for (a,b,c),(d,e,f) in combinations(cons,2):
        det=a*e-b*d
        if not det:continue
        x=F(c*e-b*f,det)
        q=F(a*f-c*d,det)
        if all(i*x+j*q>=k for i,j,k in cons):
            points.add((x,q))
    assert points
    return tuple(sorted(points))

def zero_form(edges):
    return {ell:F(0) for ell in edges}, ((F(0),F(0)),)*4

def evaluate(form,label,x):
    return form[0][label]+sum(a*u+b*u*u for (a,b),u in zip(form[1],x))

def check_edge(edges,old,new,rprime=1):
    # Test z'(v)+1 >= z(w) on all vertices. The minimum is a sum of four
    # independent polygon minima plus the constant for the labels.
    count=0
    for ell,branches in edges.items():
        for positive,step in branches.items() if branches else [(None,None)]:
            if step is None:
                nxt,active,factor=None,None,(F(0),)*4
            else:nxt,active,factor=step
            minimum=new[0][ell]+rprime-(old[0][nxt] if step else 0)
            sizes=[]
            for i,g in enumerate(factor):
                kind=("terminal" if not step else "passive" if i!=active else
                      "positive" if positive else "zero")
                pts=vertices(kind,g)
                sizes.append(len(pts))
                a,b=new[1][i]
                u,v=old[1][i]
                minimum+=min((a-u*g)*x+(b-v*g*g)*q for x,q in pts)
            assert minimum>=0, (ell,positive,minimum)
            count+=prod(sizes)
    return count

def reversed_path(program,initial,N):
    edges=graph(program)
    trace=trajectory(program,initial,6*N+180)
    init_label,init_x,*_=trace[0]
    old=zero_form(edges)
    checks=0
    drops=[]
    for j in range(N,-1,-1):
        ell,x,active,_=trace[j]
        assert ell!=HALT
        weights=[]
        for i in range(4):
            s=next(t for t in range(j,len(trace)) if trace[t][2]==i)
            weights.append(F(64)**(N-s)*prod(trace[t][3][i]**2 for t in range(j,s)))
        constant=sum(d*u*u for d,u in zip(weights,x))-(N-j)
        labels={l:constant+(0 if l==ell else F(64**(N-j),2)) for l in edges}
        new=labels,tuple((-2*u*d,d) for u,d in zip(x,weights))
        checks+=check_edge(edges,old,new)
        drops.append((1+evaluate(old,init_label,init_x),int(j<N)))
        old=new
    assert evaluate(old,init_label,init_x)==-N
    # Last edge can take z'=0 with r' sufficiently large.
    last_r=max(F(1),max(old[0].values())+sum(abs(a)+abs(b) for a,b in old[1]))
    checks+=check_edge(edges,old,zero_form(edges),last_r)
    drops.append((F(1-N),1))
    for changes in zip(*drops):
        clock=sum(max(0,d) for d in changes)
        for change in changes:
            assert clock>=0
            clock-=change
    return checks


def physical_scans():
    # Compare a single compiled instruction to direct operations.
    count=0
    for reg in (0,1):
        for kind in ("inc","dec"):
            inst=(kind,reg,-1) if kind=="inc" else (kind,reg,-1,-1)
            for a in range(5):
                for b in range(5):
                    trace=trajectory([inst],(a,b),30)
                    target=[a,b]
                    target[reg]=target[reg]+1 if kind=="inc" else max(0,target[reg]-1)
                    assert trace[-1][0]==HALT
                    assert trace[-1][1]==(1,1,F(1,8**target[0]),F(1,8**target[1]))
                    assert len(trace)-1==a+b+2
                    count+=1
    # Both possible target labels in the first conditional test.
    for reg in (0,1):
        for a in (0,1):
            inputs=[0,0]
            inputs[reg]=a
            trace=trajectory([("dec",reg,1,2),("inc",0,-1),("inc",1,-1)],inputs,25)
            assert trace[-1][0]==HALT
            assert trace[-1][1]==((F(1,8),1,1,1) if a else (1,F(1,8),1,1))
            count+=1
    print("PASS: %d finite scans and branch choices"%count)

def check_halting_pairs():
    # Check each actual witness pair against the defining linear constraints
    # for the relevant indexing polytope. Include both banks and zero inputs.
    def in_box(x):
        return all(a*x+b*x*x>=c for a,b,c in rows())
    n=pairs=0
    for a in range(4):
        for b in range(4):
            program=[("dec",0,1,2), ("inc",1,0), ("dec",1,2,-1)]
            edges=graph(program)
            trace=trajectory(program,(a,b),600)
            assert trace[-1][0]==HALT
            T=len(trace)-1
            for i,(ell,x,active,mult) in enumerate(trace):
                assert all(in_box(y) for y in x)
                assert 1+sum(y+y*y for y in x)<=9<=9+T-i
                if ell!=HALT:
                    assert i<T and (x[active]==1 or x[active]<=F(1,8))
                    nxt,index,factor=edges[ell][x[active]!=1]
                    assert active==index and factor==mult and nxt==trace[i+1][0]
                    assert all(t==s*g and t*t==s*s*g*g
                               for s,g,t in zip(x,mult,trace[i+1][1]))
                else:
                    assert i==T
                pairs+=1
            n+=1
    print("PASS: %d halting traces, %d supporting rows including terminal rows"%(n,pairs))


if __name__=='__main__':
    symbolic_checks()
    physical_scans()
    check_halting_pairs()
    cases=[
        ([("inc",0,0)],(0,2)),
        ([("inc",0,1),("dec",0,0,-1)],(0,0)),
        ([("dec",1,-1,1),("inc",1,2),("dec",1,0,-1)],(2,0))]
    horizons=[1,2,6,11,25,48]
    n=sum(reversed_path(p,u,N) for p,u in cases for N in horizons)
    print("PASS: %d reverse paths, %d vertex inequalities by factorization"%(
          len(cases)*len(horizons),n))
