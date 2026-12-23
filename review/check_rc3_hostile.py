"""Independent finite counterexample search for RC3; no project imports."""
from collections import Counter
from itertools import product
import json

# Logical vectors arranged as x[0:3], v[3:6], y[6:9], c[9:11], r[11:13].
ZERO = (0,)*13
NOP = (0,)*13


def admissible(z):
    return min(z[:3]+z[6:]) >= 0


def move(z,a):
    t = [u+d for u,d in zip(z,a)]
    for j in range(3):
        t[j] += 2*z[j+3]
    return tuple(t)


def prep():
    trace = [ZERO]
    for j in range(12):
        a = (1 if j<6 else -2, int(j>=8), 0)
        g = int(j>=6)
        trace.append(move(trace[-1], a+a+(g,0,0,0,0,g,g)))
        assert admissible(trace[-1])
    return trace


def start(n,c0=0,c1=0):
    return (n*n, (n-2)**2, 0, -n, n-2, 0, n,0,0, c0,c1,n-c0,n-c1)


def letter(k,u,live,op,h):
    end = op=='end'
    if k==0:
        a = (int(live),1 if u<2 else -2,int(u>=4))
    if k==1:
        a = (int(u>=2 and not end), int(live), 1 if u<2 else -2)
    if k==2:
        a = (0 if end else (1 if u<1 else -2),int(u>=3 and not end),int(live))
    y = [0]*3
    c = [0]*2
    r = [0]*2
    if live:
        y[k] = -1
        if not end or k!=2:
            y[(k+1)%3] = 1
        if k==0 and u==0 and op in ('inc','dec'):
            c[h] = 1 if op=='inc' else -1
            r[h] = -c[h]
        if op=='zero':
            r[h] = (-1,1,0)[k]
        if end and k==2:
            r[:] = (-1,-1)
    elif k==2 and not end:
        if u==5:
            y[0] = 1
        else:
            r[:] = (1,1)
    return a+a+tuple(y+c+r)


def slot(k,length,op,h):
    assert length>=5
    for j in range(4):
        yield letter(k,j,True,op,h)
    for _ in range(length-4):
        yield letter(k,4,True,op,h)
    yield letter(k,5,False,op,h)
    yield letter(k,6,False,op,h)


def walk(trace,op,h,lengths):
    for k,m in enumerate(lengths):
        for row in slot(k,m,op,h):
            x = move(trace[-1],row)
            if not admissible(x):
                return False
            trace.append(x)
    return True


def options(ins):
    kind,h,*dest = ins
    if kind=='end':
        return [('end',0,'Q')]
    if kind=='inc':
        return [('inc',h,dest[0])]
    return [('zero',h,dest[0]),('dec',h,dest[1])]


def cleanup(program):
    k=len(program)
    return list(program)+[('test',0,k+1,k),('test',1,k+2,k+1),('end',0)]


def direct_goal(program,limit):
    code=cleanup(program)
    pc=0
    c=[0,0]
    n=6
    t=12
    while t<=limit:
        t+=3*(n+2)
        kind,h,*dest = code[pc]
        if kind=='end':
            assert c==[0,0]
            return t if t<=limit else None
        if kind=='inc':
            c[h]+=1
            pc=dest[0]
        elif c[h]>0:
            c[h]-=1
            pc=dest[1]
        else:
            pc=dest[0]
        n+=1
    return None


def graph(program):
    E={}
    def edge(s,t,d):
        E.setdefault(s,[]).append((t,d))
    for src,dst in [('P','P'),('Q','Q'),('Q','P')]:
        edge(src,dst,NOP)
    for j in range(12):
        a = (1 if j<6 else -2, int(j>=8), 0)
        g = int(j>=6)
        edge('P' if j==0 else -j,0 if j==11 else -(j+1),a+a+(g,0,0,0,0,g,g))
    for i,ins in enumerate(cleanup(program)):
        for op,h,target in options(ins):
            for k in range(3):
                for j in range(7):
                    s=i if j==0 and k==0 else (i,op,k,j)
                    t=(i,op,k,j+1) if j<6 else ((i,op,k+1,0) if k<2 else target)
                    a=letter(k,j,j<=4,op,h)
                    edge(s,t,a)
                    if j==4:
                        edge(s,s,a)
    return E


def search(program,limit):
    E=graph(program)
    wave={('P',ZERO)}
    bad=False
    seen=set(wave)
    for depth in range(1,limit+1):
        todo=set()
        found=False
        for node,x in wave:
            for dst,a in E[node]:
                y=move(x,a)
                if not admissible(y):
                    continue
                if dst=='Q':
                    if y==ZERO:
                        found=True
                    else:
                        bad=True
                if (dst,y) not in seen:
                    todo.add((dst,y))
        if found:
            return depth,len(seen),bad
        if not todo:
            break
        wave=todo
        seen.update(wave)
    return None,len(seen),bad


def compare_small_programs():
    limit=441
    z=prep()[-1]
    assert z==start(6)
    results=Counter()
    for n in range(3):
        labels=range(n+1)
        instructions=[('inc',j,l) for j in (0,1) for l in labels]
        instructions+=[('test',j,u,v) for j in (0,1) for u in labels for v in labels]
        for prog in product(instructions,repeat=n):
            a=direct_goal(prog,limit)
            b,states,bad=search(prog,limit)
            results['nonzero_Q_by_goal_or_cutoff']+=int(bad)
            assert a==b,(prog,a,b)
            results['graphs']+=1
            results['visited']+=states
            results['positive' if b is not None else 'not_hit_at_cutoff']+=1
    return dict(cutoff=limit,**results)


def round_map():
    answer={}
    for op in ('inc','end'):
        a=[d for k in range(3) for d in slot(k,5,op,0)]
        answer[op]=[[sum(v[i] for v in a),sum((41-2*j)*v[i] for j,v in enumerate(a))] for i in range(3)]
    assert answer=={'inc':[[-1,221],[1,-119],[0,0]],'end':[[5,185],[-3,-135],[0,0]]}
    return answer


def fake_q(n):
    return (n*n-210*n+649,n*n+206*n-607,0,1-n,n-1,0,n-1,0,0,0,0,n-1,n-1)


def fake_exit(n=207):
    # Nonhalting: INC 0, then if c0=0 halt else DEC 0 and repeat.
    assert n%2==1 and n>=207
    trace=prep()
    for j in range(6,n):
        assert trace[-1]==start(j,j%2)
        assert walk(trace,'inc' if j%2==0 else 'dec',0,[j]*3)
    assert trace[-1]==start(n,1)
    for op,h in [('zero',0),('dec',0),('zero',0),('zero',1),('end',0)]:
        assert walk(trace,op,h,[5]*3)
    q=trace[-1]
    assert q==fake_q(n)
    if n==207:
        assert not admissible(move(q,NOP))
    return dict(n=n,edges=len(trace)-1,nonzero_Q=q,next_x0=move(q,NOP)[0])


def fake_restarts(k=20):
    # Start at the symbolically obtained fake Q, without replaying the long good prefix.
    n=1000*(k+1)+1
    trace=[fake_q(n)]
    for i in range(k):
        trace.append(move(trace[-1],NOP))
        assert admissible(trace[-1])
        for j in range(12):
            a = (1 if j<6 else -2, int(j>=8), 0)
            g = int(j>=6)
            trace.append(move(trace[-1], a+a+(g,0,0,0,0,g,g)))
            assert admissible(trace[-1])
        for op,h in [('inc',0),('zero',0),('dec',0),('zero',0),('zero',1),('end',0)]:
            assert walk(trace,op,h,[5]*3)
        q=trace[-1]
        w=n-1+6*(i+1)
        assert q[2:]==(0,-w,w,0,w,0,0,0,0,w,w)
    assert len(trace)-1==139*k
    return dict(n=n,fake_cycles=k,edges_after_first_Q=len(trace)-1,last_Q=trace[-1])


def mismatch_example():
    # 0: if c0=0 halt, else DEC and go to 0. Two cleanups. Short final slot.
    trace=prep()
    for j,h in [(6,0),(7,0),(8,1)]:
        assert walk(trace,'zero',h,[j]*3)
    assert walk(trace,'end',0,[9,9,5])
    q=trace[-1]
    assert q==(0,0,0,0,0,-4,0,0,4,0,0,4,4)
    assert not admissible(move(q,NOP))
    return dict(steps=len(trace)-1,nonzero_Q=q,next_x2=move(q,NOP)[2])


def compile_rows(E):
    # Flatten (z,z') with z=(X,U,s). Every pair (row,rhs) means row . (z,z') >= rhs.
    arcs=[(s,t,a) for s in E for t,a in E[s]]
    D=15+len(arcs)
    rows=[]

    def add(row,b=0,equality=False):
        row={i:v for i,v in row.items() if v}
        rows.append((row,b))
        if equality:
            rows.append(({i:-v for i,v in row.items()},-b))

    for off in [0,D]:
        for i in range(D):
            if i not in (3,4,5):
                add({off+i:1})
        add({off+i:1 for i in range(15,D)},1,True)
    for node in E:
        row={}
        for j,(s,t,a) in enumerate(arcs,15):
            if t==node:
                row[j]=1
            if s==node:
                row[D+j]=-1
        add(row,0,True)
    for i in range(13):
        row={D+i:1,i:-1}
        if i<3:
            row[i+3]=-2
        for j,(_,_,a) in enumerate(arcs,15):
            row[j]=-a[i]
        add(row,0,True)
    for r,label in enumerate(('P','Q'),13):
        base={r:1,D+r:-1}
        for j,(s,_,_) in enumerate(arcs,15):
            if s==label:
                base[j]=3
        add(base,1)
        for i in range(13):
            for sign in [-1,1]:
                add({**base,i:sign*3},1)
    assert max(abs(v) for row,_ in rows for v in row.values())<=3
    assert max(abs(b) for _,b in rows)<=1
    return arcs,D,rows


def verify_cycle():
    # Empty source before cleanup; synthesize a certificate using base-graph search.
    E=graph([])
    arcs,D,rows=compile_rows(E)
    entry=('P',ZERO)
    goal=('Q',ZERO)
    seen={entry:None}
    queue=[entry]
    for node,x in queue:
        if (node,x)==goal:
            break
        for t,a in E[node]:
            y=move(x,a)
            if admissible(y) and (t,y) not in seen:
                seen[t,y]=((node,x),arcs.index((node,t,a)))
                queue.append((t,y))
    edge_ids=[]
    u=goal
    while u!=entry:
        u,i=seen[u]
        edge_ids.append(i)
    edge_ids.reverse()
    assert len(edge_ids)==93
    turn=arcs.index(('Q','P',NOP))
    p=arcs.index(('P','P',NOP))
    q=arcs.index(('Q','Q',NOP))

    def reward(i,x):
        return tuple(-1-3*max(map(abs,x))+3*(label==arcs[i][0]) for label in ('P','Q'))

    def tally(ids):
        amt=[0,0]
        low=[0,0]
        x=ZERO
        for i in ids:
            g=reward(i,x)
            for j in range(2):
                amt[j]+=g[j]
                low[j]=min(low[j],amt[j])
            x=move(x,arcs[i][2])
        assert x==ZERO
        return amt,[-v for v in low]

    gain,_=tally(edge_ids+[turn])
    m=1-min(gain)
    ids=[p]*m+edge_ids+[q]*m+[turn]
    total,bank=tally(ids)
    assert min(total)==1
    x=ZERO
    wallet=bank[:]
    first=None
    prev=None
    # Check all rows on every step, including the last-to-first transition.
    def check(src,dst):
        z=src+dst
        for row,b in rows:
            assert sum(z[i]*a for i,a in row.items())>=b

    for i in ids:
        state=x+tuple(wallet)+tuple(int(i==j) for j in range(len(arcs)))
        if prev is None:
            first=state
        else:
            check(prev,state)
        prev=state
        g=reward(i,x)
        wallet=[v+h for v,h in zip(wallet,g)]
        x=move(x,arcs[i][2])
    assert x==ZERO and wallet==[a+b for a,b in zip(bank,total)]
    check(prev,first)
    return dict(edges=len(arcs),vertices=len(E),dimension=D,rows=len(rows),wait_each=m,
                initial_wallet=bank,final_surplus_discarded=total,period=len(ids),
                scalar_checks=len(rows)*len(ids))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print(json.dumps(dict(bounded=compare_small_programs(),round_map=round_map(),
                          fake_Q=fake_exit(),fake_restarts=fake_restarts(),
                          early_exit=mismatch_example(),matrix=verify_cycle()),
                     ensure_ascii=False,indent=2))
