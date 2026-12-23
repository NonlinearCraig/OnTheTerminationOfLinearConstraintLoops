"""Build the four-clock control graph directly, then search all admissible prefixes.
No references to the existing clock code, no oracle for when a slot should end.
"""
from collections import Counter, defaultdict, deque
from itertools import product
from fractions import Fraction
import json

P, Q, R = 0, 1, 2
Z = (0,)*14
W = (0,1,2,3,8,9,10,11,12,13)
CAP = 110


def machine(code):
    # (register, target) increments. (reg, if0, ifpositive) is conditional.
    m = len(code)
    return tuple(code)+((0,m+1,m),(1,m+2,m+1))


def direct(code):
    table = machine(code)
    pc, c, t = 0, [0,0], 0
    while t <= CAP:
        if pc == len(table):
            assert c == [0,0]
            # 8 startup edges, two slots per instruction and three terminal slots.
            nslots = 2*t+3
            return 8+nslots*(7+nslots)//2
        op = table[pc]
        j = op[0]
        if len(op)==2:
            c[j] += 1
            pc = op[1]
        elif c[j]:
            c[j] -= 1
            pc = op[2]
        else:
            pc = op[1]
        t += 1
    return None


def compile_graph(code):
    table = machine(code)
    E, out = [], defaultdict(list)
    def node():
        i = len(out)
        out[i] = []
        return i
    for _ in range(3):
        node()
    def edge(p,q,base,budget=None):
        if budget is None:
            budget = (-1+3*(p==P),-1+3*(p==Q))
        out[p].append(len(E))
        E.append((p,q,tuple(base)+budget))
    edge(P,P,Z)
    edge(Q,Q,Z)
    edge(Q,P,Z)
    edge(R,R,Z,(-2,1))
    edge(R,R,Z,(-4,2))
    entry = {(pc,phase):node() for pc in range(len(table)+1) for phase in (0,2)}
    p = P
    for t in range(8):
        q = entry[0,0] if t==7 else node()
        a = (1 if t<4 else -2, 0 if t<2 else 1 if t<7 else -2, int(t>=5), 0)
        inc = int(t>=4)
        edge(p,q,a+a+(inc,0,0,0,inc,inc))
        p = q

    def slots(p,phase,act,j,last):
        fin = act == "end"
        for number in range(3 if fin else 2):
            k = (phase+number)%4
            # head, arbitrary repeats, tails 1, 2 and 3. All inner vertices fresh.
            tip, u, v = node(), node(), node()
            q = last if number==(2 if fin else 1) else node()
            path = [p,tip,tip,u,v,q]
            for step in range(5):
                offsets = [0]*14
                acc = (1,-2,-2 if step==4 else 1,int(step>=2))
                for pos,a in enumerate(acc):
                    if not fin or pos<3-number:
                        offsets[(k+pos)%4] = offsets[4+(k+pos)%4] = a
                offsets[8+k%2] = -1
                if not fin or number<2:
                    offsets[9-k%2] = 1+int(step==4)
                if fin:
                    if number==0:
                        offsets[12]=offsets[13]=-1
                else:
                    if step==4:
                        offsets[12]=offsets[13]=1
                    if act=="zero":
                        if number==0:
                            offsets[12+j]=-1
                        else:
                            offsets[12+j]+=1
                    elif number==step==0:
                        d = 1 if act=="inc" else -1
                        offsets[10+j] = d
                        offsets[12+j] = -d
                edge(path[step],path[step+1],offsets)
            p = q
    for (pc,k), p in entry.items():
        if pc == len(table):
            slots(p,k,"end",0,Q)
        else:
            op = table[pc]
            actions = ("inc",) if len(op)==2 else ("zero","dec")
            for act,target in zip(actions,op[1:],strict=True):
                slots(p,k,act,op[0],entry[target,(k+2)%4])
    assert max(map(len,out.values()))==2
    return E,out


def step(X,d):
    t = list(map(int.__add__, X,d[:14]))
    for j in range(4):
        t[j] += 2*X[j+4]
        if t[j]<abs(t[j+4]):
            return None
    return None if min(t[8:])<0 else tuple(t)


def search(code, stats, cutoff):
    # Drop the budgets completely. Keep all base moves, including moves after
    # a bad Q hit. Waiting at (P,0) or (Q,0) cannot change first reachability.
    E,out = compile_graph(code)
    todo = deque([(P,Z,False,())])
    seen = set()
    expected = direct(code)
    witness = None
    truncated = False
    while todo:
        p,X,visited_bad,path = todo.popleft()
        key = (p,X,visited_bad)
        if key in seen:
            continue
        seen.add(key)
        if p==Q:
            if X==Z:
                assert not visited_bad and len(path)==expected
                witness = path
                continue
            visited_bad = True
            stats['bad_Q_configurations'] += 1
        if visited_bad and p==P:
            stats['P_after_bad_Q'] += 1
        if cutoff is not None and len(path)>=cutoff:
            truncated=True
            continue
        for e in out[p]:
            _,q,d = E[e]
            Y = step(X,d)
            if Y is not None:
                todo.append((q,Y,visited_bad,path+(e,)))
    stats['distinct_configurations'] += len(seen)
    stats['programs'] += 1
    stats['cutoff_reached'] += int(truncated)
    stats['exact_Q_hits'] += int(witness is not None)
    assert (witness is not None) == (expected is not None and (cutoff is None or expected<=cutoff))
    return witness


def matrix(E,out):
    # Full single conjunction over X, U and one coordinate per edge.
    rows = []
    def emit(a,b,h=0,eq=False):
        rows.append((a,b,h))
        if eq:
            rows.append(({i:-y for i,y in a.items()},{i:-y for i,y in b.items()},-h))
    n = 16+len(E)
    for side in (0,1):
        guards = [{j:1,4+j:s} for j in range(4) for s in (-1,1)]
        guards += [{j:1} for j in range(8,n)]
        for g in guards:
            emit(g if not side else {},g if side else {})
        total = {j:1 for j in range(16,n)}
        emit(total if not side else {},total if side else {},1,True)
    for v in out:
        emit({16+i:1 for i,(_,q,_) in enumerate(E) if q==v},
             {16+i:-1 for i in out[v]},0,True)
    for j in range(16):
        g = {j:1}
        if j<4:
            g[j+4]=2
        if j>=14:
            g.update({i:-3 for i in W})
        g.update({16+e:d[j] for e,(_,_,d) in enumerate(E) if d[j]})
        emit(g,{j:-1},0,True)
    return rows


def sample():
    code = ((0,1),(0,4,2),(0,3,4),(1,4))
    counts = Counter()
    path = search(code,counts,None)
    E,out = compile_graph(code)
    rows = matrix(E,out)
    def dot(x,a):
        return sum(x.get(j,0)*v for j,v in a.items())
    def verify(x,y):
        assert all(dot(x,a)+dot(y,b)>=h for a,b,h in rows)
    X = Z
    charge = 0
    for e in path:
        charge += 1+3*sum(X[j] for j in W)
        X = step(X,E[e][2])
    assert X==Z
    C = charge
    def state(X,u,e):
        x = dict(enumerate(X+u))
        x[16+e]=1
        return x
    start = state(Z,(0,2*C-2),0)
    prev = start
    # Verify first and last internal edges of each affine waiting segment.
    verify(start,state(Z,(2,2*C-3),0))
    verify(state(Z,(2*C-8,C+2),0),state(Z,(2*C-6,C+1),0))
    U = (2*C-4,C)
    prev = state(X,U,path[0])
    verify(state(Z,(2*C-6,C+1),0),prev)
    for i,e in enumerate(path):
        d = E[e][2]
        w = sum(X[j] for j in W)
        U = (U[0]+d[14]-3*w,U[1]+d[15]-3*w)
        X = step(X,d)
        nxt = state(X,U,path[i+1] if i+1<len(path) else 1)
        verify(prev,nxt)
        prev = nxt
    assert U==(C-1,0) and X==Z
    verify(prev,state(Z,(C-2,2),1))
    verify(state(Z,(3,2*C-8),1),state(Z,(2,2*C-6),1))
    verify(state(Z,(2,2*C-6),1),state(Z,(1,2*C-4),2))
    verify(state(Z,(1,2*C-4),2), start)
    for e,u in [(0,(4,1)),(3,(0,3))]:
        verify(state(Z,(2,2),e),state(Z,u,e))
    for q in range(2,51):
        b=q%2
        a=(q-3*b)//2
        mix={16:Fraction(a+2*b,q),19:Fraction(a,q),20:Fraction(b,q)}
        verify(mix,mix)
    return dict(controls=len(out), edges=len(E), dimension=16+len(E), rows=len(rows),
                core_length=len(path), charge=C, period=len(path)+2*C-3,
                grid_max=50, search=dict(counts))


def bad_return():
    # The empty program still executes two cleanup zero tests. Its last
    # terminal slot has length 10. Delete three stars then return Q->P.
    E,out = compile_graph(())
    full = search((),Counter(),None)
    assert len(full)==57 and len(set(full[-6:-3]))==1
    path = full[:-6]+full[-3:]+(2,)
    rows = matrix(E,out)
    X = Z
    U = (10**6,)*2
    p = P
    for j,e in enumerate(path):
        src,p2,d = E[e]
        assert src==p
        w = sum(X[k] for k in W)
        V = (U[0]+d[14]-3*w,U[1]+d[15]-3*w)
        Y = step(X,d)
        x,y = dict(enumerate(X+U)),dict(enumerate(Y+V))
        x[16+e]=1
        y[16+(path[j+1] if j+1<len(path) else 0)]=1
        for a,b,h in rows:
            assert sum(x.get(i,0)*z for i,z in a.items())+sum(y.get(i,0)*z for i,z in b.items())>=h
        if j==len(path)-1:
            assert p==Q and (X[2],X[6],X[8])==(9,-3,3)
            bad = X
        p,X,U = p2,Y,V
    assert p==P and (X[2],X[6],X[8])==(3,-3,3)
    assert not any(step(X,E[e][2]) for e in out[p])
    return dict(steps_to_bad_Q=len(path)-1, at_Q=bad, at_P=X,
                P_base_moves=0, residual_stocks=U)


def false_halt():
    # Forever alternate 0 -> 1 -> 0 on the real machine.
    code = ((0,1),(0,2,0))
    E,out = compile_graph(code)
    rows = matrix(E,out)
    p = P
    path = []
    def choose(i=0):
        nonlocal p
        e = out[p][i]
        path.append(e)
        p = E[e][1]
    def prepare():
        choose(1)
        for _ in range(7):
            choose()
    def slot(length,branch=0):
        choose(branch)
        for _ in range(length-4):
            choose()
        choose(1)
        choose()
        choose()
    prepare()
    for i in range(43):
        slot(4+2*i,i%2)
        slot(5+2*i)
    first_error = len(path)
    # Guess zero (false), guess zero at both cleanup tests, then finish.
    for _ in range(9):
        slot(4)
    assert p==Q
    q_visit = len(path)
    choose(1)
    assert p==P
    prepare()
    p,X,U = P,Z,(10**10,)*2
    record = {}
    marks = {first_error:"error_entry",q_visit:"bad_Q",q_visit+1:"bad_P",len(path):"restart"}
    for i,e in enumerate(path):
        src,target,d = E[e]
        assert src==p
        w = sum(X[j] for j in W)
        Y = step(X,d)
        V = (U[0]+d[14]-3*w,U[1]+d[15]-3*w)
        x,y = dict(enumerate(X+U)),dict(enumerate(Y+V))
        x[16+e]=1
        y[16+(path[i+1] if i+1<len(path) else out[target][0])]=1
        for a,b,h in rows:
            assert sum(x.get(i,0)*z for i,z in a.items())+sum(y.get(i,0)*z for i,z in b.items())>=h
        p,X,U = target,Y,V
        if i+1 in marks:
            record[marks[i+1]]=dict(time=i+1,base=X,stocks=U)
    assert X==(76,93,413,16125,-4,3,-83,85,94,4,1,0,93,95)
    return dict(rows=len(rows),**record)


def main():
    stats = Counter()
    for size in range(3):
        jumps = range(size+1)
        letters = list(product(range(2),jumps))+list(product(range(2),jumps,jumps))
        for code in product(letters, repeat=size):
            search(code,stats,CAP)
    print(json.dumps(dict(limit=CAP, totals=dict(stats), bad_return=bad_return(),
                          false_halt=false_halt(), example=sample()),indent=2))


if __name__=="__main__":
    main()
