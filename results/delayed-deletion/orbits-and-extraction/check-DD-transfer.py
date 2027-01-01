# Provenance. Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/check-DD-transfer.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite certificate for DD-transfer.md, plain Python 3.10+.

N denotes every natural >=7, X any point from omega+19 through d. The
exceptional list D has the additional parameter constraint in the proof.
The code certifies finite closure, gaps and strict descent. The ordinal
formulas, including the rows for A,E,F, are proved separately in the note.
"""
if not __debug__:
    raise RuntimeError("assertions are required")

# Codes for an ordered alphabet. Use the interval rules below for gaps.
N=7
W=100
X=W+19
TOP=999
A,E,F="A","E","F"
longs=(A,E,F)
def low(*entries):
    return ("L",entries)
def high(*entries):
    return ("H",entries)
def up(*entries):
    return high(*(min(W+i,X) for i in entries))
B=low(2,N)
D=low(0,1,2,6,N,X)
# From index 7 onwards all three infinite lists are >= omega+19.
head={A:(3,5,6,W,W+2,W+3,W+4),
      E:(0,1,2,W,W+1,W+3,W+4),
      F:(W,W+3,W+4,W+7,W+10,W+13,W+16)}
def entries(t):
    return head[t] if t in longs else t[1]

def is_high(t):
    return t not in longs and t[0]=="H"

def base(t):
    return W if is_high(t) else 0

def is_cut(t):
    return all(z==base(t)+i for i,z in enumerate(entries(t)))

def audit_type(t):
    p=entries(t)
    assert len(p)<=(13 if is_high(t) else 7)
    assert not is_cut(t)
    assert all(0<=v<=N or W<=v<=X or v==TOP for v in p)
    assert all(a<b or a==b==X for a,b in zip(p,p[1:]))
    assert not is_high(t) or all(z>=W for z in p)
    assert all(v>=base(t)+i for i,v in enumerate(p))
    assert all(not (a==X and b==TOP) for a,b in zip(p,p[1:]))
    # Check the natural arrows used in the long block computation.
    if not is_high(t):
        arrows={0:{2,3,6},1:{5,N},2:{6},3:{6},4:{N}}
        for i,v in enumerate(p):
            if v<W and i!=v:assert v in arrows.get(i,set())
    if not is_high(t) and p[:4]==(0,1,2,6):
        assert p in ((0,1,2,6),(0,1,2,6,N),D[1])
    if not is_high(t) and p[:3]==(0,1,2) and len(p)>3:
        assert p[3]==6 or p[3]>=W

def long_row(g,h):
    # Ignore cuts. For E,F in the no-omega case the image is
    # clipped at d and only its base generator is returned here.
    if is_high(h):return None
    p=tuple(v for v in entries(h) if v<=W)
    if W in p:
        table={
           (3,5,6,W):(E,F,high(W+7,W+8,W+9,W+13,W+16,W+17,W+18,TOP)),
           (0,1,2,W):(high(X),high(X),high(*range(W,W+7),X)),
           (W,):(low(0,1,2,X),low(X), high(X))
        }
        return table[p][longs.index(g)]

    if p==tuple(range(len(p))):return None
    table={
        (3,5,6):(E,F,up(7,8,9,13,16,17,18)),
        (2,N):(D,low(2,X),up(4,5,6,19)),
        (2,):(low(0,1,2,6,N),low(2),up(4,5,6)),
        (6,):(low(0,1,2,W+4,X),low(W+4),up(16,17,18)),
        (0,1,2,6,N):(up(4,19,19),up(4,19,19),
                        up(*range(7),16,17,18,19,19,19)),
        (0,1,2,6):(up(4,19),up(4),up(*range(7),16,17,18))
    }
    return table[p][longs.index(g)]

def high_after_low(g,h):
    out=[]
    for v in entries(h):
        if v<W:out.append(v)
        elif v-W>=len(entries(g)):break
        else:out.append(entries(g)[v-W])
    return low(*out)

def exact_width(a,b):
    assert (a<b<N) or (W<=a<b<X), (a,b)
    return b-a

def lower_width(a,b):
    if a==X:return 1  # actual values are strictly increasing
    if b==TOP or a<W<=b:return 1000  # only compared with source widths <= 18
    return b-a

def finite_row(g,h):
    # Finite lists or finite lists above a common fixed omega.
    # Skip initial fixed blocks. With no surviving moved value the
    # answer is identity or a cut, with no generator dependencies.
    m=base(g)
    p=entries(g)
    q=entries(h)
    i=next((k for k,z in enumerate(q) if z!=m+k),len(q))
    if i>=len(q) or q[i]-m>=len(p):return None
    u=p[i]
    assert u not in (N,X,TOP)
    start=W if u>=W else 0
    out=list(range(start,u))
    while i<len(q) and q[i]-m<len(p):
        j=q[i]-m
        assert j>i
        assert p[i]==start+len(out)
        if j+1==len(p):
            out.append(p[j])
            break
        count=exact_width(p[i],p[i+1])
        assert count<=lower_width(p[j],p[j+1]),(g,h,i,j,count)
        for off in range(count):
            a=p[j]
            assert a!=N or off==0
            if a==TOP:out.append(TOP)
            elif a==X:out.append(X)
            elif a>=W:out.append(min(X,a+off))
            else:out.append(min(N,a+off))
        i+=1
    return (high if start else low)(*out)

def respond(g,h):
    if g in longs:r=long_row(g,h)
    elif is_high(g) and not is_high(h):r=high_after_low(g,h)
    elif not is_high(g) and is_high(h):r=None
    else:r=finite_row(g,h)
    if r is None or is_cut(r):return None
    # Only the designated row can create the constrained type D.
    if r==D:assert g==A and h==B,(g,h)
    return r

def desc(t):
    if t in longs:return t
    def symbol(x):
        if x==TOP:return 'd'
        if x==X:return 'X'
        if x==N:return 'N'
        return ('+'+str(x-W)) if x>=W else str(x)
    return t[0]+'('+','.join(map(symbol,entries(t)))+')'

def certify(verbose=False):
    pool={A,B}
    while True:
        for t in pool:audit_type(t)
        edges={g:{respond(g,h) for h in pool}-{None} for g in pool}
        enlarged=pool.union(*edges.values())
        if enlarged==pool:break
        pool=enlarged
    done=set()
    rounds=[]
    while done!=pool:
        layer={g for g in pool-done if edges[g]<=done}
        assert layer,sorted(map(desc,pool-done))
        rounds.append(layer)
        done|=layer
    if verbose:
        for r,layer in enumerate(rounds,1):
            print(r,' '.join(sorted(map(desc,layer))))
    print("types",len(pool),"ordered pairs",len(pool)**2,
          "dependencies",sum(len(x) for x in edges.values()))
    print("level sizes",list(map(len,rounds)))
    assert rounds[-1]=={A}
    assert len(pool)==60 and sum(len(x) for x in edges.values())==315
    return pool,rounds


# Independent finite example. Here O*j+k represents omega*j+k in a
# bounded sample, and END represents omega^2+omega. Tuples have an
# explicit base 0 or O. Arithmetic intervals are only taken inside one
# block, never across an ordinal limit.
O=100000
END=O*O+O
S=END+1
def value(g,i):
    if g==A:
        if i<7:return (3,5,6,O,O+2,O+3,O+4)[i]
        if i<O:return O*O+i-7
    elif g==E:
        if i<7:return (0,1,2,O,O+1,O+3,O+4)[i]
        if i<O:return O*(i-5)+4
    elif g==F:
        if i<2:return O+3*i
        if i<O:return O+4+3*(i-2)
    else:
        b,p=g
        return i if i<b else p[i-b] if i-b<len(p) else S
    return END if i==O else S

def first(g):
    if g in longs:return 3 if g==E else 0
    b,p=g
    return next((b+i for i,x in enumerate(p) if b+i!=x),b+len(p))

def instantiate(g,h,t):
    # Non-cut outputs only. E and F stand for their own bases when a
    # final d is dropped. The example adds all cuts on its finite set.
    if g in longs:
        if first(h)>=O:return None
        p=tuple(value(h,i) for i in range(7) if value(h,i)<=O)
        if p==tuple(range(len(p))):return None
        if p[:3]==(3,5,6):
            if g==A:return E
            if g==E:return F
        start=value(g,first(h))
        base0=O if start>=O else 0
        assert start-base0<20
        out=tuple(range(base0,start))
        for i,j in enumerate(p):
            if i==j:continue
            if j==O:
                out+=(END,)
                break
            ai=value(g,i)
            width=value(g,i+1)-ai
            assert ai==base0+len(out) and width<=3,(g,h,i,j,width)
            for r in range(width):
                z=value(g,j)+r
                if g==A and r==1:
                    if (i,j)==(0,2):z=t
                    if (i,j) in ((3,6),(0,6)):z=value(E,t)
                out+=(z,)
        return base0,out
    b,p=g
    if b==O and first(h)<O:
        out=[]
        for i in range(7):
            z=value(g,value(h,i))
            if z==S:break
            out.append(z)
        return 0,tuple(out)
    i=first(h)
    j=value(h,i)
    if j>=b+len(p):return None
    a=value(g,i)
    base0=O if a>=O else 0
    assert a-base0<20
    out=tuple(range(base0,a))
    while j<b+len(p):
        assert base0+len(out)==value(g,i)
        width=1 if j+1==b+len(p) else value(g,i+1)-value(g,i)
        assert 1<=width<20
        out+=tuple(value(g,j)+r for r in range(width))
        i+=1
        j=value(h,i)
    return base0,out

def finite_example(t):
    pool={A,(0,(2,7)),(0,(2,t))}
    while True:
        new=pool.copy()
        for g in pool:
            for h in pool:
                r=instantiate(g,h,t)
                if r is None:continue
                if r not in longs and first(r)==r[0]+len(r[1]):continue
                new.add(r)
        if new==pool:break
        pool=new
    pts={first(g) for g in pool}|{0,1,2,3,4,5,6,7,t,O,END,S}
    while True:
        enlarged=pts|{value(g,i) for g in pool for i in pts}
        if enlarged==pts:break
        pts=enlarged
    pts=sorted(pts)
    n=len(pts)-1
    def compose(l,r):
        return tuple(l[x] for x in r)
    def delta(l):
        return next((i for i,x in enumerate(l) if i!=x),n)
    gens={tuple(pts.index(value(g,i)) for i in pts) for g in pool}
    gens.update(tuple(i if i<c else n for i in range(n+1)) for c in range(n+1))
    mon=gens.copy()
    while True:
        new=mon|{compose(g,h) for g in gens for h in mon}
        if new==mon:break
        mon=new
    a=tuple(pts.index(value(A,i)) for i in pts)
    assert a[a[a[0]]]==n-1 and a[n-1]==n
    for l in mon:
        assert all(i<j or i==j==n for i,j in zip(l,l[1:]))
        available={(delta(g),compose(g,l)) for g in mon}
        for r in mon:
            assert (l[delta(r)],compose(l,r)) in available
    print("finite example t =",t,":",len(pool),"non-cut generators, width",
          n,",",len(mon),"masks,",len(mon)**2,"ordinary DD pairs")

if __name__=="__main__":
    certify(True)
    finite_example(9)
