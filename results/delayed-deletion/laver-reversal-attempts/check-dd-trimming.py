# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/check-dd-trimming.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite parts of the trimmed-board enlargement proof. Python 3.9+, standard library.
Run without -O because this certificate uses assertions.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import product
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def compose(a,b):
    return tuple(a[i] for i in b if i<len(a))

def d(a):
    return next((i for i,v in enumerate(a) if i!=v),len(a))

def signature(a,b,s):
    return compose(a,b),a[d(b)] if d(b)<len(a) else s

def table(n):
    N=1<<n
    T=[None]*(N+1)
    T[N]=list(range(1,N+1))
    for i in range(N-1,0,-1):
        r=[i+1]
        while r[-1]!=N:
            assert r[-1]>i and len(r)<N
            w=T[r[-1]]
            r.append(w[i%len(w)])
        assert N%len(r)==0 and len(r)&(len(r)-1)==0
        T[i]=r
    A=[tuple((x&-x).bit_length()-1 for j in range(r.bit_length()-1)
             for x in [row[(1<<j)-1]]) for row in T[1:] for r in [len(row)]]
    assert all(tuple(sorted(set(a)))==a for a in A)
    D=defaultdict(set)
    for i,a in enumerate(A,1):
        for j,b in enumerate(A,1):
            c=A[T[i][(j-1)%len(T[i])]-1]
            assert (compose(c,a),d(c))==signature(a,b,n)
            D[a,b].add(c)
    return A,D

def cut(a,n):
    return tuple(x for x in a if x<n)

A,D=table(9)
R=set(A)
F=set(table(5)[0])
assert F=={cut(r,5) for r in R}
assert all(compose(a,b)in F for a,b in product(F,repeat=2))
assert A[0]==(1,2,4,8) and A[-1]==tuple(range(9))
for r in R:
    if d(r)>=4:
        assert tuple(x-4 for x in r[4:]) in F
    elif r and r[0]>=4:
        assert tuple(x-4 for x in r) in F
    else:
        assert len(r)<=4
print(len(R),"distinct actions and",sum(map(len,D.values())),"distinct tagged triples")

def forbidden(c):
    return ((len(c)>=3 and c[0]==2 and c[1]>=4) or
            (len(c)>=5 and c[:2]==(0,1) and c[2]>=4))

def certify(s):
    M=[tuple(i for i in range(s) if bits>>i&1) for bits in range(1<<s)]
    h=(1,2,4,s-1)
    # For upper and lower estimates use respectively every allowed trimmed answer,
    # and only answers unique among all trimmed answers, with cuts and compositions.
    @lru_cache(None)
    def trimmed(a):
        by=defaultdict(list)
        for c in M:
            y=compose(c,a)
            k=d(c)
            if k==s or len(c)==max(k,a[len(y)-1]+1 if y else 0):
                by[y,k].append(c)
        return by
    def closure(upper):
        B={h}
        if not upper:
            B.update(tuple(range(i)) for i in range(s+1))
        fresh=B
        while fresh:
            C=set()
            for a in B:
                for b in B if a in fresh else fresh:
                    opts=trimmed(a).get(signature(a,b,s),())
                    if upper:
                        C.update(c for c in opts if not forbidden(c))
                    else:
                        assert opts
                        if len(opts)==1:C.add(opts[0])
                        C.add(compose(a,b))
            fresh=C-B
            B=B|fresh
        return B
    upper,lower=closure(True),closure(False)
    assert all((d(c)>=4 or len(c)<=5) and cut(c,5) in F for c in upper)
    assert {cut(c,5)for c in lower}==F
    assert (0,4,s-1) in lower
    Z=trimmed((0,4,s-1))[signature((0,4,s-1),h,s)]
    trimmed.cache_clear()
    allowed=[z for z in Z if all(
             all(y2-y1>=i2-i1 for i1,i2,y1,y2 in zip(z,z[1:],y,y[1:]))
             for b in lower for y in [compose(z,b)])]
    assert allowed
    print("width",s,"upper",len(upper),"lower",len(lower),"possible z",allowed,flush=True)
    @lru_cache(None)
    def all_answers(a):
        by=defaultdict(list)
        for c in M:by[compose(c,a),d(c)].append(c)
        return by
    for z in allowed:
        P=tuple(range(4))+z
        assert len(P)==9 and P[-1]==s-1 and z[0]==4
        def lifts(r):
            if d(r)<4:return [compose(P,r)]
            return [m for m in M if d(m)==(P+(s,))[d(r)] and compose(m,P)==compose(P,r)]
        L={r:lifts(r) for r in R}
        assert all(L.values())
        assert L[A[0]]==[h] and L[A[-1]]==[tuple(range(s))]
        assert all(cut(a,5)==cut(r,5) for r in R for a in L[r])
        for (r,t),vs in D.items():
            for a,b in product(L[r],L[t]):
                key=signature(a,b,s)
                for v in vs:
                    ok=[c for c in L[v] if (compose(c,a),d(c))==key]
                    if len(ok)==len(L[v]):continue
                    candidates=all_answers(a).get(key,())
                    if not candidates:
                        assert d(r)>=4 and d(t)>=4
                        continue
                    assert all(any(m[:len(c)]==c for c in ok) for m in candidates), (z,r,t,v,a,b)
                    assert d(r)>=4 or (r and r[0]>=4), (z,r,t,v,a,b)
    all_answers.cache_clear()

for s in range(9,13):certify(s)
print("Verified.")

# Order-type calculation for the uniform length lemma.
from itertools import combinations
def shape(a,s):
    if d(a)>=4:return True
    if cut(a,5) not in F:return False
    if len(a)<=2:return True
    if a[0]>=4:
        return len(a)<=4 or (len(a)==5 and a[0]==4 and a[-1]==s-1)
    if len(a)==3:
        return a[:2] in ((0,1),(0,2),(1,2),(2,3)) or a==(0,4,s-1)
    if len(a)==4:
        return a[:3] in ((0,1,2),(0,1,3)) or a==(1,2,4,s-1)
    return False

def finite_shapes():
    s=12
    M=[c for k in range(6) for c in combinations(range(s),k)]
    for a in M:
        if d(a)>=4 or (a and a[0]>=4) or not shape(a,s):continue
        keys={signature(a,b,s) for b in F}
        for c in M:
            if shape(c,s) or forbidden(c):continue
            y=compose(c,a)
            if len(c)!=max(d(c),a[len(y)-1]+1 if y else 0):continue
            assert (y,d(c)) not in keys, (a,c)
    print("Order types verified.")
finite_shapes()

# Check the explicit width-11 test, including every original and tagged pair.
def example():
    s=11
    h=(1,2,4,10)
    z=(4,5,7,8,10)
    P=(0,1,2,3)+z
    def greedy(a,b):
        y,p=signature(a,b,s)
        if a==(0,4,10) and b[:2]==(1,2):return z
        c=list(range(p))
        for i,v in zip(a,y):
            if i<p:continue
            while len(c)<i:c.append(max(p+1,c[-1]+1 if c else 0))
            c.append(v)
        return tuple(c)
    B={h}
    while True:
        C={greedy(a,b) for a,b in product(B,repeat=2)}-B
        if not C:break
        B.update(C)
    assert len(B)==123 and z in B
    assert all(tuple(sorted(set(m)))==m and all(0<=i<s for i in m) for m in B)
    for a,b in product(B,repeat=2):
        c=greedy(a,b)
        assert (compose(c,a),d(c))==signature(a,b,s)
        y=compose(a,b)
        assert d(c)==s or len(c)==max(d(c),a[len(y)-1]+1 if y else 0)
    def good(a,r):
        return d(a)==(P+(s,))[d(r)] and compose(a,P)==compose(P,r)
    U=B|{compose(P,r) for r in R if not any(good(a,r) for a in B)}
    assert len(U)==148
    for a in U:
        offers={(compose(c,a),d(c)) for c in U}
        assert all(signature(a,b,s) in offers for b in U)
    L={r:[a for a in U if good(a,r)] for r in R}
    assert all(L.values()) and h in L[A[0]] and L[A[-1]]==[tuple(range(s))]
    for (r,t),vs in D.items():
        for v in vs:
            for a,b in product(L[r],L[t]):
                assert any((compose(c,a),d(c))==signature(a,b,s) for c in L[v])
    print("Width 11 example enlarged from",len(B),"to",len(U))
example()
