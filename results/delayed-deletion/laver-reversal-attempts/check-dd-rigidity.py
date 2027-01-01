# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/check-dd-rigidity.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Python 3.9+, no dependencies. Finite checks for dd-rigidity.md."""
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")

def d(a):
    return next((i for i, x in enumerate(a) if x != i), len(a))

def compose(a, b):
    return tuple(a[x] for x in b if x < len(a))

def board(s, exceptional):
    h = (1, 2, 4, s-1)
    x = (4, 5, 6, 8, 10, 11)
    def answer(a, b):
        if exceptional:
            if (a,b) == ((0,1,4),(0,2)):
                return (0,4,10)
            if (a,b) == ((0,4,10),(1,2)):
                return x
        t = compose(a,b)
        p = a[d(b)] if d(b)<len(a) else s
        c = list(range(p))
        for j, y in zip(a,t):
            if j >= p:
                while len(c)<j:
                    c.append(max(p+1, c[-1]+1 if c else 0))
                c.append(y)
        return tuple(c)
    B = {h}
    while True:
        new = {answer(a,b) for a,b in product(B, repeat=2)} - B
        if not new:
            break
        for a in new:
            assert a == tuple(sorted(set(a))) and all(0<=i<s for i in a)
        B |= new
    for a,b in product(B,repeat=2):
        c = answer(a,b)
        ab = compose(a,b)
        assert c in B and compose(c,a) == ab
        assert d(c) == min(set(a)-set(ab),default=s)
        if not exceptional:
            assert len(c) == max(d(c), a[len(ab)-1]+1 if ab else 0)
            assert ab in B
    if exceptional:
        assert x in B and len(B)==220
        assert x[5]-x[4] < x[3]-x[2]
    else:
        assert len(B)==116 and all(tuple(range(i)) in B for i in range(s+1))
    print("Width",s,"masks",len(B),"verified pairs",len(B)**2)
    return B

def v(a):
    return (a & -a).bit_length()-1

def table(n):
    N=1<<n
    R=[None]*(N+1)
    R[N]=list(range(1,N+1))
    def star(a,b):
        return R[a][(b-1)%len(R[a])]
    def dot(a,b):
        return (star(a,b+1)-2)%N+1
    for a in range(N-1,0,-1):
        r=[a+1]
        while r[-1]!=N:
            assert r[-1]>a and len(r)<N
            r.append(star(r[-1],a+1))
        R[a]=r
    def cut(j):
        return N-2**j if j<n else N
    def probe(j):
        return (cut(j)-2)%N+1
    J={}
    for a in range(1,N+1):
        J[a]=tuple(v(star(a,1<<j)) for j in range(n) if star(a,1<<j)!=N)
        assert d(J[a])==v(a)
        assert (star(a,a)==N) == (a==cut(v(a)))
        for j in range(n+1):
            u=J[a][j] if j<len(J[a]) else n
            assert star(a,cut(j)) == cut(u)
            assert dot(a,probe(j)) == probe(u)
    a=1
    orbit=[0]
    while True:
        orbit.append(v(a+1))
        if a==N-1:
            break
        b=star(1,a)
        c=star(b,1)
        assert v(b)==1 and v(c)==0
        assert dot(b,1)==dot(1,a) and dot(c,b)==dot(b,1)
        assert v(c+1)==(J[1][v(a+1)] if v(a+1)<len(J[1]) else n)
        assert v(c+1)>v(a+1)
        a=c
    print("Level",n,"orbit including saturation",orbit)
    return J

if __name__=="__main__":
    B=board(9,False)
    board(12,True)
    for n in range(1,11):
        J=table(n)
        if n==9:
            assert J[1]==(1,2,4,8)
            assert J[12][:4]==(0,1,4,5)
            for j,i in enumerate((16,48,112)):
                assert J[i][4:6]==(5+j,6+j)
            C=set(J.values())
            assert B<C and len(C)==141 and J[12] not in B
            print("Missing at width 9",len(C-B))
