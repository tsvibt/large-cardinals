# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/check-dd-successor.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Checks for dd-successor.md. Standalone Python 3.9+, no packages."""
from itertools import product

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def d(a):
    return next((j for j,x in enumerate(a) if x!=j),len(a))

def hit(a,j,s):
    return a[j] if j<len(a) else s

def comp(a,b):
    return tuple(a[j] for j in b if j<len(a))

def v(x):
    return (x&-x).bit_length()-1

class Table:
    def __init__(self,n):
        N=self.N=2**n
        R=self.rows=[None]*(N+1)
        R[N]=list(range(1,N+1))
        for a in range(N-1,0,-1):
            row=[a+1]
            while row[-1]!=N:
                assert row[-1]>a and len(row)<N
                row.append(self.star(row[-1],a+1))
            assert N%len(row)==0
            R[a]=row
        self.tags=range(1,N+1)
        self.J=[None]+[tuple(v(self.star(i,2**j))
                       for j in range(len(R[i]).bit_length()-1))
                       for i in self.tags]
    def star(self,i,j):
        row=self.rows[i]
        return row[(j-1)%len(row)]
    def dot(self,i,j):
        return (self.star(i,j+1)-2)%self.N+1

def representation(t,F,s):
    for a in t.tags:
        assert tuple(sorted(set(F[a])))==F[a]
        assert all(0<=x<s for x in F[a])
        for b in t.tags:
            c=t.star(a,b)
            assert comp(F[a],F[b])==F[t.dot(a,b)]==comp(F[c],F[a])
            assert d(F[c])==hit(F[a],d(F[b]),s)

def sharp_example():
    codes=[90,89,120,87,82,81,80,79,74,73,72,71,66,65,64,63,
           26,25,56,23,18,17,16,15,10,9,8,7,2,1,0,127]
    F=[None]+[tuple(j for j in range(7) if z>>j&1) for z in codes]
    assert len(set(F[1:]))==32 and F[-1]==tuple(range(7))
    representation(Table(5),F,7)
    f=dict(zip(F[1:],F[2:]+[F[1]]))
    for x,y in product(f,repeat=2):
        assert d(f[x])==hit(x,0,7)
        assert comp(f[comp(x,y)],x)==comp(x,f[y])
    x=0
    for t in (1,3,6,7):
        x=hit(F[1],x,7)
        assert x==t
    print("Width 7. All 1024 pairs and orbit checked.")

def obstruction(n):
    t=Table(n)
    N=t.N
    for r in range(5,n):
        a,b=N-2**r-30,N-52
        assert t.dot(a,3)==N-17==t.dot(N-32,N-49)
        assert t.dot(b,3)==N-49
        assert t.dot(a,10)==N-2**r-18
        assert t.dot(b,10)==N-18==t.dot(N-2**r,N-2**r-18)
        assert t.J[N-2**r-17]==(4,r)
        assert t.J[N-17]==(4,)
        assert t.J[N-2**r-18]==t.J[N-18]==(0,4)
    if n==6:
        for i in [2,12,14,15,46,47]:
            print("Level 6 row",i,t.rows[i])
    if n==9:assert t.J[1]==(1,2,4,8)

def five():
    # Formal values at the five marks and the end. The only extra
    # cases are a point between marks 2 and 3 or between 3 and 4.
    t=Table(5)
    words=[(),(1,),(2,),(3,),(4,)]
    words+=[(4,)+w for w in words[1:4]]
    words+=[(5,)+w for w in words]
    words+=[(6,)+w for w in words]
    words+=[()]
    marks=(0,1,2,4,6,7)
    # Formal u=4, R=6, end=7. Input 3 represents any 2<x<u.
    # Its D-image 5 represents any u<D(x)<R. All primitive
    # actions have the same rule on every point strictly there.
    P=list(range(8))
    base=[None,[1,2,6],[0,2,6],[2,4,6],[0,1,4,5,6],[0,1,2,3,6],P[:6]]
    def value(word,x):
        for j in reversed(word):
            x=hit(base[j],x,7)
        return x
    F=[None]+[tuple(value(w,x) for x in P if value(w,x)<7) for w in words[1:]]
    representation(t,F,7)
    assert F[15]==(6,)
    for i in t.tags:
        assert d(F[i])==marks[v(i)]
        for r in range(6):
            assert hit(F[i],marks[r],7)==marks[hit(t.J[i],r,5)]
    print("The normalized five-mark calculation passed.")

def live_example():
    t=Table(9)
    B=set(t.J[1:])
    s=9
    h=t.J[1]
    R=4
    a=(0,R)
    Kset={u for u in B if d(u)>R}
    choices={z for z in range(R+1,s) if (R,z) in B}|{s}
    def chain(z):
        C=(R,z) if z<s else (R,)
        D=tuple(range(R))+((z,) if z<s else ())
        m=[a,C,D]
        for i in range(1,16):
            u=tuple(x for x in t.J[i] if x<=R)
            m.append(comp(D,u))
        m.append(tuple(range(z)))
        return m
    for z in choices:
        X=chain(z)
        assert set(X)<=B
        for b,c in zip(X,X[1:]):
            assert comp(c,b)==comp(b,h)
            assert d(c)==hit(b,0,s)
        for K in Kset:
            V=chain(hit(K,z,s))
            for j in range(19):
                assert comp(V[j],K)==comp(K,X[j])
                if j<18:
                    assert V[j]==comp(K,X[j])
            # Check the repaired step at this particular example.
            b=comp(K,X[18])
            c=comp(b,h)
            assert comp(c,b)==comp(b,h)
            for L in Kset:
                assert comp(comp(L,c),L)==comp(L,c)
    print("Width 9. Choices",sorted(choices),"upper actions",len(Kset))

if __name__=='__main__':
    sharp_example()
    for n in range(6,15):
        obstruction(n)
    print("Alias computations passed at levels 6 through 14.")
    five()
    live_example()
