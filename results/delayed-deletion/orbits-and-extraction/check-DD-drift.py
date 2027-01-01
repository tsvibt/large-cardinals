# Provenance. Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/check-DD-drift.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite audits for DD-drift.md. Run with python3, without -O.

In the point samples, U*j+k encodes omega*j+k, with all offsets below U.
D encodes omega^2. This is an encoding of sampled ordinals, not a finite DD
board. The small projected monoid and the final gap test are exhaustive.
"""
from itertools import product, combinations
from bisect import bisect_left
from functools import cache
from dataclasses import dataclass

if not __debug__:
    raise RuntimeError("assertions required")
U = 10**9
D = 10**30
S = D+1
X, Y = 3, 5
T = 10
numbers = range(7, T+1)

def alpha(i):
    if i < 2: return (X,Y)[i]
    if i < U: return U*(i-1)
    return D if i == U else S

Z, V = alpha(X), alpha(Y)
def weight(i):
    return T-Y if i in (1,Y) else T*(T-Y) if i>=7 else 1

def block(v):
    if v < X: return None
    if v < Y: return 0
    if v < U: return 1
    if v < D: return 1+v//U
    return U if v==D else S

def lift(g,v):
    i = block(v)
    if i is None or i==S: return v
    j = g(i)
    if j>U: return S
    h = v-alpha(i)
    if j==U: return D if h==0 else S
    assert j>=i and weight(j)%weight(i)==0
    offset = h*(weight(j)//weight(i))
    assert 0<=offset<U and alpha(j)+offset<alpha(j+1)
    return alpha(j)+offset

@dataclass(frozen=True)
class Mask:
    name: str
    a: int
    stop: int
    tail: object
    n: int=0
    t: int=0
    def __call__(self,i):
        if i<self.a: return i
        if i>=self.stop: return S
        return self.tail(i)

one = Mask('I',S,S,None)
def cut(p): return Mask('P',p,p,None)
def short(n): return Mask('J',1,2,lambda i:n,n)
def b(n): return Mask('B',0,3,lambda i:(1,n,U)[i],n)
def d(n,t):
    return Mask('D',X,U+1,lambda i:Y if i==X else t if i==X+1 else
                alpha(n)+t*(i-Y) if i<U else D,n,t)
A = Mask('A',0,U+1,alpha)
E = Mask('E',X,U+1,lambda i:Z+i-X if i<Y else
         V+i-Y if i<U else D)
def kj(n): return Mask('K',Y,U,lambda i:alpha(n)+T*(i-Y))
def kpair(f,g):
    return Mask('K',Y,f.t+1,lambda i:alpha(f.n)+i-Y if i<f.t else f(g.t))
def he(g): return Mask('H',Z,Z+2,lambda v:V if v==Z else E(g.t))
def ha(g): return Mask('H',Z,V,lambda v:V+(T-Y)*(v-Z) if v<Z+U else
                        alpha(g.t)+T*(T-Y)*(v-Z-U))
def mul(f,g): return Mask('word',min(f.a,g.a),S,lambda i:f(g(i)))

def reply(f,g):
    if f==one: return g
    if g==one or f(g.a)==S: return one
    if f.name=='P': return mul(f,g)
    if g.name=='P': return cut(f(g.a))
    if g.a<f.a and f(g(f.a))==S: return mul(f,g)
    if f.name=='A':
        if g.name=='A': return E
        if g.name=='B': return d(g.n,T)
        if g.name=='J': return kj(g.n)
        if g.name=='D': return ha(g)
    if f.name=='B' and g.name=='B': return short(f.n)
    if f.name=='D' and g.name=='D': return kpair(f,g)
    if f.name=='E' and g.name=='D': return he(g)
    return cut(f(g.a))

def generator_audit():
    ds = [d(n,t) for n in numbers for t in numbers if n<=t]
    masks = [A,E,one]+ds+[b(n) for n in numbers]+[short(n) for n in numbers]
    masks += [kj(n) for n in numbers]+[ha(g) for g in ds]+[he(g) for g in ds]
    masks += [kpair(f,g) for f,g in product(ds,repeat=2)]
    positions = list(range(21))+[U*j+k for j in range(1,14)
                                 for k in (0,1,2,3,4,5,11,103)]+[D,S]
    masks += [cut(u) for u in positions[::3]]
    for f in masks:
        vals = [f(i) for i in positions]
        assert all(a<b or a==b==S for a,b in zip(vals,vals[1:]))
        assert f(f.a)>f.a or f.a==S
        v=f.a
        for _ in range(6): v=f(v)
        assert v==S
        r=reply(A,f)
        for i in positions: assert r(i)==lift(f,i),(f,i,r(i),lift(f,i))
    for f,g in product(masks,repeat=2):
        r=reply(f,g)
        assert r.a==f(g.a),(f,g,r)
        assert all(r(f(i))==f(g(i)) for i in positions),(f,g,r)
        if f.a==g.a==X and f.name==g.name=='D':
            assert r(f(X+1))==f(g(X+1)) and r(f(Y))==S
    print(len(masks)**2,"ordered generator pairs at",len(positions),"sampled points")

def projected_audit():
    # On [0,omega+1), entries larger than omega are deleted. None of
    # these projections has visible values at infinite inputs, except 1.
    seed={(X,Y,U), (0,1,2)}
    for n in numbers:
        seed.update({(1,n,U),(0,n),(0,1,2,Y,n)})
    seed.update(tuple(range(i)) for i in range(T+2))
    def comp(f,g): return tuple(f[i] for i in g if i<len(f))
    mon=set(seed)
    while True:
        new=mon|{comp(f,g) for f in mon for g in seed}
        if new==mon: break
        mon=new
    def val(f,i): return f[i] if i<len(f) else S
    @cache
    def lifted(f,v): return lift(lambda i:val(f,i),v)
    points = list(range(20))+[alpha(j)+k for j in range(2,T+3)
                              for k in (0,1,3,31,200)]+[D,S]
    for f in mon:
        for i in list(range(T+3))+[U]:
            assert lifted(f,alpha(i))==alpha(val(f,i))
            target = alpha(bisect_left(f,i))
            assert lifted(f,target)>=alpha(i)
            assert all(lifted(f,v)<alpha(i) for v in points if v<target)
    for f,g in product(mon,repeat=2):
        h=comp(f,g)
        assert h in mon
        assert all(lifted(f,lifted(g,v))==lifted(h,v) for v in points)
        k=next((i for i in range(max(len(f),len(g))) if val(f,i)!=val(g,i)),S)
        expected=alpha(min(val(f,k),val(g,k)))
        assert all(lifted(f,v)==lifted(g,v) for v in points if v<alpha(k))
        assert min(lifted(f,alpha(k)),lifted(g,alpha(k)))==expected
    print(len(mon),"projected right actions,",len(mon)**2,"products and comparisons")

def finite_gap_audit(n):
    # The inverse cut at F(j+1) forces the gap comparison, including for
    # partial answers. Check every local instance at a small finite width.
    masks=[p for m in range(n+1) for p in combinations(range(n),m)]
    def v(f,i): return f[i] if i<len(f) else n
    count=0
    for f,g in product(masks,repeat=2):
        for i,j in enumerate(g):
            if j+1>=len(f): continue
            assert bisect_left(g,j+1)==i+1
            for h in masks:
                if v(h,f[i])!=f[j] or bisect_left(h,f[j+1])!=f[i+1]: continue
                count+=1
                assert f[i+1]-f[i]<=f[j+1]-f[j]
    print(count,"finite gap instances at width",n)

if __name__=='__main__':
    generator_audit()
    projected_audit()
    finite_gap_audit(7)
