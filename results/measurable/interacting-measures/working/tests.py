# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/working/tests.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
from functools import cache
from itertools import product
def root(b): return ((),b)
def box(t): return (t,)
unit=root(())
one=(unit,)
two=(unit,unit)
@cache
def visible(i,f):
    return frozenset().union(*(({g} | visible(i,g)) for j,g in f if j>=i))
@cache
def accept(t):
    i,f=t
    return all(g<f for g in visible(i,f)) 
@cache
def clean_f(f,base=False):
    return all((not base or not i) and clean_f(i,True) and clean_f(g) and accept((i,g)) for i,g in f) and all(x>=y for x,y in zip(f,f[1:]))
@cache
def size(f): return sum(1+size(i)+size(g) for i,g in f)
@cache
def forests(n,base):
    if not n:return [()]
    out=[]
    for k in range(1,n+1):
        for j in range(1 if base else k):
            for a,g in product(forests(j,True),forests(k-1-j,False)):
                t=a,g
                if not accept(t):continue
                for tail in forests(n-k,base):
                    if not tail or tail[0]<=t:out.append((t,)+tail)
    return sorted(out)
def gen(n):
    for k in range(n+1):
        yield from forests(k, True)
def expand(f,d):
    return tuple((i,g+(unit,)*d) for i,g in f)
def string(f):return ''.join(('('+string(b)+')' if not i else '['+string(i)+'|'+string(b)+']') for i,b in f) or '0'
def depth(f):return max([max(1+depth(i),depth(g)) for i,g in f]+[0])
v=(one,((one,()),))
def ex(m,n):
    T=(one,(root((v,)*n),))
    return root((v,)*m+(T,))
if __name__=='__main__':
    for m,n in product(range(8),repeat=2):
        t=ex(m,n)
        assert clean_f(t[1]) and clean_f((t,)) == (n<=m)
    print('n  all  base  cumul')
    for n in range(10):
        S=forests(n,False)
        T=forests(n,True)
        print(n,len(S),len(T),len(list(gen(n))))
        assert all(clean_f(t) and size(t)==n for t in S)
        assert all(clean_f(t,True) and size(t)==n for t in T)
    X=sorted(gen(9))
    assert len(X)==len(set(X))
    assert list(map(depth,X))==sorted(map(depth,X))
    for f in X:
        todo=list(f)
        while todo:
            i,g=todo.pop()
            if i:assert i<f
            todo+=g
    for d in [1,2,4]:
        Y=[expand(f,d) for f in X]
        assert all(clean_f(t,True) for t in Y)
        assert all(a<b for a,b in zip(Y,Y[1:]))
    for n in range(1,7):
        f=max(gen(n))
        print('start',n,string(f))
        for k in range(n+1,min(n+4,10)):
            f=max((b for b in gen(k) if b<f),default=None)
            if f is None:break
            print(k,string(f))
