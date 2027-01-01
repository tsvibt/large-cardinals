# Provenance. Imported 2026-12-31. Source: branch cardinals/star-histories, commit 5d222c142e0f, path jobs/2026-12-26-star-histories/background/check-star-histories.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for star-histories.md. Python 3.11+, standard library.
Enumerate whole marked cubes. No closed-form matching is used by solve().
"""
from itertools import combinations, product
from functools import lru_cache
from math import comb


@lru_cache(None)
def key(w):
    return max(w), len(set(w)) != 1, w


@lru_cache(None)
def role(w):
    k = len(w)
    h = max(w)
    if min(w) == h or all(x<y for x,y in zip(w,w[1:])):
        return 'P'
    if w[0]<h and w[1:]==(h,)*(k-1):
        return 'Q'
    if w[0]==h and w[1]<h and w[1:]==(w[1],)*(k-1):
        return 'C'
    zs = w[1:-1]
    if w[-1]==h and w[0]<h and max(zs)<w[0] and all(x<y for x,y in zip(zs,zs[1:])):
        return 'D'
    if w[0]<w[2]<h and w[1]==h and w[3:]==(w[0],)*(k-3):
        return 'T'
    return '-'


def allowed(x,y):
    if max(y)>=max(x): return False
    t, b = role(x), role(y)
    if t=='Q': return b=='P'
    if t=='C': return b=='P' and max(y)<x[1]
    if t in ('D','T'): return b=='C' and y[1]==x[0]
    return False


def solve(board, stars=True):
    incoming, parent = {}, {}
    pool = []
    for x in sorted(board,key=key):
        h = max(x)
        if role(x) not in ('P','-'):
            for z in pool:
                if (z,h) not in incoming and allowed(x,z):
                    parent[x]=z
                    incoming[z,h]=x
                    break
        if (x not in parent or not stars) and role(x) in ('P','C'):
            pool.append(x)
    return parent,incoming


def build(k,n,protect=True):
    # Every insertion after w uses its own integer position.
    E, qslot, dslot = [], {}, {}
    pos = 0
    for i in range(n):
        w=pos
        pos+=1
        if i<n-1:
            for seq in combinations(E,k-1):
                qslot[seq+(w,)]=pos
                pos+=1
            for seq in combinations(E,k-2):
                dslot[w,seq]=pos
                pos+=1
        E.append(w)
    E=tuple(E)
    board=set(product(E,repeat=k))
    for P,s in qslot.items():
        for h in E:
            if h>P[-1]: board.add((s,)+(h,)*(k-1))
    for (p,zs),s in dslot.items():
        board.add((s,)+(p,)*(k-1))
        if protect:
            for x in E:
                if x<p: board.add((x,)+(s,)*(k-1))
            for P,x in qslot.items():
                if P[-1]<p: board.add((x,)+(s,)*(k-1))
    assert pos == n + comb(n-1,k) + comb(n-1,k-1)
    return E,board,qslot,dslot,pos


def history(S,k,parent,incoming):
    base=set(product(S,repeat=k))
    words=set(base)
    dates=set(S)
    while True:
        before=len(words)
        for w in tuple(words):
            if w in parent:
                y=parent[w]
                words.add(y)
                dates.add(max(y))
            for h in tuple(dates):
                if (w,h) in incoming:
                    words.add(incoming[w,h])
        if before==len(words): break
    alphabet=tuple(sorted({x for w in words for x in w}))
    ranks={v:i for i,v in enumerate(alphabet)}
    def num(w): return tuple(ranks[v] for v in w)
    data=(num(S),frozenset(num(w) for w in words-base),
          frozenset((num(w),num(parent[w])) for w in words if w in parent))
    return data,alphabet,words


def check_all(E,k,sol):
    comparisons=0
    for r in range(1,len(E)+1):
        bucket=[]
        for S in combinations(E,r):
            a,X,_=history(S,k,*sol)
            for T,b,Y in bucket:
                assert a==b,(S,T)
                cut=min(set(S)^set(T))
                assert tuple(i for i in X if i<cut)==tuple(i for i in Y if i<cut)
                comparisons+=1
            bucket.append((S,a,X))
    return comparisons


def verify(k,n):
    E,D,F,G,N=build(k,n)
    parent,inv=solve(D)
    assert not set(parent).intersection(parent.values())
    assert history(E,k,parent,inv)[2]==D
    for (p,zs),s in G.items():
        C=(s,)+(p,)*(k-1)
        assert C not in parent
        for h in E:
            if h>p: assert parent[(p,)+zs+(h,)]==C
        for P in product([x for x in E if x<p], repeat=k):
            if role(P)=='P':
                assert inv[P,s]==(F.get(P,P[0]),)+(s,)*(k-1)
    for p,t,h in combinations(E,3):
        assert parent[(p,h,t)+(p,)*(k-3)]==(t,)+(p,)*(k-1)
    guards=sum(comb(i,k-2)*(i+comb(i,k)) for i in range(n-1))
    assert len(D)==n**k+comb(n,k+1)+comb(n-1,k-1)+guards
    count=check_all(E,k,(parent,inv))
    A,W,*_=build(k,n,False)
    assert E==A and len(W)==len(D)-guards
    # Ordinary reuse can send every extra C to the same early place.
    small=W|{(-1,)*k}|{(-1,)+(h,)*(k-1) for h in E}
    assert check_all(E,k,solve(small,False))==count
    if G:
        sol=solve(W)
        assert all((s,)+(p,)*(k-1) in sol[0] for (p,z),s in G.items())
    print(f'k={k} n={n}: {N} letters, {len(D)} words incl {guards} extra guards, '
          f'{count} comparisons per mode')


def binary(n):
    # Bitmask letters. The top mark is also the omitted all-lower bitmask.
    top=(1<<(n-1))-1
    E=tuple(1<<i for i in range(n-1))+(top,)
    words=set(product(E,repeat=2))
    for h in E:
        words.update((s,h) for s in range(1,h))
    # Ordinary reuse. Diagonals do not apply. Increasing pairs may host.
    parent={}
    inv={}
    for h in E:
        left=sorted(x for x in words if x[0]<x[1]==h)
        right=sorted((x for x in words if x[0]<=x[1]<h),key=key)
        for a,b in zip(left,right):
            parent[a]=b
            inv[b,h]=a
    for s in range(1,top):
        g=1<<(s.bit_length()-1)
        assert parent[s,top]==((s-g or g),g)
    return check_all(E,2,(parent,inv))


def nand_solve(board):
    """The two-letter rule of section 5, independent of any circuit."""
    centers, parent, inv = [], {}, {}
    for a in sorted(board,key=key):
        h=max(a)
        for b in centers:
            if max(b)>=h or (b,h) in inv: continue
            if a[0]<a[1]:
                ok=(b[0]>b[1] and b[0]==a[0]) or b[0]==b[1]>a[0]
            elif a[0]>a[1]:
                ok=b[0]==b[1]==a[1]
            else: ok=False
            if ok:
                parent[a],inv[b,h]=b,a
                break
        else:
            centers.append(a)
    return parent,inv


def nand_checks():
    from random import Random
    rng=Random(321)
    signals=0
    for trial in range(100):
        D={(1,1)}
        values={}
        dates=[]
        h=2
        for b in [False,True]+[bool(rng.randrange(2)) for _ in range(3)]:
            values[h,int(not b)]=b
            dates.append(h)
            h+=1
        for layer in range(6):
            d=h
            D.add((d,d))
            h+=1
            old={x:v for (x,t),v in values.items() if x in dates}
            new=[]
            for i in range(6):
                left,right=rng.choices(dates,k=2)
                D.update({(left,h),(right,h)})
                values[h,d]=not (old[left] and old[right])
                new.append(h)
                h+=1
            dates=new
        D.update(values)
        parent,inv=nand_solve(D)
        assert all((z not in parent)==b for z,b in values.items())
        signals+=len(values)
    ncomp=0
    for n in range(3,9):
        E=tuple(range(1,n+1))
        D=set(product(E,repeat=2)) | {(v,0) for v in E}
        ncomp+=check_all(E,2,nand_solve(D))
        full=nand_solve(set(product(range(n),repeat=2)))[0]
        assert (0,1) not in full and full[0,2]==(1,1)
    print('NAND signals checked:',signals,'history comparisons:',ncomp)


if __name__=='__main__':
    if not __debug__: raise SystemExit('Enable assertions.')
    for k,n in [(3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(5,6)]:
        verify(k,n)
    print('Ordinary reuse, comparisons by n:',
          {n:binary(n) for n in range(3,10)})
    nand_checks()
