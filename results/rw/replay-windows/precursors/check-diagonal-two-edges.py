# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/precursors/check-diagonal-two-edges.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Checks for diagonal-two-edges.md. Python 3, run with assertions enabled."""
from itertools import product
from functools import lru_cache

def path(k, pos, side, a, b=0):
    # pos = type, owner, digit, L, d
    kind, owner, n, L, d = pos
    if side == owner and a == n:
        return ()
    if kind == 'flat':
        return (k,k) if side == owner else (k,)
    if side == 'R':
        return (0,) if owner == 'B' else (0,d)
    if kind == 'root':
        return (L,) if owner == 'R' and max(a,b) >= L else (k,k)
    if a < L:
        return (k,k)
    return (d,d) if owner == 'B' else (d,)

def cut(p,m):
    if not p or p[0]>m: return ()
    return p if len(p)==1 or p[1]<=m else p[:1]

def passes(p,q,m,f0=None,last=False):
    # The second image, when required, always has a free address.
    s=cut(p,m)
    if len(s)>len(q): return False
    if s and s[0]==0:
        if last and q[0]>=m: return False
        if f0 is not None and f0!=q[0]: return False
    return True

@lru_cache(None)
def final(k,N,y,i,z,m):
    q=path(k,y,'B' if i=='R' else 'R',*z)
    return any(passes(path(k,y,i,a,b),q,m,last=True)
               for a in range(m) for b in (0,N))

def flags(k,N):
    for j in range(N):
        yield ('flat','B',j,k,k),('flat','R',j+1,k,k),None,None
        for L in range(k+1,j+1):
            yield (('root','B',j,L,L),('root','R',j+1,L,L),
                   ('root','B',L,L,L),('flat','R',L,k,k))
            for d in range(L+1,j):
                yield (('child','B',j,L,d),('child','R',j+1,L,d),
                       ('root','B',d,L,L),('root','R',d+1,L,L))

def verify_local(k,N):
    digits=range(N+1)
    nb=nr=ny=0
    pairs=list(flags(k,N))
    for B,R,ba,ra in pairs:
        kind,_,j,L,d=B
        n=j+1
        for m in range(k,N+1):
            for z in product(digits,repeat=2):
                if ba is not None and m<=ba[2]:
                    assert not final(k,N,ba,'B',z,m)
                    ny+=1
                if ra is not None and (kind=='root' or max(z)>=L) and m<=ra[2]:
                    assert not final(k,N,ra,'R',z,m)
                    ny+=1
                if kind=='flat' and m<=n:
                    assert not final(k,N,R,'R',z,m)
                    ny+=1
            if ba is None or m>ba[2]:
                for p in range(N):
                    if not passes(path(k,B,'B',p),path(k,B,'R',0),m):
                        continue
                    w=min(n,p+1)
                    for a in digits:
                        assert not passes(path(k,R,'B',a),path(k,R,'R',w),m)
                        nb+=1
            w=L if ra is not None else 0
            for a,t in product(digits,repeat=2):
                if a==n: continue
                if passes(path(k,R,'R',a),path(k,R,'B',w),m,t):
                    assert ra is not None and not final(k,N,ra,'R',(a,t),m)
                nr+=1
        for B2,_,_,_ in pairs:
            if B2[2]==n:
                assert all(cut(path(k,B2,'R',a),k) for a in digits)
                assert not final(k,N,B2,'R',(n,0),k)
    final.cache_clear()
    return nb,nr,ny

def timing(k,N):
    # Compare observations for every word and every public route type.
    def prefix(pos,b):
        kind,o,n,L,d=pos
        if b<k: return (kind=='flat',)
        if kind=='flat' or b>=d: return pos
        if b<L: return ('block',L)
        return ('child',L,d)
    records={}
    for pair in flags(k,N):
        for pos in pair[:2]:
            for i,a,t in product('BR',range(N+1),range(N+1)):
                p=path(k,pos,i,a,t)
                for e in range(1,N+1):
                    w=(a,t)[:e]
                    b=max(e,*w)
                    key=(prefix(pos,b),w,e,i)
                    value=cut(p,e)
                    assert records.setdefault(key,value)==value
    return len(records)

def play_types():
    # z = zero height, c = cheap minimum on the menu, r = boundary
    # minimum, a = best cheap feeder height for arbitrarily late cuts.
    types=[(z,c,r,a) for z,c,r,a in product(range(3),repeat=4) if a<=c<=z]
    count=0
    for x,y in product(types,repeat=2):
        ok=any(min(c,r)<=min(d,s) and a<=w
               for (z,c,r,a),(w,d,s,h) in ((x,y),(y,x)))
        assert (not ok)==any(a==2 and r==0 and w==d==1 and s>=1
                             for (z,c,r,a),(w,d,s,h) in ((x,y),(y,x)))
        count+=1
    return count

def schedule(k,N,J):
    # Replace J by small widths, truncate and make the final pair flat.
    entries={j:('flat',()) for j in range(k+1)}
    L=k+1
    for _ in range(J(k)):
        if L>=N: break
        entries[L]=('root',(L,))
        d=L+1
        for _ in range(J(L)):
            if d>=N: break
            entries[d]=('root',(L,))
            for i in range(d+1,min(N,d+1+J(d))):
                entries[i]=('child',(L,d))
            d+=1+J(d)
        if d<N: entries[d]=('flat',())
        L=d+1
    U=min(L,N)
    entries[U-1]=('flat',())
    assert sorted(entries)==list(range(U))
    for j,(kind,route) in entries.items():
        if route:
            assert entries[route[0]-1][0]=='flat'
        if kind=='child':
            assert entries[route[1]][0]=='root' and route[1]<j

if __name__=='__main__':
    assert __debug__
    print('ordered height profiles',play_types())
    checks=[verify_local(k,N) for N in range(3,12) for k in range(2,N)]
    print('Blue center, Red center, terminal',*[sum(xs) for xs in zip(*checks)])
    print('timing classes',sum(timing(k,10) for k in range(2,10)))
    count=0
    for k in range(2,9):
        for N in range(k+1,201):
            for j in (lambda n:1,lambda n:2,lambda n:n,lambda n:n%5+1):
                schedule(k,N,j)
                count+=1
    print('toy schedules',count)
    for k in range(2,501):
        assert k+1+2**(4*k)<=2**(4*k*k-3)
        assert 1+2*2**(4*k)<=2**(8*k-5)
    print('clock inequalities checked through 500')

