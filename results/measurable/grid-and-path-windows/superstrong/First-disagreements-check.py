# Provenance. Imported 2026-12-31. Source: branch cardinals/measurable-grid-and-path-windows, commit c7341864933b, path jobs/2026-12-28-measurable-grid/superstrong/First-disagreements-check.py in the project's private working repository.
# Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Check binary rows and two elementary controls for small sizes."""
from itertools import permutations
from math import lcm

def d(x,y):
    assert x!=y
    return ((x^y)&-(x^y)).bit_length()-1

def profile(rows):
    n=len(rows)
    assert len(set(rows))==n and all(0<=x<1<<n for x in rows)
    return profile_maps([[d(x,y) if x!=y else a for y in rows] for a,x in enumerate(rows)])

def profile_maps(maps):
    h=0
    periods=set()
    R=M=1
    for a,f in enumerate(maps):
        for t in range(len(f)):
            orbit=[]
            while t not in orbit:
                orbit.append(t)
                t=f[t]
            k=orbit.index(t)
            periods.add(len(orbit)-k)
            h=max(h,k)
            if t==a:
                R=max(R,len(orbit))
                if orbit[0]==max(orbit): M=max(M,len(orbit))
    return h,periods,lcm(*periods),R,M

def extension_profile(A):
    # New rows can be listed in any order. Outputs (except diagonal
    # fixed points) lie in A, and any 2-cycle or longer lies in A.
    m=len(A)
    B=A+[x for x in range(1<<m) if x not in A]
    return profile(B)

def verify(m):
    count=0
    stopped=None
    for B in permutations(range(1,1<<m),m-1):
        A=[0]+list(B)
        # Simultaneously flipping a column makes row 0 all zero.
        h,p,k,R,M=profile(A)
        g,q,l,S,N=extension_profile(A)
        assert S==R+1 and N==S and max(q)==M
        assert h<g and p<=q and l%k==0
        if k==l:
            count+=1
            if stopped is None: stopped=(A,h,p,g,q)
    print('size',m,'unchanged periods',count,'example',stopped)

if __name__=='__main__':
    for i in range(1,5):
        verify(i)
    rows=[0]
    for _ in range(5):
        print('canonical order',len(rows),profile(rows))
        if len(rows)>=16: break
        rows=list(range(1<<len(rows)))
