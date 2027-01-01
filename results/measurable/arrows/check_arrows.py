# Provenance. Imported 2026-12-31. Source: branch cardinals/measurable-prefixes, commit 533829f921a5, path jobs/2026-12-30-measurable-prefixes/check_arrows.py in the project's private working repository.
# Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Checks specific to Arrows.md and OneCube.md. Python 3, no dependencies."""
from itertools import product

def prefix(S,j):
    return S & ((1<<j)-1)

def ge(S,T):
    diff=S^T
    return S==T or bool(S&(diff&-diff))

def alphabets():
    cases=0
    for n in range(5,10):
        for d in range(1,n):
            B=(1<<n)-(1<<d)
            for fixed in (False,True):
                def allowed(T):
                    return bool(prefix(T,d)) or (fixed and T==B)
                Y=[T for T in range(1<<n) if allowed(T)]
                assert len(Y)==(1<<n)-(1<<(n-d))+int(fixed)
                for T in Y:
                    if fixed:
                        assert ge(T,B)
                    for h in range(d+1,n+1):
                        R=prefix(T,h)
                        if ge(prefix(B,h),R):
                            assert fixed and T==B
                        else:
                            assert allowed(R)
                        cases+=1
    return cases

def certificates():
    # A later witness of a longer joint agreement always certifies every
    # earlier tested prefix. Check the actual full sets along small traces.
    checks=0
    for n in range(5,9):
        d=2
        B=(1<<n)-(1<<d)
        candidates=[B,0b1101,0b1101|(1<<(n-1)),0b11101]
        for x,U in product(range(16),range(1<<n)):
            def length(t):
                y,V=t
                return max(j for j in range(n+1)
                           if prefix(x,2*j)==prefix(y,2*j)
                           and prefix(U,j)==prefix(V,j))
            pairs=[(0,B),(1,candidates[1]),(2,candidates[2]),(1,candidates[3])]
            y,S=max(pairs,key=length)
            for z,V in pairs:
                j=length((z,V))
                assert prefix(x,2*j)==prefix(y,2*j)
                assert prefix(U,j)==prefix(S,j)
                checks+=1
    return checks

def one_cube():
    # Test both splitting parities. At n=4 full enumeration is large.
    # A full strategy on reachable prefixes is determined by 15 bits
    # for parity zero and 30 for parity one. Generate all sets for n=2,3
    # instead, then test a larger deterministic sample at n=4,5.
    count=0
    for n,p in product([2,3,4,5],[0,1]):
        r=n//2
        size=((1<<n)-1)*(1+p)
        seeds=range(1<<size) if n<=3 else [i*0x9e3779b97f4a7c15 for i in range(256)]
        for seed in seeds:
            C=[0]
            for i in range(1,2*n+1):
                if i%2==p:
                    C=C+[x|(1<<(i-1)) for x in C]
                else:
                    C=[x|(((seed>>j)&1)<<(i-1)) for j,x in enumerate(C)]
                    seed >>= len(C)
            assert len(C)==1<<n
            images={(prefix(x,2*r),sum(((x>>(2*(n-j)-p-1))&1)<<j
                                      for j in range(r))) for x in C}
            assert len({x for x,_ in images})==1<<r
            assert len(images)==1<<(2*r)
            count+=1
    return count

if __name__=='__main__':
    print('alphabets',alphabets())
    print('joint prefixes',certificates())
    print('two-ended readings',one_cube())

