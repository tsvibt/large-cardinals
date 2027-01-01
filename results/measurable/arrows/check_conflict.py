# Provenance. Imported 2026-12-31. Source: branch cardinals/measurable-prefixes, commit 533829f921a5, path jobs/2026-12-30-measurable-prefixes/check_conflict.py in the project's private working repository.
# Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Exhaustive local checks for the single-family reduction; Python 3."""
from itertools import combinations, product

def cut(S,j):
    return S & ((1<<j)-1)

def join(S,T):
    bit = (S^T) & -(S^T)
    return S if S&bit else T

def check_rank():
    # The root B forces a genuine selection. A shorter initial interval
    # with extra omissions cannot be a selection in any projected test.
    root=projected=0
    for n in range(4,10):
        for d in range(1,n+1):
            B=(1<<n)-(1<<d)
            for h,U in product(range(4,n+1),range(1<<n)):
                m=cut(U,h).bit_count()
                if m<4: continue
                left,right=join(U,cut(B,m)),join(U,cut(B,h))
                if left==right: assert left==U
                root+=1
                for w in range(d+1,n+1):
                    if m>=w and cut(U,h)==cut((1<<n)-(1<<w),h):
                        assert left!=right
                        projected+=1
    return root,projected

def check_fillers():
    # Among every 4 rows of the 4-bit cube (and 5 rows of the 5-bit cube),
    # every nonhomogeneous set has a mixed triangle through a fixed row.
    tests=0
    def parity(x,y): return ((x^y)&-(x^y)).bit_length()%2
    for m in (4,5):
        for R in combinations(range(1<<m),m):
            if len({parity(x,y) for x,y in combinations(R,2)})==2:
                assert any(len({parity(R[0],x),parity(R[0],y),parity(x,y)})==2
                           for x,y in combinations(R[1:],2))
            tests+=1
    return tests

def check_clock():
    # All two-answer traces at a root. Illegal answers already fail alone.
    tests=0
    for k in range(4,7):
        for n in range(k,14):
            B=(1<<n)-(1<<k)
            def levels(t,i):
                T=3+(1<<(t-1))
                return {h for h in range(1,n+1)
                        if (m:=cut(B,h).bit_count())>=k
                        and join(B,cut(T,h))==join(B,cut(T,m))==(T if i else 3)}
            L={(t,i):levels(t,i) for t in range(4,n+1) for i in range(2)}
            for choices in product(range(2),repeat=n-3):
                if 0 in choices:
                    r=choices.index(0)+4
                    if r==4: assert not L[r,0]
                    else: assert not L[r-1,1]&L[r,0]
                else: assert not L[n,1]
                tests+=1
    return tests

if __name__=='__main__':
    print('root and projected tests',check_rank())
    print('mixed-row tests',check_fillers())
    print('clock tests',check_clock())
