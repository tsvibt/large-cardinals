# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/check-filtering.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite tests for filtering-and-flipping.md. Python 3.10+, standard library.
Default Laver level 18. Run with a smaller level to reduce memory use.
Each column of a bit matrix is stored with row 0 as the low bit.
"""
from math import factorial
from itertools import product
from functools import cache
import sys


def diff(v):
    return [v[0]] + [b-a for a,b in zip(v,v[1:])]


def empty_counts(s, lengths):
    # s rows after filtering down from the last, lengths = d1,...,d_(r+h)
    v=lengths[s-1:]
    for _ in range(s):
        v=diff(v)
    return v


def suffix_pad(r,L):
    # Start with a zero block. Each subsequent block filters to its predecessor.
    assert min(L)>=0
    if not r or len(L)==1:
        return [[0]*a for a in L]
    A=suffix_pad(r-1,L[:-1])
    B=suffix_pad(r-1,diff(L))
    return [B[0]]+[[x|(1<<(r-1)) for x in a]+b for a,b in zip(A,B[1:])]


def build(r,L):
    # Initial r gaps, then h block lengths.
    if r==1:
        return [[0]*L[0]]+[[1]*a+[0]*(b-a) for a,b in zip(L,L[1:])]
    A=build(r-1,L[:-1])
    B=suffix_pad(r-1,diff(L[r-1:]))
    C=[[x|(1<<(r-1)) for x in a] for a in A]
    return [a+b for a,b in zip(C,B)]


def check(r,L,blocks):
    h=len(L)-r
    for s in range(r,0,-1):
        W=[]
        prev=0
        E=empty_counts(s,L)
        for t,b in enumerate(blocks):
            W+=b
            assert len(W)==sum(L[:s+t])
            assert b.count(0)==E[t]
            for i in range(s):
                filtered=[x&(-2<<i) for x in W if x>>i&1]
                if t==0:
                    n=sum(L[:i])
                    assert [x>>i&1 for x in W]==[1]*n+[0]*(len(W)-n)
                else:
                    assert filtered==[x&(-2<<i) for x in W[:prev]]
            prev=len(W)
        if s>1:
            blocks=[[x^(1<<(s-1)) for x in b if x>>(s-1)&1] for b in blocks]


def lifts(r,w,first=False):
    # Exact finite search on a specified ordered layer.
    tasks=[tuple(x&(-2<<i) for x in w if not first or not x>>i&1) for i in range(r)]
    @cache
    def rec(pos):
        if all(p==len(v) for p,v in zip(pos,tasks)):
            return ()
        for i,v in enumerate(tasks):
            if pos[i]==len(v):
                continue
            col=v[pos[i]]|(1<<i)
            if all(not col>>j&1 or (pos[j]<len(tasks[j]) and
                       tasks[j][pos[j]]==col&(-2<<j)) for j in range(i+1,r)):
                tail=rec(tuple(p+(col>>j&1) for j,p in enumerate(pos)))
                if tail is not None:
                    return (col,)+tail
        return None
    return rec((0,)*r)


def verify():
    assert lifts(4,[0,8,12,4]) is None
    assert lifts(4,[8,0,12,4]) is not None
    tested=0
    for r in range(2,5):
        for L in product(range(1,5),repeat=r):
            W=[(1<<r)-(2<<i) for i,v in enumerate(L) for _ in range(v)]
            ok=all(L[i]>=i*L[i-1] for i in range(1,r))
            assert (lifts(r,W,True) is not None)==ok
            tested+=1
    print('Ordered obstruction and reordered witness verified. First-block searches:',tested)
    for r in range(1,8):
        L=[factorial(i) for i in range(9)]
        check(r,L,build(r,L))
    count=0
    for L in product(range(1,8),repeat=5):
        for r in (1,2,3,4):
            if all(min(empty_counts(s,L)[:6-r])>=0 for s in range(1,r+1)):
                check(r,L,build(r,L))
                count+=1
    print('Verified factorial examples and',count,'other constructions with all last-row restrictions.')


def laver(s):
    # Row a is stored for one period, with zero in position 0.
    m=1<<s
    rows=[None]*m
    rows[0]=range(m)
    for a in range(m-1,0,-1):
        row=[0]
        x=(a+1)%m
        while x:
            row.append(x)
            t=rows[x]
            x=t[(a+1)%len(t)]
        rows[a]=row
    # Each period doubling is an output valuation in this row.
    vals=[tuple((z&-z).bit_length()-1 for j in range(len(t).bit_length()-1)
                for z in [t[1<<j]]) for t in rows]
    masks=[sum(1<<i for i in v) for v in vals]
    assert all(all(x<y for x,y in zip(v,v[1:])) for v in vals)
    # Compare each action with its self-product where the first is visible.
    for a,t in enumerate(rows):
        w=vals[t[a%len(t)]]
        for i,y in enumerate(vals[a]):
            z=w[i] if i<len(w) else s
            assert (z==y)==bool(masks[a]>>i&1)
            assert z<=y
    # A direct check on every ordered product up to 2^9. At larger
    # levels it suffices to take b modulo the period of a.
    cases=0
    for a,t in enumerate(rows):
        q=len(t)
        for b in range(m if s<=9 else q):
            d=t[b%q]
            filtered=sum(((masks[d]>>v)&1)<<j for j,v in enumerate(vals[a]))
            assert filtered==masks[b]&(q-1), (s,a,b,d,filtered,masks[b]&(q-1))
            cases+=1
    return cases


if __name__=='__main__':
    verify()
    cap=int(sys.argv[1]) if len(sys.argv)>1 else 18
    for s in range(1,cap+1):
        print('Laver level',s,'cases',laver(s),flush=True)
