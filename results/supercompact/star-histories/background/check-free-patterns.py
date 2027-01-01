# Provenance. Imported 2026-12-31. Source: branch cardinals/star-histories, commit 5d222c142e0f, path jobs/2026-12-26-star-histories/background/check-free-patterns.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Checks for free-patterns.md. Python 3.10+, no packages. Keep assertions on."""
from bisect import bisect_left
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, groupby
from math import comb
import sys

# Inputs of length m have codes 1,3,...,2m-1. Even values are open gaps.
def patterns(m,d):
    for p in combinations_with_replacement(range(2*m-1),d):
        if all(a!=b or a%2==0 for a,b in zip(p,p[1:])):
            yield p

def weight(p):
    prev=0
    w=0
    for i,k in enumerate(p):
        origin=(k+1)//2
        if origin>prev:
            w+=1<<i
        prev=origin
    return w

def pattern(x,y):
    assert y[-1]<x[-1]
    code=[]
    for a in y:
        j=bisect_left(x,a)
        code.append(2*j+int(j<len(x) and x[j]==a))
    return tuple(code)

def layout(p,reversed_groups=True):
    # (origin,slot) for each coordinate. 0 is the initial origin.
    groups=[(origin,list(seq)) for origin,seq in groupby(p,key=lambda a:(a+1)//2)]
    counts=[sum(a%2==0 for a in block) for _,block in groups]
    out=[]
    for j,(origin,block) in enumerate(groups):
        if not origin:
            out.extend((0,i+1) for i in range(len(block)))
            continue
        skip=sum(counts[j+1:] if reversed_groups else counts[:j])
        for a in block:
            if a%2: out.append((origin,0))
            else:
                skip+=1
                out.append((origin,skip))
    return tuple(out)

# Given an r-block template, compare every possible overlap between two
# realizations with unequal maxima. Requiring the two lists to cover the
# consecutive indices 1..L skips order-isomorphic repeats.
@lru_cache(None)
def overlaps(r):
    if not r:return ()
    ans=[]
    for length in range(r+1,2*r+1):
        for x in combinations(range(1,length),r-1):
            x=x+(length,)
            unused=set(range(1,length+1))-set(x)
            for shared in combinations(x[:-1],r-len(unused)):
                y=tuple(sorted(unused.union(shared)))
                ans.append((x,y))
    return tuple(ans)

def expand(template,origins,z):
    m={0:0,**dict(zip(origins,z))}
    return tuple((m[o],tag) for o,tag in template)

def run(d):
    npairs=npats=0
    seen=set()
    for p in patterns(d,d):
        npats+=1
        t=layout(p)
        assert len(set(t))==d and t==tuple(sorted(t))
        assert pattern(tuple((i,0) for i in range(1,d+1)),t)==p
        origins=sorted({a for a,b in t if a})
        w=weight(p)
        seen.add(w)
        best=-1
        for x0,y0 in overlaps(len(origins)):
            x,y=expand(t,origins,x0),expand(t,origins,y0)
            q=pattern(x,y)
            new=weight(q)
            assert new<w,(p,q,x,y,w,new)
            best=max(best,new)
            npairs+=1
        assert best==w-1,(p,w,best)
    assert seen==set(range((1<<d)-1))
    assert npats==sum(comb(d-1,j)*comb(d,j)*(1<<j) for j in range(d))
    print(f'd={d} patterns={npats:,} comparisons={npairs:,} weights={len(seen)}',flush=True)

def residual(p):
    # Eliminate the last output at a club cut above its penultimate
    # position. Eliminate both when the last is born just after a tie.
    if len(p)<=1:return False
    lastcut=(p[-1]+1)//2
    if 2*lastcut-1>p[-2] and lastcut:
        p=p[:-1]
    elif p[-2]%2==1 and p[-1]==p[-2]+1:
        p=p[:-2]
    # All untied remaining cuts above the highest tie can be projected.
    tied=[i for i,k in enumerate(p) if k%2]
    if not tied:return False
    r=tied[-1]
    b=p[r]
    low=p[:r]
    if b==1 or len(low)<=1:return False
    if all(t==0 for t in low):return False
    if all(t%2 or t==b-1 for t in low):return False
    return True

def enumerate_residual():
    for m in range(1,5):
        for d in range(1,5):
            cases=list(patterns(m,d))
            bad=[p for p in cases if residual(p)]
            expected=[(0,i,3,j) for i in (1,2) for j in (5,6)] if m==d==4 else []
            assert bad==expected,(m,d,bad)
            if bad:print(f'{m} to {d}: {len(bad)} of {len(cases)} left by the cut test:',bad)

def wrong_order():
    for p in patterns(4,4):
        t=layout(p,False)
        orig=sorted({a for a,b in t if a})
        for x0,y0 in overlaps(len(orig)):
            x,y=expand(t,orig,x0),expand(t,orig,y0)
            q=pattern(x,y)
            if weight(q)>=weight(p):
                print('Forward order fails:',p,'->',q,'weights',weight(p),weight(q),'on',x,y)
                return
    raise AssertionError('missing control')

if __name__=='__main__':
    assert __debug__
    enumerate_residual()
    wrong_order()
    for d in range(1,(int(sys.argv[1]) if len(sys.argv)>1 else 6)+1):
        run(d)
