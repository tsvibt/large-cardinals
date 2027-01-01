# Provenance. Imported 2026-12-31. Source: local working notes of the Codex sessions, file discovery/strips.py.
# Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Small checks for common cuts, including the sliding-window conversion."""
from itertools import combinations,product
from functools import lru_cache

def direct(rows,k,c):
    n=len(rows[0])
    for cuts in combinations(range(1,n), k-1):
        if all(c in row[a:b] for a,b in zip((0,)+cuts,cuts+(n,)) for row in rows):
            return True
    return False

def greedy(rows,c):
    n=len(rows[0])
    a=l=0
    for b in range(1,n+1):
        if all(c in row[a:b] for row in rows):
            a=b
            l+=1
    return l

def ramsey():
    # R(3,3) <= 6 by full enumeration.
    e=list(combinations(range(6),2))
    triangles=[sum(1<<e.index(a) for a in combinations(s,2)) for s in combinations(range(6),3)]
    for x in range(1<<15):
        assert any((x&t) in (0,t) for t in triangles)
    return 1<<15

def check():
    count=0
    for n in range(2,7):
        words=list(product(range(2),repeat=n))
        for rows in product(words,repeat=2):
            for c in range(2):
                g=greedy(rows,c)
                assert all(direct(rows,k,c)==(g>=k) for k in (2,3))
                count+=1
    shifts=0
    for n in range(4,15):
        for mask in range(1<<(n-1)):
            cuts=[0]+[i for i in range(1,n) if mask>>(i-1)&1]+[n]
            for R in range(2,7):
                last=0
                for i in range(R,len(cuts),R):
                    a=cuts[i-1]+1
                    b=cuts[i]
                    assert a-R+1>last
                    assert all(a-R+1<=t-R+1<=t<=b for t in range(a,b+1))
                    last=b
                    shifts+=1
    return count,shifts
print("clique cases",ramsey(),"array-color cases and shifted intervals",check())
