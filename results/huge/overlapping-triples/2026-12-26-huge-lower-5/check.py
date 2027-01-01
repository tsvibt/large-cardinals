# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-lower, commit 941b85baaf60, path jobs/2026-12-26-huge-lower-5/check.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Run with the folder containing huge-elementary-2/probes.py as first argument."""
from itertools import combinations
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
from probes import S, mask, level, op

assert __debug__
TOP = 17
MARKS = (0,1,2,4,16)
maps = {mask(x) for x in S}
assert len(S)==2932 and len(maps)==906

def at(M,j):
    return M[j] if j<len(M) else TOP

edges = [set() for _ in range(TOP)]
for x in S:
    a,b,c=level(x),level(op(x,x)),level(op(x,op(x,x)))
    if c<TOP:
        edges[a].add((b,c))

@cache
def length(a,b,c,late):
    best = {b:0}
    for j in range(b,c+1):
        if late:
            best.setdefault(j,0)
        if j in best:
            for q,r in edges[a]:
                if j==q:
                    for end in range(r,c+1):
                        best[end]=max(best.get(end,0),1+best[j])
    return max(best.values())

for a,b,c in combinations(MARKS,3):
    assert (b,c) in edges[a]
    assert all(at(M,a)!=b or at(M,c)==TOP for M in maps)
print("All ten marked triples satisfy absorption.")

counts=[]
for marks in combinations(MARKS,4):
    images={tuple(at(M,j) for j in marks) for M in maps if at(M,marks[-1])<TOP}
    counts.append(len(images))
    stats=[]
    for a,b,c,d in images:
        L=length(a,b,c,False)
        U=length(b,c,d,True)
        assert L>0 and U>=L.bit_length()-1
        stats.append((L,U))
    print(marks,len(images),sorted(set(stats)))
assert counts==[30,1,1,1,1]

@cache
def D(i,j):
    if i==1:
        return 1<<(j-1)
    v=1
    for _ in range(1,j):
        v+=D(i-1,1<<v).bit_length()-1
    return v

def bound(m):
    v=1
    for i in range(m-3,0,-1):
        v=1<<D(i,v)
    return 1<<v

assert [bound(m) for m in (4,5,6)]==[4,16,1<<256]
print("B(4)=4, B(5)=16, B(6)=2^256")
