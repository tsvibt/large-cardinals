# Provenance. Imported 2026-12-31. Source: local working notes of the Codex sessions, file weakcompact/check.py.
# Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Independent tiny checks of the prefix test and the scheduler."""
from itertools import combinations, product
from functools import lru_cache

def coherent(indices, rows):
    return all((rows[j-1] ^ rows[l-1]) % (1 << i) == 0
               for i,j,l in combinations(indices, 3))

def depth(indices,rows):
    if not indices: return 0
    i = indices[0]
    children = {}
    for j in indices[1:]:
        children.setdefault(rows[j-1] % (1 << i), []).append(j)
    return 1+max([depth(c,rows) for c in children.values()] or [0])

@lru_cache(None)
def longest(t, tokens):
    if not tokens: return t
    if all(r==1 for p,r in tokens): return t+len(tokens)
    best = t
    for p,r in set(tokens):
        remaining=list(tokens)
        remaining.remove((p,r))
        if r>1: remaining.extend([(t,r-1)] * 2**(t-p))
        best=max(best,longest(t+1,tuple(sorted(remaining))))
    return best

for n in range(1,6):
    worst=n+1
    for rows in product(*(range(1<<i) for i in range(1,n+1))):
        ii = list(range(1,n+1))
        h=depth(ii,rows)
        assert any(coherent(x,rows) for x in combinations(ii,h))
        assert not any(coherent(x,rows) for x in combinations(ii,h+1))
        worst=min(worst,h)
    print('length',n,'cases',2**(n*(n+1)//2),'minimum depth',worst)
for k in range(2,5):
    print('target',k,'first forced at',longest(1,((0,k-1),)))

# Independent check of the 126-index construction. Labels 0..2^i-1.
special = range(3,7)
bins = {}
offset=7
for j in special:
    bins[j] = range(offset,offset+2**j)
    offset+=2**j
assert offset==127

def label(i,j):
    assert 1<=i<j<=126
    if i==1: return int(j>=7)
    if i==2:
        if j<=6:return j-3
        return next(z-3 for z in special if j in bins[z])
    if i<=6:
        if j<=6:return j-i-1
        if j in bins[i]:return j-bins[i].start
        return 2**i-1
    return j-i-1

def verify():
    table = {(i,j):label(i,j) for i,j in combinations(range(1,127),2)}
    assert all(0<=v<2**i for (i,j),v in table.items())
    for i,j in combinations(range(1,127),2):
        seen=set()
        for l in range(j+1,127):
            if table[i,l]==table[i,j]:
                assert table[j,l] not in seen
                seen.add(table[j,l])
    print('No legal four indices among the first 126.')
    weights=[121]*5+[5]*121
    assert sum(weights)==1210
    for i in range(2,128):
        count=1+2**i
        block=weights[i-2:i-2+count]
        assert sum(block)<=605
        if sum(block)==605:
            assert i in (2,7)
            assert block==([121]*5 if i==2 else [5]*121)
    # Both extremal groups must occur at cut one. At cut two each
    # of 3..6 therefore occurs alone among its peers, with mass 1/4.
    assert sum(2**j for j in range(3,7)) < 121
verify()
