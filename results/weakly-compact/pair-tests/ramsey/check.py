# Provenance. Imported 2026-12-31. Source: local working notes of the Codex sessions, file ramsey/check.py.
# Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
from itertools import combinations
def test(n,r):
    vertices = range(n)
    pairs = list(combinations(vertices,2))
    def mask(S):
        return sum(1<<i for i,(x,y) in enumerate(pairs) if x in S and y in S)
    tests = [mask(S) for S in combinations(vertices,r)]
    covers = [mask(S) for S in combinations(vertices,n-2)]
    full = (1<<len(pairs))-1
    survivors = 0
    for g in range(full):
        p = -1
        for t in tests:
            a = t & g
            if not a: continue
            b = a.bit_count()%2
            if p < 0: p = b
            if p != b: break
        else:
            survivors += 1
            assert any(not (g & c) for c in covers), (n,r,g)
    print(n,r,full,survivors)
test(6,4)
test(7,4)
