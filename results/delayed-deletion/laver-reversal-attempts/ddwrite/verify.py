# Provenance. Imported 2026-12-31. Source: branch cardinals/delayed-deletion-and-finite-principles, commit c822a51c71cc, path jobs/2026-12-25-cardinals-finite-principles/typesetting/ddwrite/verify.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
from collections import defaultdict

def d(a):
    return next((i for i,x in enumerate(a) if i != x), len(a))

def mul(a,b):
    return tuple(a[i] for i in b if i < len(a))

def answers(B,s):
    D = {}
    for a in B:
        by = defaultdict(set)
        for c in B:
            by[d(c), mul(c,a)].add(c)
        for b in B:
            p = a[d(b)] if d(b) < len(a) else s
            D[a,b] = by[p, mul(a,b)]
    return D

h = (1,2,4,8)
all9 = {tuple(j for j in range(9) if m >> j & 1) for m in range(512)}
F = answers(all9,9)
B = {h}
while True:
    C = B | {min(F[a,b], key=lambda c:(len(c),c)) for a in B for b in B}
    if C == B: break
    B = C
assert len(B) == 116 and all(answers(B,9).values())
T = B | {a+(9,) for a in B}
while True:
    F = answers(T,10)
    U = B | {a for a in T-B if all(F[a,b] for b in B)}
    if U == T: break
    T = U
a,b = (0,2,5,9),(0,2,4)
extra = {(0,1,5,i) for i in (6,7,8)} | {(0,1,6,8),(0,1,7,8)}
for V in (T,T|extra):
    D = answers(V,10)
    assert all(D.values())
    L = set.union(*(D[a,z] for z in D[b,h]))
    R = set.union(*(D[x,y] for x in D[a,b] for y in D[a,h]))
    print(len(V), L, R, L & R)
