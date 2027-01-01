# Provenance. Imported 2026-12-31. Source: branch cardinals/rw-choose-scale-last, commit aedc9a664cf5, path jobs/2026-12-30-rw-choose-scale-last/check.py in the project's private working repository.
# Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Local tests of the reduction. Python 3.10+, no dependencies."""
from itertools import product

def valuation(x):
    assert x
    return (x & -x).bit_length()-1

def project(S,t):
    return {x % (1 << t) for x in S}

def legal(S,t):
    expected = set(range(t-2,-1,-2))
    for a in S:
        if {valuation(a-b) for b in S if (a-b) % (1<<t)} != expected:
            return False
    return bool(S)

def splits(S,t):
    for i in range(t):
        q = project(S,i+1)
        for a in project(S,i):
            if (a in q) + (a+(1<<i) in q) != (2 if (t-i)%2==0 else 1):
                return False
    return bool(S)

def tiles(S,t):
    D = {sum(v<<i for i,v in zip(range(t-1,-1,-2),bits))
         for bits in product(range(2),repeat=(t+1)//2)}
    A = project(S,t)
    return len(A)*len(D) == 1<<t and len(project([a+b for a in A for b in D],t)) == 1<<t

def complete(A,j,N,p):
    # A is a projection through j levels, not necessarily a subset of the input S.
    B = A.copy()
    for i in range(j,N):
        if i%2 == p:
            B |= {a+(1<<i) for a in B}
    return B

def run():
    total = compatible = witnesses = 0
    for mask in range(1,1<<16):
        S = [i for i in range(16) if (mask>>i)&1]
        J = []
        for t in range(1,5):
            yes = legal(S,t)
            assert yes == splits(S,t) == tiles(S,t)
            if yes: J.append(t)
            total += 1
        if not J: continue
        compatible += 1
        j = max(J)
        p = j%2
        assert J == list(range(2-p,j+1,2))
        assert p == (len(project(S,1)) == 1)
        B = complete(project(S,j),j,6,p)
        assert len(B) == 8
        assert all(valuation(a-b)%2 == p for a in B for b in B if a!=b)
        for x in B:
            y = min(y for y in S if not (x-y)%(1<<j))
            assert all((x-y)%(1<<t)==0 for t in J)
            witnesses += 1
    print("set/scale checks",total,"compatible sets",compatible,"lifts",witnesses)
    assert not legal([0],3) and legal([0],1)
    print("OK")

if __name__ == "__main__":
    run()
