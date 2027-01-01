# Provenance. Imported 2026-12-31. Source: branch cardinals/virtual-woodin-partial-swaps, commit ac280d448445, path jobs/2026-12-31-virtual-woodin-partial-swaps/virtual_check.py in the project's private working repository.
# Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""A nonamalgamating 4-stage example of partial swaps. Python 3."""
from itertools import product

A = set(range(28))
X = [{0,1},{0,1,2},{0,1,2,3,4,5,6,10},set(range(27)),A]
M = {x:set() for x in A}
M[5] = {(1,3)}
M[6] = {(1,4)}
M[7] = {(1,3),(2,4)}
M[8] = {(1,4),(2,5)}
M[10] = {(5,6),(7,8)}
M[21] = M[22] = {(x,x+10) for x in range(1,11)}
M[23] = M[24] = {(x,x+10) for x in range(2,11)}
M[25] = {(21,22)}
M[26] = {(23,24)}
jump = {(0,1):10,(0,2):25,(1,2):26}
D = {b:{x for pair in M[b] for x in pair} for b in A}
def s(b,x):
    for u,v in M[b]:
        if x == u: return v
        if x == v: return u
    return x

def check(F):
    words = sorted(product(A,repeat=2))
    def edge(w,v):
        t = (None,)+w+v
        for i,j,k in F:
            a,x,y = t[i],t[j],t[k]
            if len({a,x,y}) == 3 and s(a,x) != y: return False
        return True
    K = set()
    for w in words:
        if not any(edge(w,v) for v in K): K.add(w)
    for q in A:
        assert len(D[q]) == 2*len(M[q])
        assert all(x<y<q for x,y in M[q])
    B = [max(Y) for Y in X]
    for l in range(4):
        assert X[l] <= X[l+1] and B[l]<B[l+1]
        assert all(s(a,x) in X[l+1] for a,x in product(X[l],repeat=2))
        for w in product(X[l],repeat=2):
            assert (w in K) == (not any(v<w and edge(w,v) and set(v)<=X[l+1] for v in K))
    for (i,j),a in jump.items():
        assert a in X[j+1] and D[a] & X[j+1]
        block = set(range(B[i],B[j]+1))
        for b in D[a]:
            assert all(x in block and y>B[j] for x,y in M[b])
            test = (set(range(B[i])) | (block & D[b]) | (X[i-1] if i else set()))
            for w in product(test,repeat=2):
                assert (w in K) == (tuple(s(b,x) for x in w) in K)
        for l in range(j+1,3):
            for b,x in product(D[a] & X[l],block & X[l]):
                assert any(x in D[c] and M[b] <= M[c] for c in D[a] & X[l+1])
    print("passed",F,"kept",len(K))
    return K

if __name__ == '__main__':
    assert check({(1,3,4)}) == {(0,0)}
    richer = {(1,2,3),(1,2,4)}
    assert check(richer) == {(0,0)} | {(x,y) for x,y in product(A,repeat=2) if 0<x<y}
    widths = {}
    for (i,j),a in jump.items():
        widths[i,j] = max(len({s(b,x) for b in D[a] if x in D[b]})
                          for x in range(max(X[i]),max(X[j])+1))
    assert widths == {(0,1):2,(0,2):1,(1,2):1}
    print("destination counts",widths)
    # Keep inclusion and coverage, but reverse the second extension.
    M[8] = {(1,4),(2,3)}
    assert (s(8,1),s(8,2)) == (4,3)
    try:
        check(richer)
    except AssertionError:
        print("correctly rejected the reversed extension")
    else:
        raise AssertionError("failed to reject the reversed extension")
    M[8] = {(1,4),(2,5)}
    assert s(5,1) != s(6,1)
    assert M[5] < M[7] and M[6] < M[8]
