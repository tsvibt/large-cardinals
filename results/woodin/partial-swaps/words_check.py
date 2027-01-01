# Provenance. Imported 2026-12-31. Source: branch cardinals/virtual-woodin-partial-swaps, commit ac280d448445, path jobs/2026-12-31-virtual-woodin-partial-swaps/words_check.py in the project's private working repository.
# Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Four-day pattern from words.md. Python 3, assertions on."""
from itertools import combinations, product

n = 4
A = range(44)
blocks = [range(a, a+11) for a in range(0, 44, 11)]
day = {a: [0,1,2,4,4,4,3,4,4,3,4][a % 11] for a in A}
X = [{x for x in A if day[x] <= i} for i in range(n+1)]
edges = {tuple(a+t for t in triple)
         for a in X[0]
         for triple in [(1,3,6),(1,3,7),(2,4,7),(1,4,8),(2,5,8),(1,4,9)]}
p = tuple(range(12))
q = (0,13,2) + tuple(range(15,24))
assert {(i,j) for i,j in combinations(range(24),2) if (p+q)[i] == (p+q)[j]} == {(0,12),(2,14)}

def legal(x, y, z):
    return len({x,y,z}) < 3 or tuple(sorted((x,y,z))) in edges

def check():
    assert len(A).bit_length() <= 2**(4*n*n)
    assert X[0] == {min(block) for block in blocks}
    assert all(len(set(e)) == 3 and any(set(e) <= set(I) for I in blocks) for e in edges)
    # Each (first,third)-class is a clique. Its first word ends in nine zeros.
    K = {(x, next(y for y in A if legal(x,y,z)), z) + (0,)*9 for x,z in product(A,repeat=2)}
    first = {(w[0],w[2]):w for w in K}
    assert len(first) == len(K) == len(A)**2
    # Every other legal suffix is later, with the same clique, and cannot
    # make a deadline earlier than the all-zero suffix.
    for x,y,z in product(A,repeat=3):
        if legal(x,y,z):
            w = (x,y,z) + (0,)*9
            v = first[x,z]
            assert v <= w
            assert max(map(day.get,v)) <= max(map(day.get,w))+1
    failures = []
    widths = []
    for I in blocks:
        a = min(I)
        records = [max(set(I)&stage) for stage in X]
        assert records == [a+i for i in [0,1,2,9,10]]
        for i,j in combinations(range(1,n),2):
            u,v = records[i],records[j]
            J = range(a+6,a+10) if (i,j)==(1,2) else range(a+10,a+11)
            assert v < min(J) <= max(J) <= max(I)
            assert {min(J),max(J)} <= X[j+1]
            B = range(u,v+1)
            rows = {b:{(x,y) for x in B for y in range(v+1,b) if (x,y,b) in edges} for b in J}
            widths.append(max(len({y for R in rows.values() for z,y in R if z == x}) for x in B))
            for b,R in rows.items():
                for x in B:
                    l = max(day[b],day[x])
                    if l < n:
                        assert any(R <= rows[c] and any((x,y) in rows[c] for y in X[l+1])
                                   for c in set(J)&X[l+1])
                options = {x:([y for z,y in R if z==x] if x in B else
                              [x] if x<u or x in X[i] else []) for x in A}
                for w in K:
                    for image in product(*(options[x] for x in w)):
                        if image not in K:
                            failures.append((a,b,w[:3],image[:3]))
    assert widths == [2,0,0]*4
    return len(K),failures

if __name__ == '__main__':
    size,failures = check()
    assert not failures
    print(f'Passed on {len(A)} letters, {len(edges)} edges and {size} kept words.')
    edges.remove((2,5,8))
    edges.add((2,3,8))
    _, failures = check()
    assert (0,8,(1,1,2),(4,4,3)) in failures
    print('Reversal fails as predicted:', failures[0])
