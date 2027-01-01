# Provenance. Imported 2026-12-31. Source: branch cardinals/greedy-words-swaps, commit 6f395a6d4be8, path jobs/2026-12-30-greedy-words-swaps/check_swaps.py in the project's private working repository.
# Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Checks on local constraints and an actual two-interval matching witness."""
from itertools import combinations, product, permutations


def matchings(xs):
    if not xs:
        yield ()
        return
    a, *rest = xs
    yield from matchings(rest)
    for b in rest:
        for m in matchings([x for x in rest if x != b]):
            yield ((a,b),) + m


def table(letters, rows):
    s = [list(letters) for _ in letters]
    for i, row in enumerate(rows):
        for a,b in row:
            assert a < i and b < i and a != b
            assert s[i][a] == a and s[i][b] == b
            s[i][a] = b
            s[i][b] = a
    return s


def D(s,a,b,c):
    return a==b or a==c or b==c or s[a][b]==c


def T(a,b,c):
    return len({a,b,c}) < 3


def test_two_equalities():
    # Use ten actual tags plus an extra value. Existential choices are separated
    # by the common value of b, so possible b masks can be intersected.
    A = range(11)
    pairs = list(zip(range(0,10,2),range(1,10,2)))
    allowed = {(x,y,p): {b for b in A if any(T(x,y,u) and T(u,p,b) for u in A)}
               for x,y in product(A,repeat=2) for p in range(10)}
    count = 0
    for x,y,z,w in product(A,repeat=4):
        sat = all(allowed[x,y,p] & allowed[z,w,q] & {p,q} for p,q in pairs)
        assert sat == (x==y or z==w)
        count += 1
    return count


def test_crossing():
    A=range(5)
    cases=0
    for tags in permutations(A,3):
        pairs=list(zip(tags,tags[1:]+tags[:1]))
        for bits in product((False,True),repeat=3):
            sat = any(all(any((bit or u==t) and T(s,h,u) for u in A)
                          for (s,t),bit in zip(pairs,bits)) for h in A)
            assert sat == any(bits)
            cases+=1
    chain_cases=0
    for n in range(1,5):
        for inputs in product(list(product((0,1),repeat=2)),repeat=n):
            sat=False
            for internal in product((0,1),repeat=n-1):
                values=(0,)+internal+(1,)
                if all(values[i]==1 or values[i+1]==0 or all(b)
                       for i,b in enumerate(inputs)):
                    sat=True
                    break
            assert sat == any(all(b) for b in inputs)
            chain_cases+=1
    return cases,chain_cases


def test_sparse():
    A=range(5)
    equalities=0
    copies=0
    conditionals=0
    for rows in product(*(matchings(list(range(i))) for i in A)):
        s=table(A,rows)
        for x,y,z in product(A,repeat=3):
            assert T(x,y,z)==(D(s,x,y,z) and D(s,y,x,z))
            for b in (False,True):
                assert (D(s,x,y,z) or b)==any(D(s,x,y,u) and (u==z or b) for u in A)
                conditionals+=1
        for tags in combinations(A,3):
            p,q,r=tags
            for x,y in product(A,repeat=2):
                eq = D(s,p,x,y) and D(s,q,x,y) and D(s,x,r,y)
                assert eq == (x==y)
                equalities+=1
            for a in tags:
                for b in A:
                    assert (a==b)==all(D(s,min(a,j),max(a,j),b) for j in tags if j!=a)
                    copies+=1
    return equalities,copies,conditionals


def test_witness():
    A=range(40)
    rows=[[] for _ in A]
    X=[set() for _ in range(4)]
    blocks=[set(range(z,z+20)) for z in (0,20)]
    for z in (0,20):
        for i,h in enumerate((1,2,6,19)):
            X[i].update(range(z,z+h+1))
        for a,c,t,b in [(5,1,2,3),(18,1,6,7),(19,2,6,13)]:
            rows[z+a]=[(z+x,z+b+x-c) for x in range(c,t+1)]
    P=table(A,rows)
    assert X[3]==set(A)
    assert all(X[i] <= X[i+1] for i in range(3))
    assert all(any(all(x in I and y in I for x,y in row) for I in blocks) for row in rows)
    F=[(0,1,2),(0,1,3)]  # 0-based
    def joined(x,y):
        assert x>y
        v=x+y
        return all(D(P,v[i],v[j],v[k]) for i,j,k in F)
    K={(0,0)}|{(a,b) for a,b in product(A,repeat=2) if 0<a<b}
    assert all(not joined(x,y) for x in K for y in K if x>y)
    for i in range(3):
        assert all(P[a][x] in X[i+1] for a,x in product(X[i],repeat=2))
        for w in product(X[i],repeat=2):
            assert (w in K)==(not any(y<w and set(y)<=X[i+1] and joined(w,y) for y in K))
    moves=0
    tested=0
    for I in blocks:
        assert min(I) in X[0]
        B=[max(Y & I) for Y in X]
        assert all(c<t for c,t in zip(B,B[1:]))
        for i,j in combinations(range(3),2):
            c,t=B[i],B[j]
            a=min(I)+{(0,1):5,(0,2):18,(1,2):19}[i,j]
            assert a in X[j+1]
            assert rows[a] and all(x in I and y in I for x,y in rows[a])
            assert min(x for x in A if P[a][x]!=x)==c
            assert P[a][c]>t
            assert all(P[a][x]<P[a][x+1] for x in range(t))
            assert {x for x in A if P[a][x]!=x}==set(range(c,t+1))|set(P[a][c:t+1])
            domain=set(range(t+1))|(X[i-1] if i else set())
            for w in product(domain,repeat=2):
                assert (w in K)==(tuple(P[a][x] for x in w) in K)
                tested+=1
            moves+=1
    return len(K),moves,tested


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("two equalities",test_two_equalities())
    print("three literals and chains",test_crossing())
    print("sparse equality, anchors, conditionals",test_sparse())
    print("kept words, moves, preservation checks",test_witness())
