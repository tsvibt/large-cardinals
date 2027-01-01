# Provenance. Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/check-dd-restriction.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Check the finite parts of DD-restriction.md with Python 3.10 or newer.
No packages required. Run with assertions enabled.
"""
from functools import cache
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without -O")


def at(f,i,w):
    return f[i] if i < len(f) else w


def delta(f):
    return next((i for i,v in enumerate(f) if i != v), len(f))


def comp(f,g):
    return tuple(f[x] for x in g if x < len(f))


def cut(t):
    return tuple(range(t))


def val(i):
    assert i > 0
    return (i & -i).bit_length()-1


def answer(w,f,g,d):
    return delta(d) == at(f,delta(g),w) and comp(d,f) == comp(f,g)


def table(n):
    N = 1 << n
    rows = [None]*N
    rows[0] = list(range(1,N))+[0]

    def star(i,j):
        row = rows[i]
        return row[(j-1)%len(row)]

    def dot(i,j):
        return (star(i,j+1)-1)%N

    for i in reversed(range(1,N)):
        x = (i+1)%N
        row = []
        while x:
            assert x>i and (not row or x>row[-1])
            row.append(x)
            x = star(x,i+1)
        row.append(0)
        assert len(row) & (len(row)-1) == 0
        rows[i] = row
    J = [tuple(val(star(i,1<<q)) for q in range(val(len(rows[i])))) for i in range(N)]
    # Each discarded positive index has a decomposition into two smaller
    # positive indices. Record a witness and verify the generation argument.
    decomposed = {}
    for i in range(1,N):
        for j in range(1,len(rows[i])):
            k = dot(i,j)
            assert max(i,j) < k
            decomposed[k] = i,j
    generators = sorted(set(range(1,N))-decomposed.keys())
    return star,dot,J,generators


def generate(w,h):
    @cache
    def choose(f,g):
        u = at(f,delta(g),w)
        a = list(range(u))
        for i,y in enumerate(comp(f,g)):
            if f[i] < u:
                continue
            while len(a)<f[i]:
                a.append(a[-1]+1)
            if a and a[-1]>=y:
                raise ValueError('test interpolation fails')
            a.append(y)
        d = tuple(a)
        assert answer(w,f,g,d)
        return d
    M = {h}
    while True:
        extra = {choose(f,g) for f in M for g in M}-M
        if not extra:
            return M,choose
        M.update(extra)


def restrict(w,h,M,choose):
    a,b = h[0],h[h[0]]
    c = h[b]
    v = min(f[a] for f in M if f and f[0]==b and len(f)>a)
    assert b<v<c
    L = [0,a,b]+list(range(v,w+1))
    rank = {x:i for i,x in enumerate(L)}
    m = len(L)-1
    R = {}
    for f in M:
        assert delta(f) in rank
        assert all(at(f,t,w) in rank for t in L)
        R[f] = tuple(rank[f[t]] for t in L if t<len(f))
        assert delta(R[f]) == rank[delta(f)]
    for f in M:
        for g in M:
            assert answer(m,R[f],R[g],R[choose(f,g)])
    i = j = 0
    for _ in range(w+1):
        assert j == rank[i]
        i,j = at(h,i,w),at(R[h],j,m)
    return m,R[h],len(set(R.values()))


def check_examples():
    count = 0
    for w in range(5,12):
        for length in range(3,w):
            for h in combinations(range(1,w),length):
                if at(h,at(h,h[0],w),w)!=w-1:
                    continue
                try:
                    M,choose = generate(w,h)
                except ValueError:
                    continue
                m,j,size = restrict(w,h,M,choose)
                assert j == (1,2,m-1)
                if h == (1,3,4,6):
                    assert len(M)==32 and m==6 and j==(1,2,5)
                    print('Width-seven example restricted to',size,'masks at width',m)
                count += 1
    print('Restrictions and complete squares checked on',count,'three-pass examples')


def gap(f,p,P):
    if p is not None and p<len(f) and f[p] in P and f[p]-f[p-3]==3:
        return f[p]
    return None


def stretch(f,marks,P):
    out = []
    for p,y in enumerate(f):
        out.append(marks[y])
        if p in P and gap(f,p,P) is not None:
            size = min(marks[p+1]-marks[p],marks[y+1]-marks[y])-1
            out.extend(range(marks[y]+1,marks[y]+1+size))
    return tuple(out)


def test_six():
    star,dot,J,gens = table(6)
    P = (3,4)
    assert gens == [1,2,3,4,8,12,16,32]
    for i,f in enumerate(J):
        for p in P:
            z = gap(f,p,P)
            assert z in (None,p)
            if len(f)>p+1 or delta(f)>p:
                assert z == p
            for l,g in enumerate(J):
                assert gap(J[dot(i,l)],p,P) == gap(f,gap(g,p,P),P)
    for T in (6,7,10,31):
        marks = [0,1,2,3,5,T]
        A = [stretch(f,marks,P) for f in J]
        assert [A[i] for i in gens] == [
            (1,2,5),(0,2,5),(2,3,5,T),(0,1,3,5),(0,1,2,5),
            (0,1,5,T),(0,1,2,3,4,T),cut(T)]
        for i,f in enumerate(A):
            for l,g in enumerate(A):
                assert A[dot(i,l)]==comp(f,g)
                assert answer(T+1,f,g,A[star(i,l)])
    print('Level 6 generators, gap action and DD squares verified')


def test_table(n):
    assert n in (9,14)
    P = (3,7) if n==9 else (3,7,11)
    star,dot,J,gens = table(n)
    assert J[1]==(1,2,4,8)
    N = 1 << n
    tested = 0
    for i,f in enumerate(J):
        assert delta(f)==(val(i) if i else n)
        assert (dot(1,i)==1)==(i%16==0)
        for p in P:
            z = gap(f,p,P)
            if z is not None:
                assert z>=p
            if delta(f)>p:
                assert z==p
            if len(f)>p+1:
                assert z is not None
                # The sole possible loss of capacity at level 14 is 7 -> 11.
                assert (p,z)!=(7,11)
        for j in gens:
            k = dot(i,j)
            assert J[k] == comp(f,J[j])
            for p in P:
                assert gap(J[k],p,P)==gap(f,gap(J[j],p,P),P)
            tested += 1
    print('Level',n,'verified',tested,'generator products and',len(P)*tested,'gap equations')
    if n==9:
        samples = [(4,8,(),19),(5,10,(11,),12),(7,19,(20,23,28),29)]
    else:
        samples = [(5,11,(17,),23),(5,37,(45,),90)]
    for c,H,tail,E in samples:
        marks = [0,1,2,3,c,c+1,c+2,c+3,H]
        if n==14:
            marks += [H+1,H+2,H+3,H+5,H+6]
        assert len(marks)==n and marks[-1]<E
        A = [stretch(f,marks,P) for f in J]
        A[0] = cut(E)
        A[1] += tail
        for i,f in enumerate(A):
            assert tuple(sorted(set(f)))==f and (not f or f[-1]<E)
            assert delta(f)==(marks[val(i)] if i else E)
            for p,x in enumerate(marks):
                assert at(f,x,E)==(marks[J[i][p]] if p<len(J[i]) else E)
            for j in (gens if n==14 else range(N)):
                assert comp(f,A[j])==A[dot(i,j)]
        assert A[1]==(1,2,c,H)+tail and len(A[1])==c
    print('Level',n,'concrete families verified')


if __name__=='__main__':
    check_examples()
    test_six()
    test_table(9)
    test_table(14)
