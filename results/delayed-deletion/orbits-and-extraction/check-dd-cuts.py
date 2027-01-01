# Provenance. Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/check-dd-cuts.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Independent checks for DD-cut-criterion.md. Python 3.10+, no dependencies."""
from functools import cache
from random import Random
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without -O")


def at(a, t, s):
    return a[t] if t < len(a) else s


def delta(a):
    return next((t for t,x in enumerate(a) if t != x), len(a))


def comp(a,b):
    return tuple(a[x] for x in b if x < len(a))


def cut(t):
    return tuple(range(t))


def val(i):
    assert i > 0
    return (i & -i).bit_length() - 1


def answer(s,a,b,c):
    return delta(c) == at(a,delta(b),s) and comp(c,a) == comp(a,b)


@cache
def table(n):
    N = 1 << n
    rows = [None]*N
    rows[0] = list(range(1,N))+[0]

    def star(i,j):
        r = rows[i % N]
        return r[(j-1)%len(r)]

    def dot(i,j):
        return (star(i,j+1)-1)%N

    for i in reversed(range(1,N)):
        x = (i+1)%N
        r = []
        while x:
            assert x>i and (not r or x>r[-1])
            r.append(x)
            x = star(x,i+1)
        r.append(0)
        assert len(r) & (len(r)-1) == 0
        rows[i] = r
    J = [tuple(val(star(i,1<<q)) for q in range(val(len(rows[i])))) for i in range(N)]
    return star,dot,J


def generate(s,h):
    # Just the examples on which filling gaps as early as possible works.
    @cache
    def least(a,b):
        u = at(a,delta(b),s)
        z = list(range(u))
        for i,y in enumerate(comp(a,b)):
            if a[i]<u:
                continue
            while len(z)<a[i]:
                z.append(z[-1]+1)
            if z and z[-1]>=y:
                raise ValueError("infeasible interpolation")
            z.append(y)
        z = tuple(z)
        assert answer(s,a,b,z)
        return z

    M = {h}
    while True:
        extra = {least(a,b) for a in M for b in M}-M
        if not extra:
            break
        M.update(extra)
    assert all(comp(a,b) in M for a in M for b in M)
    return M,least


def clip(a,w):
    return tuple(x for x in a if x < w)


def cut_bound(S,n,s):
    N = 1<<n
    B,prev = s,0
    for q in range(1,n):
        X = S[N-(1<<q)]
        d = min(map(delta,X))
        B = min(B,min(at(a,d,s) for a in X))
        if prev>d:
            B = min(B,d)
        prev = d
    return B


def run(n,s,h,choose,deep=False):
    N = 1<<n
    star,dot,J = table(n)
    S = [set() for _ in range(N)]
    S[1].add(h)
    S[0].add(cut(s))
    for i in range(1,N):
        assert S[i]
        for j in range(1,max(i,2)):
            w = star(i,j)
            if not w:
                continue
            for a in sorted(S[i]):
                for b in sorted(S[j]):
                    c = choose(i,j,a,b)
                    assert answer(s,a,b,c)
                    S[w].add(c)
    predicted = cut_bound(S,n,s)
    B = min(at(a,0,s) for a in S[-1])
    assert B == predicted
    alpha = at(h,0,s)
    assert {delta(a) for a in S[-2]} == {alpha}
    assert B == min(at(a,alpha,s) for a in S[-2])
    incoming = [(i,j) for i in range(1,N) for j in range(1,max(i,2))
                if star(i,j)==N-2]
    assert B == min(at(a,at(b,delta(b),s),s)
                    for i,j in incoming for a in S[i] for b in S[j])
    assert (B==s) == all(max(map(len,S[i])) <= min(at(b,delta(b),s) for b in S[j])
                         for i,j in incoming)
    assert B == min(at(a,delta(b),s) for q in range(1,n) for r in range(q,n)
                    for a in S[N-(1<<q)] for b in S[N-(1<<r)])
    if s==5 and n==5 and B==3 and choose.__name__=="least_choice":
        assert cut(s) in S[24] and (0,3) in S[6] and star(24,6)==30
    if deep:
        for i in range(1,N):
            for j in range(1,max(i,2)):
                for a in S[i]:
                    for b in S[j]:
                        ab = comp(a,b)
                        assert any(len(c)>=len(ab) and all(y<=z for y,z in zip(c,ab))
                                   for c in S[dot(i,j)])

    H = N//2
    T = [set(clip(a,B) for a in A) for A in S]
    phi = [delta(next(iter(T[N-(1<<q)]))) for q in range(n)]+[B]
    assert phi[0]==0 and all(x<y or x==y==B for x,y in zip(phi,phi[1:]))
    for q in range(n):
        assert T[N-(1<<q)] == {cut(phi[q])}
    for i in range(1,N):
        assert {delta(a) for a in T[i]} == {phi[val(i)]}
        assert {at(a,0,B) for a in T[i-1]} == {phi[val(i)]}
        for a in T[i]:
            for q in range(n):
                y = at(a,phi[q],B)
                t = phi[at(J[i],q,n)]
                if (1<<q)<i or (i==1 and q==0):
                    assert y==t
                assert min(y,phi[n-1])==min(t,phi[n-1])
    if deep:
        for i in range(1,N):
            for j in range(1,max(2,i)):
                w = star(i,j)
                for a in T[i]:
                    for b in T[j]:
                        assert comp(a,b) in T[dot(i,j)]
                        assert any(answer(B,a,b,c) for c in T[w])
    return B


def normal(i):
    return tuple(x for x in (16,8,4) if x&i)+((i%4,) if i%4 else ())


def check_words():
    star,dot,J = table(5)
    atoms = (1,2,3,4,8,16)
    products = [
        (11,13,15,17,1,1), (11,14,15,18,2,2), (7,11,15,19,3,3),
        (5,6,7,12,20,4), (9,10,11,12,24,8), (17,18,19,20,24,16)]
    pair = {(x,y):row[j] for x,row in zip(atoms,products) for j,y in enumerate(atoms)}
    moves = {1:0,2:1,3:0,4:2,8:3,16:4}
    for i in range(32):
        assert min([moves[x] for x in normal(i)]+[5]) == delta(J[i])
        for j in range(32):
            w = normal(i)+normal(j)
            for _ in range(50):
                for z,(x,y) in enumerate(zip(w,w[1:])):
                    new = normal(pair[x,y])
                    if new != (x,y):
                        w = w[:z]+new+w[z+2:]
                        break
                else:
                    break
            assert w == normal(dot(i,j))
            assert dot(star(i,j),i)==dot(i,j)
            assert delta(J[star(i,j)])==at(J[i],delta(J[j]),5)
    print("All 1,024 word products and DD index equations verified.")


def make_five(s,h,choose):
    a = at(h,0,s)
    b = at(h,a,s)
    c = at(h,b,s)
    assert 0<a<b<c==s-1
    r = choose(h,h)
    g = choose(r,h)
    q = choose(g,h)
    u = choose(q,q)
    v = at(g,a,s)
    assert b<v<c
    atoms = {1:h,2:r,3:g,4:q,8:u,16:cut(c)}
    L = []
    for i in range(32):
        z = cut(s)
        for x in normal(i):
            z = comp(z,atoms[x])
        L.append(z)
    star,dot,J = table(5)
    for i,x in enumerate(L):
        for j,y in enumerate(L):
            assert comp(x,y)==L[dot(i,j)]
            assert answer(s,x,y,L[star(i,j)])
    return L


def small():
    count = 0
    for s in range(5,13):
        for m in range(3,s):
            for h in combinations(range(1,s),m):
                if at(h,at(h,h[0],s),s)!=s-1:
                    continue
                try:
                    M,choose = generate(s,h)
                except ValueError:
                    continue
                L = make_five(s,h,choose)
                assert set(L)<=M
                count += 1
    print("Complete generated boards tested with three passes:",count)


def examples():
    rng = Random(3261983)
    count = 0
    for s,h in [(5,(1,2,4)),(9,(1,2,4,8))]:
        M,least = generate(s,h)
        @cache
        def options(a,b):
            return sorted(c for c in M if answer(s,a,b,c))
        def rand(i,j,a,b):
            return rng.choice(options(a,b))
        def least_choice(i,j,a,b):
            return least(a,b)
        data = [run(n,s,h,least_choice,deep=(n<=6)) for n in range(2,8)]
        assert data==[2,3,4,3,3,3]
        star,_,J = table(5)
        L = [cut(s),h]+J[2:]
        assert set(L)<=M
        assert run(5,s,h,lambda i,j,a,b:L[star(i,j)],deep=True)==s
        print("Width",s,"least rule",data,"alternative at level five",s)
        for n in range(2,7):
            for _ in range(20):
                run(n,s,h,rand,deep=(n<=5))
                count += 1
    print("Additional randomized runs:",count)
    for n in range(2,9):
        star,dot,J = table(n)
        assert run(n,n,J[1],lambda i,j,a,b:J[star(i,j)],deep=(n<=7))==n
        for i in range(1,len(J)):
            for q in range(n):
                C = len(J)-(1<<q)
                t = at(J[i],q,n)
                assert star(i,C)==(len(J)-(1<<t))%len(J)
    _,_,J = table(9)
    assert J[1]==(1,2,4,8) and J[2]==(0,2,4,6) and J[3]==(2,3,4,5)
    assert J[12]==(0,1,4,5)
    assert [J[i][4:6] for i in (16,48,112)]==[(5,6),(6,7),(7,8)]
    print("Classical runs through level eight and level-nine constraints checked.")


if __name__=='__main__':
    check_words()
    small()
    examples()
