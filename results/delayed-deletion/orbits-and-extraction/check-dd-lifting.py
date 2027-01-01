# Provenance. Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/check-dd-lifting.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks and whole-gap extension solver for DD-lifting.md.
Run with Python 3.10 or later, assertions enabled. No dependencies.
"""
from collections import defaultdict
from functools import cache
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


def normal(i):
    return tuple(x for x in (16,8,4) if x&i)+((i%4,) if i%4 else ())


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


@cache
def atoms(n):
 star,dot,J=table(n)
 A=set(range(1,len(J)))
 for i,f in enumerate(J[1:],1):
  for j in range(1,2**len(f)):A.discard(dot(i,j))
 return sorted(A)


def validate(A, marks):
    """Verify every product, first move and marked action independently."""
    n, w = len(marks), len(A[0])
    assert len(A) == 1 << n and A[0] == cut(w)
    assert marks[0] == 0 and list(marks) == sorted(set(marks)) and marks[-1] < w
    star, dot, J = table(n)
    for i, f in enumerate(A):
        assert tuple(sorted(set(f))) == f and all(0 <= x < w for x in f)
        assert delta(f) == (marks[val(i)] if i else w)
        for q, x in enumerate(marks):
            assert at(f,x,w) == (marks[J[i][q]] if q < len(J[i]) else w)
        for j, g in enumerate(A):
            assert comp(f,g) == A[dot(i,j)]
            assert dot(star(i,j),i) == dot(i,j)
            assert delta(A[star(i,j)]) == at(f,delta(g),w)


def lift(F, T=None, h=None):
    """Assume F is a representation. Return the next level or a failure string.

    T is the desired next mark. With T=None minimize it and leave the
    starter free. With h supplied, prescribe its entire clip through T.
    There is no board membership constraint.
    """
    N, w = len(F), len(F[0])
    n = N.bit_length()-1
    assert N == 1 << n and (T is None or T >= w)
    marks = [delta(F[N-(1<<q)]) for q in range(n)]
    _, dot, J = table(n+1)
    implication = defaultdict(set)
    must, forbidden, pins = set(), {None}, {}

    def node(i, t, layer):
        # Layer 0 asks for < T, layer 1 for <= T.
        if t >= w:
            return None
        assert 0 < i < N and len(F[i]) <= t
        return i, t, layer

    def equal(a, b):
        implication[a].add(b)
        implication[b].add(a)

    def prescribe(i, t, value):
        x, y = node(i,t,0), node(i,t,1)
        if value is None:
            forbidden.add(y)
        elif value == 'top':
            must.add(y)
            forbidden.add(x)
        else:
            must.add(x)
            pins[x] = value

    if h is not None:
        assert T is not None and clip(h,w) == F[1]
        if len(clip(h,T+1)) > w:
            return "starter too long"
    for i in range(1,N):
        for t in range(len(F[i]),w):
            x, y = node(i,t,0), node(i,t,1)
            implication[x].add(y)
            if t > len(F[i]):
                implication[y].add(node(i,t-1,0))
            if h is not None and i == 1:
                v = at(h,t,T+1)
                prescribe(i,t,v if v < T else ('top' if v == T else None))
        for q, t in enumerate(marks):
            if t >= len(F[i]):
                prescribe(i,t,'top' if at(J[i],q,n+1) == n else None)
        # All right factors reduce to the composition generators.
        for j in atoms(n):
            k = dot(i,j)
            for t in range(len(F[k % N]),w):
                u = at(F[j],t,w)
                equal(node(k % N,t,0),node(i,u,0))
                equal(node(k % N,t,int(k < N)),node(i,u,1))

    queue = list(must)
    for a in queue:
        for b in implication[a] - must:
            queue.append(b)
            must.add(b)
    if must & forbidden:
        return "visibility conflict"

    # The only implications within layer 0 are bidirectional equalities.
    label, fixed, incoming = {}, {}, {}
    successors = defaultdict(set)
    for x in must:
        if x[2] or x in label:
            continue
        stack = [x]
        label[x] = x
        incoming[x] = 0
        while stack:
            a = stack.pop()
            if a in pins and fixed.setdefault(x,pins[a]) != pins[a]:
                return "unequal pins"
            for b in implication[a]:
                if b[2] == 0 and b not in label:
                    label[b] = x
                    stack.append(b)
    for i,t,_ in label:
        if t == len(F[i]):
            continue
        a, b = label[i,t-1,0], label[i,t,0]
        if b not in successors[a]:
            successors[a].add(b)
            incoming[b] += 1
    queue = [x for x in incoming if not incoming[x]]
    lo = {x:w for x in incoming}
    for a in queue:
        if a in fixed:
            if lo[a] > fixed[a]:
                return "inconsistent pin"
            lo[a] = fixed[a]
        for b in successors[a]:
            lo[b] = max(lo[b],lo[a]+1)
            incoming[b] -= 1
            if incoming[b] == 0:
                queue.append(b)
    if len(queue) != len(incoming):
        return "strict cycle"
    minimum = 1 + max(lo.values(),default=w-1)
    if T is None:
        T = minimum
    if T < minimum:
        return "insufficient room"
    A = [cut(T+1)]
    for i in range(1,N):
        extra = tuple(lo[label[i,t,0]] if (i,t,0) in must else T
                      for t in range(len(F[i]),w) if (i,t,1) in must)
        A.append(F[i] + extra)
    A += [cut(T)] + [clip(a,T) for a in A[1:]]
    return A


def from_four(h, r, g, q, u):
    choose = {(h,h):r, (r,h):g, (g,h):q, (q,q):u}
    for (x,y),z in choose.items():
        assert answer(h[-1]+1,x,y,z)
    return make_five(h[-1]+1,h,lambda x,y:choose[x,y])


def six(c,v,q,h):
    """Explicit sharp lift for a=1, b=2."""
    F = from_four((1,2,c),(0,2,c),(2,v,c),q,cut(v)+(c,))
    d = q[v-1]
    T = c+d-v+1
    B = F.copy()
    B[0] = cut(T)
    B[1] = clip(h,T)
    B[3] += tuple(range(c+1,c+v-2))
    B[4] += tuple(range(c+1,T))
    B[8] += tuple(range(c+1,T))
    B[12] += tuple(c+q[t]-v for t in range(3,v))
    validate(B,[0,1,2,v,c])
    J = table(6)[2]
    D = {i for i in range(1,32) if J[i][-1:] == (5,)}
    A = [cut(T+1)] + [B[i]+(T,) if i in D or (i == 1 and T in h)
                       else B[i] for i in range(1,32)] + B
    assert A[1] == clip(h,T+1)
    assert [clip(a,c+1) for a in A[:32]] == F
    return F,A,T


def check_six():
    count = 0
    for c in range(4,11):
        for v in range(3,(c+2)//2+1):
            for mid in combinations(range(v+1,c),v-3):
                q = (0,1,v)+mid+(c,)
                T = c+q[v-1]-v+1
                for k in range(v-2):
                    for tail in combinations(range(c+1,T+1),k):
                        h = (1,2,c)+tail
                        F,A,_ = six(c,v,q,h)
                        validate(A,[0,1,2,v,c,T])
                        L = lift(F,T,h)
                        assert isinstance(L,list) and L[1] == h
                        validate(L,[0,1,2,v,c,T])
                        assert len(lift(F)[0]) == T+1
                        if T > c+1:
                            assert isinstance(lift(F,T-1),str)
                        count += 1
    print(count,'sharp six-mark tests, including prescribed starter tails')


def gap(f,q):
    if q is not None and q < len(f) and f[q] in (3,7) and f[q]-f[q-3] == 3:
        return f[q]
    return None


def check_nine():
    star,dot,J = table(9)
    for i,f in enumerate(J):
        for q in [3,7]:
            assert q+1 >= len(f) or gap(f,q) is not None
            for j,g in enumerate(J):
                assert gap(J[dot(i,j)],q) == gap(f,gap(g,q))
    print('Level 9 gap action verified for every tag pair on both gaps')
    for c,H in [(4,8),(5,10),(7,21)]:
        marks = [0,1,2,3,c,c+1,c+2,c+3,H]
        def stretch(f):
            out = []
            for q,k in enumerate(f):
                out.append(marks[k])
                if q in (3,7) and gap(f,q) is not None:
                    out.extend(range(marks[k]+1,marks[k]+marks[q+1]-marks[q]))
            return tuple(out)
        A = list(map(stretch,J))
        validate(A,marks)
        assert A[1] == (1,2,c,H)
        F = from_four((1,2,c),(0,2,c),(2,3,c),(0,1,3,c),cut(3)+(c,))
        assert [clip(a,c+1) for a in A[:32]] == F
        for n,T in enumerate(marks[5:],6):
            F = lift(F,T,A[1])
            assert isinstance(F,list) and F[1] == clip(A[1],T+1)
            validate(F,marks[:n])
    print('Level 9 direct and iterative constructions verified')


def check_obstructions():
    h = (1,3,4,6)
    M, choose = generate(7,h)
    assert len(M) == 32
    F = make_five(7,h,choose)
    assert set(F) <= M
    validate(F,[0,1,3,4,6])
    assert lift(F) == 'visibility conflict'
    _,dot,J = table(6)
    assert dot(3,2) == dot(1,1) == 11
    assert dot(12,1) == dot(1,2) == 13
    assert dot(4,4) == 44
    assert J[3][3] == J[12][3] == 5 and len(J[1]) == 3
    print('32-mask complete board and algebraic obstruction verified')
    M,_ = generate(9,(1,2,4,8))
    assert len(M) == 116
    for n,missing in [(5,[]),(6,[3,12]),(7,[2,3,12]),(8,[2,3,12]),(9,[2,3,12])]:
        B = {clip(f,n) for f in M}
        J = table(n)[2]
        assert [i for i in atoms(n) if J[i] not in B] == missing
        if n == 9:
            assert len(set(J)-B) == 25
    print('116-mask complete board and missing generators verified')


if __name__ == '__main__':
    check_obstructions()
    check_six()
    check_nine()
