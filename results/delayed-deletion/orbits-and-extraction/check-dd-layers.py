# Provenance. Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/check-dd-layers.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Checks for DD-layers.md. Run with Python 3.10+ and assertions enabled."""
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


def tags(n):
    return (1, 2, 3, 4, table(n)[0](4, 4))


def five(h,tr):
    r = tr(h,h)
    g = tr(r,h)
    q = tr(g,h)
    return h,r,g,q,tr(q,q)


def base(s, masks):
    # Width s = h^3(0)+1.
    D = {i:clip(a,s) for i,a in zip(tags(5),masks)}
    D[16] = cut(s-1)
    S = []
    for i in range(32):
        z = cut(s)
        for t in normal(i):
            z = comp(z,D[t])
        S.append({z})
    star,dot,J = table(5)
    for i,X in enumerate(S):
        a, = X
        assert val(i+1) <= 4 or i == 31
        for j,Y in enumerate(S):
            b, = Y
            assert S[dot(i,j)] == {comp(a,b)}
            assert answer(s,a,b,next(iter(S[star(i,j)])))
    assert S[31]=={()}
    return S


def threshold(S,s,length):
    return max((val(r+1) for r,X in enumerate(S)
                if any(at(a,0,s)<length for a in X)),default=-1)


def extend(S,s,m,w,promotions):
    # A promotion is a pair (positive new tag, actual mask).
    N,M = len(S),1<<m
    assert N<=M and s<=w and S[-1]=={()}
    _,dot,J = table(m)
    T = [set(S[x%N]) if x else {cut(w)} for x in range(M)]
    fail = set()
    for i,b in promotions:
        assert 0<i<M and len(b)<=s and clip(b,s) in S[i%N]
        assert not b or b[-1]<w
        if threshold(S,s,len(b))>=len(J[i]):
            fail.add(i)
        for j in range(M):
            target=dot(i,j)
            assert target>0
            for a in S[j%N]:
                T[target].add(comp(b,a))
    # The explicit formula works even on failure, except for the last class.
    assert bool(fail)==(T[-1]!={()})
    for x,Y in enumerate(T):
        assert {clip(y,s) for y in Y}==S[x%N]
    return T,fail


def verify(T,w,m,promotions,full=True):
    _,dot,J=table(m)
    assert T[0]=={cut(w)} and T[-1]=={()}
    lows=[tuple(min(at(a,x,w) for a in X) for x in range(max(map(len,X)))) for X in T]
    for i,b in promotions:
        assert b in T[i] and lows[i]==b
    if full:
        for i,X in enumerate(T):
            for j,Y in enumerate(T):
                k=dot(i,j)
                assert all(comp(a,b) in T[k] for a in X for b in Y)
                z=comp(lows[i],lows[j])
                assert len(lows[k])>=len(z) and all(a<=b for a,b in zip(lows[k],z))


def example(h,w,m):
    M,tr=generate(w,h)
    a,b,c=h[0],h[h[0]],h[h[h[0]]]
    assert h[c:] == ()
    assert all(answer(w,x,y,tr(x,y)) for x in M for y in M)
    masks=five(h,tr)
    s=c+1
    S=base(s,masks)
    P=list(zip(tags(m),masks))
    T,fail=extend(S,s,m,w,P)
    assert not fail
    verify(T,w,m,P)
    board={b[:i] for b in M|{cut(w)} for i in range(len(b)+1)}
    assert set.union(*T)<=board
    if h==(1,2,4,8):
        assert len(M)==116 and len(set(table(9)[2])-M)==25
        assert all(table(9)[2][i] not in M for i in (2,3,12))
        assert threshold(S,s,c)==3 and threshold(T,w,c+1)==4
        # At level 8, retaining h alone is impossible at this width.
        V,blocked=extend(S,s,8,w,[(1,h)])
        assert blocked=={1} and (8,) in V[-1]
    print(h,'level',m,'board',len(M),'class sizes',max(map(len,T)),
          'distinct masks',len(set.union(*T)),'pairs checked',len(T)**2)


def all_examples():
    count=0
    for w in range(6,13):
        for size in range(3,w):
            for h in combinations(range(1,w),size):
                a=at(h,0,w)
                b=at(h,a,w)
                c=at(h,b,w)
                if not c+1<w or len(h)>c:
                    continue
                try:
                    M,tr=generate(w,h)
                except ValueError:
                    continue
                masks=five(h,tr)
                S=base(c+1,masks)
                P=list(zip(tags(9),masks))
                T,fail=extend(S,c+1,9,w,P)
                assert not fail
                verify(T,w,9,P,False)
                assert threshold(T,w,c+1)==4
                count+=1
    print('Three-pass examples checked at level 9:',count)


def arbitrary_extensions():
    # Independent test of the obstruction formula on arbitrary input data.
    # A promoted map can extend a classical mask by one value at the new top.
    good=bad=0
    for n in range(1,7):
        N=1<<n
        S=[{f} for f in table(n)[2]]
        for m in (n,n+1):
            for i in range(1,1<<m):
                a,=S[i%N]
                if len(a)==n:
                    continue
                b=a+(n,)
                T,fail=extend(S,n,m,n+1,[(i,b)])
                if fail:
                    bad+=1
                else:
                    good+=1
                    if m<=5:
                        verify(T,n+1,m,[],True)
    print('Single promotions, success / obstruction:',good,bad)


def seven_test():
    st,dot,J=table(9)
    I=tags(9)+(st(1,3),st(st(1,3),1))
    assert I==(1,2,3,4,8,14,15)
    for i in I:
        for j in range(512):
            assert dot(i,j) not in I or dot(i,j)==i
    assert [len(J[i]) for i in I]==[4,4,4,4,4,3,5]
    assert [J[i][q] for i,q in zip(I,[3,3,3,3,3,2,4])]==[8,6,5,4,4,8,8]
    def run(w,items,board):
        h,r,g,q,u,f,z=items
        a=h[0]; b=h[a]; c=h[b]; v=g[a]; H=h[v]
        assert H<w
        for x,y,d in [(h,h,r),(r,h,g),(g,h,q),(q,q,u),(h,g,f),(f,h,z)]:
            assert answer(w,x,y,d)
        S=base(c+1,items[:5])
        P=[(i,clip(x,H+1)) for i,x in zip(I,items)]
        T,fail=extend(S,c+1,9,H+1,P)
        assert not fail
        assert threshold(T,H+1,c+1)==4
        assert threshold(T,H+1,H+1)==8
        assert all(a in board for X in T for a in X)
        verify(T,H+1,9,P)
        print('Seven masks through',H,'distinct masks',len(set.union(*T)),
              'max class size',max(map(len,T)))
    def prefixes(A):
        return {b[:t] for b in A for t in range(len(b)+1)}
    run(9,[J[i] for i in I],prefixes(set(J)))
    for h in [(1,2,4,8),(1,2,5,10,11)]:
        w=h[-1]+1
        M,tr=generate(w,h)
        L=five(h,tr)
        f=tr(h,L[2])
        run(w,L+(f,tr(f,h)),prefixes(M|{cut(w)}))


def sparse_examples():
    # Four chosen squares hold at every width despite failure of completeness.
    for w in range(9,120):
        h=(1,)+tuple(range(2,w,2))
        r=(0,)+tuple(range(2,w,2))
        g=(2,3)+tuple(range(4,w,2))
        q=(0,1,3,4)+tuple(range(8,w,2))
        u=(0,1,2,4)+tuple(range(8,w,2))
        for a,b,c in [(h,h,r),(r,h,g),(g,h,q),(q,q,u)]:
            assert answer(w,a,b,c)
        assert h[3]<2*h[2]
        def ext(prefix,fn):
            return clip(prefix+tuple(fn(x) for x in range(len(prefix),w)),w)
        h=ext((1,2,4,8),lambda x:x+8)
        r=(0,)+h[1:]
        g=(2,3)+h[2:]
        q=(0,1,3,4)+h[4:]
        u=(0,1,2,4)+h[4:]
        f=ext((0,4,8,10),lambda x:x+8)
        z=ext((),lambda x:x+4 if x<=8 else 2*x-4 if x<=12 else x+8)
        for a,b,d in [(h,h,r),(r,h,g),(g,h,q),(q,q,u),(h,g,f),(f,h,z)]:
            assert answer(w,a,b,d)
        if w>=26:
            assert (z[8],z[9],z[h[8]],z[h[9]])==(12,14,24,25)
            assert h[4]==12
            y=0
            for k in range(1,(w-5)//8+4):
                y=at(h,y,w)
                if k>=3:
                    assert y==4+8*(k-3)<w
    print('Sparse five- and seven-map families checked at widths 9 through 119.')


if __name__=='__main__':
    check_words()
    example((1,3,4,6),7,6)
    example((1,2,4,8),9,9)
    example((1,2,5,10,11),12,9)
    seven_test()
    sparse_examples()
    arbitrary_extensions()
    all_examples()
