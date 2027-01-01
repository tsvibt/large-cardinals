# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/check-dd-completion.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Python 3. No dependencies for the counterexample and Laver-table checks.
Optional: install python-sat. Use --survey for minimal boards and the
width-nine union, or --expand 9 for extensions through width nine.
The low-order bit is the leftmost position. The lists act on zero-based indices.
"""
from collections import defaultdict
from functools import lru_cache
import sys

BOARD = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44, 47, 48, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 75, 76, 79, 80, 95, 96, 111, 112, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 139, 140, 143, 144, 159, 160, 175, 176, 191, 192, 207, 240, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 267, 268, 271, 272, 273, 278, 287, 288, 303, 304, 319, 320, 335, 336, 351, 352, 367, 368, 383, 384, 399, 432, 447, 448, 463, 496, 511]
H = 278

def actions(n):
    return [tuple([i for i in range(n) if m >> i & 1] +
                  [n]*(n+1-m.bit_count())) for m in range(1<<n)]

def first(a):
    return next((i for i,j in enumerate(a) if i<j),len(a)-1)

def challenges(n, masks):
    F=actions(n)
    for i in masks:
        a=F[i]
        choices=defaultdict(list)
        for k in masks:
            c=F[k]
            choices[first(c),tuple(c[x] for x in a)].append(k)
        for j in masks:
            b=F[j]
            yield i,j,choices[a[first(b)],tuple(a[y] for y in b)]

@lru_cache(None)
def laver(n):
    N=1<<n
    rows=[None]*(N+1)
    rows[N]=list(range(1,N+1))
    for i in range(N-1,0,-1):
        r=[i+1]
        while r[-1]!=N:
            q=rows[r[-1]]
            r.append(q[i%len(q)])
        assert len(r)&(len(r)-1)==0
        rows[i]=r
    def mask(r):
        return sum(z & -z for z in
                   [r[(1<<t)-1] for t in range(len(r).bit_length()-1)])
    return tuple(mask(r) for r in rows[1:])

def check():
    F=actions(9)
    L=laver(9)
    assert len(set(L))==141 and L[:2]==(278,85)
    assert len(set(BOARD))==116 and set(BOARD)<set(L)
    assert 85 not in BOARD and H in BOARD
    assert {first(F[i]) for i in BOARD}==set(range(10))
    assert all(c for i,j,c in challenges(9,set(L)))
    assert all(c for i,j,c in challenges(9,BOARD))
    # Independently check by applying the two filters to the original list.
    def apply(a,x):return [v for t,v in enumerate(x) if a>>t&1]
    def valid(i,j,k):
        x=apply(i,range(9))
        y=apply(j,x)
        newloss=next((t for t in x if t not in y),9)
        return (first(F[k])==newloss and apply(i,apply(k,range(9)))==y)
    C={(i,j):r for i,j,r in challenges(9,BOARD)}
    for (i,j),r in C.items():
        assert valid(i,j,r[0])
        assert sum(1<<x for x in apply(j,apply(i,range(9)))) in BOARD
    assert C[H,H]==[21]
    X={H}
    sizes=[len(X)]
    while True:
        Y=X|{C[i,j][0] for i in X for j in X if len(C[i,j])==1}
        if X==Y:break
        X=Y
        sizes.append(len(X))
    assert X==set(BOARD) and sizes==[1,2,4,10,28,63,116]
    print('All 13,456 board pairs verified. Forced subboard sizes',sizes)
    print('Starter, unique self-answer, classical row 2:',
          *(format(i,'09b')[::-1] for i in (H,21,L[1])))
    print('Classical level 9 has',len(set(L)),'distinct actions.')

def survey():
    from pysat.solvers import Solver
    for n in range(1,10):
        F=actions(n)
        masks=range(1<<n)
        # Variable i+1 asserts the presence of mask i.
        with Solver(name='g4') as s:
            for i,j,c in challenges(n,masks):
                if i not in c and j not in c:
                    s.add_clause([-i-1,-j-1]+[k+1 for k in c])
            starters=[h for h in masks if h%2==0 and s.solve(assumptions=[h+1])]
            print('Width',n,'viable starters',len(starters),flush=True)
            if n==9:
                union={i for i in masks if s.solve(assumptions=[H+1,i+1])}
                assert union==set(laver(9))
                print('Union for starter 278 is exactly the level-9 family.')
                break
            # A separate enumeration for each starter, using a fresh solver
            # so that blocking clauses never carry over to another starter.
            clauses=[[-i-1,-j-1]+[k+1 for k in c] for i,j,c in challenges(n,masks)
                     if i not in c and j not in c]
            count=0
            for h in starters:
                with Solver(name='g4',bootstrap_with=clauses) as q:
                    q.add_clause([h+1])
                    while q.solve():
                        while True:
                            B={z-1 for z in q.get_model() if z>0}
                            q.add_clause([-i-1 for i in B])
                            if not q.solve(assumptions=[-i-1 for i in masks if i not in B]):
                                break
                        count+=1
                        assert h in B and all(c for i,j,c in challenges(n,B))
                        X=sorted({first(F[i]) for i in B}|{n})
                        def compress(i):
                            return sum(1<<X.index(F[i][x]) for x in X if F[i][x]<n)
                        L=laver(len(X)-1)
                        assert compress(h)==L[0]
                        assert {compress(i) for i in B}==set(L)
            print('All minimal boards have the classical projection:',count,flush=True)
            assert count==[0,1,2,4,7,16,34,83,233][n]

@lru_cache(None)
def table_product(m):
    N=1<<m
    rows=[None]*(N+1)
    rows[N]=list(range(1,N+1))
    for i in range(N-1,0,-1):
        r=[i+1]
        while r[-1]!=N:
            q=rows[r[-1]]
            r.append(q[i%len(q)])
        rows[i]=r
    return lambda a,b:rows[a][(b-1)%len(rows[a])]

def expansion(n):
    """Find a taggable subboard for each starter on each maximal board."""
    from pysat.solvers import Solver
    from itertools import combinations
    masks=range(1<<n)
    F=actions(n)
    C={(a,b):set(q) for a,b,q in challenges(n,masks)}
    @lru_cache(None)
    def candidates(h):
        options=[]
        for m in range(1,n+1):
            L=laver(m)
            J=actions(m)
            for mid in combinations(range(1,n),m-1):
                X=(0,)+mid+(n,)
                if any(F[h][x]!=X[J[L[0]][r]] for r,x in enumerate(X)):continue
                buckets=defaultdict(set)
                for a in masks:
                    if first(F[a]) in X:
                        buckets[tuple(F[a][x] for x in X)].add(a)
                options.append((m,[None]+[buckets[tuple(X[y] for y in J[l])] for l in L]))
        return options

    def label(h,B):
        for m,allowed in candidates(h):
            T=table_product(m)
            N=1<<m
            P=[None]+[B & A for A in allowed[1:]]
            if not all(P[1:]):continue
            # Each Boolean variable describes one possible tag-mask pair.
            V={(i,a):k for k,(i,a) in enumerate(
                ((i,a) for i in range(1,N+1) for a in P[i]),1)}
            with Solver(name='g4') as t:
                t.add_clause([V[1,h]])
                for i in range(1,N+1):
                    t.add_clause([V[i,a] for a in P[i]])
                while t.solve():
                    selected=set(t.get_model())
                    R={u for u,z in V.items() if z in selected}
                    assert (1,h) in R and all(i!=N or a==(1<<n)-1 for i,a in R)
                    fail=False
                    for i,a in R:
                        for j,b in R:
                            k=T(i,j)
                            if not any((k,c) in R for c in C[a,b]):
                                t.add_clause([-V[i,a],-V[j,b]]+
                                             [V[k,c] for c in C[a,b]&P[k]])
                                fail=True
                    if not fail:
                        return frozenset(a for i,a in R)
        return None

    # Block each tested board together with all its subsets. Any previously
    # blocked strict superset would also have blocked the current board.
    count=checks=0
    certs=defaultdict(list)
    with Solver(name='g4') as s:
        for (a,b),ans in C.items():
            if a not in ans and b not in ans:
                s.add_clause([-a-1,-b-1]+[c+1 for c in ans])
        s.add_clause([h+1 for h in masks if h%2==0])
        while s.solve():
            while True:
                B={z-1 for z in s.get_model() if z>0}
                s.add_clause([i+1 for i in masks if i not in B])
                if not s.solve(assumptions=[i+1 for i in B]):break
            count+=1
            for h in B:
                if h%2:continue
                checks+=1
                if any(Y<=B for Y in certs[h]):continue
                Y=label(h,B)
                if not Y:
                    print('Failed case',n,h,sorted(B),flush=True)
                    return False
                certs[h].append(Y)
    print('Width, maximal boards, starter checks',n,count,checks,flush=True)
    return True

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    check()
    if '--survey' in sys.argv:survey()

    if '--expand' in sys.argv:
        for n in range(1,int(sys.argv[sys.argv.index('--expand')+1])+1):
            if not expansion(n):break
