# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/check-delayed-deletion.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for Delayed deletion and the strength of finite filters.
Run with python3 check-delayed-deletion.py, Python 3.10+. No dependencies.
The proof involving arbitrary ordinal notations is in the accompanying note.
"""
from functools import cache
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Please enable Python assertions")


@cache
def keep(a):
    return tuple(i for i, bit in enumerate(a) if bit == '1')


@cache
def apply(a, b):
    return tuple(t for i, t in enumerate(keep(a)) if b[i] == '1')


def mask(n, indices):
    y = ['0']*n
    for i in indices:
        y[i] = '1'
    return ''.join(y)


@cache
def universe(n):
    return tuple(''.join(t) for t in product("01", repeat=n))


def hole(a):
    return (a+'0').index('0')


def start(a, b):
    n = len(a)
    return (keep(a)+(n,)* (n+1))[hole(b)]


def options(a, b, pool):
    return {c for c in pool if hole(c) == start(a,b)
            and apply(c,a) == apply(a,b)}


def grow(seed):
    n = len(seed)
    pool = universe(n)
    s = {seed}
    # A deterministic tie-break for examples only, not part of the principle.
    while True:
        new = set()
        for a,b in product(s, repeat=2):
            cs = options(a,b,pool)
            if not cs:
                return None
            new.add(min(cs, key=lambda c: c[::-1]))
        if new <= s:
            return s
        s.update(new)


def check_board(s):
    assert all(options(a,b,s) for a,b in product(s, repeat=2))


def passes(seed):
    data = list(range(len(seed)))
    assert seed[0]=='0'
    k = 0
    while data:
        data = [t for i,t in enumerate(data) if seed[i]=='1']
        k += bool(data)
    return k


def no_ld(s):
    u = universe(5)
    for a,b,d,result in [('11100','10100','01100','00100'),
                         ('11110','10101','01100','00110')]:
        assert {a,b,d} <= s
        assert options(a,b,u) == {'10100'}
        assert options(a,d,u) == {'01100'}
        bd = options(b,d,u)
        assert bd and bd <= s
        assert {y for z in bd for y in options(a,z,u)} == {result}
    print('Verified incompatible distributivity requirements on the same pair.')


def laver(n):
    # Direct zero-based table calculation. Independent of board generation.
    m = 1 << n
    tab = [[0]*m for _ in range(m)]
    tab[0] = list(range(m))
    for r in reversed(range(1,m)):
        for x in range(1,m):
            y = tab[r][x-1]
            tab[r][x] = tab[y][(r+1)%m]
    words = []
    for row in tab:
        hits = []
        for i in range(n):
            z = row[1 << i]
            if z:
                hits.append((z & -z).bit_length()-1)
        assert hits == sorted(set(hits))
        words.append(mask(n,hits))
    for a,b in product(range(m),repeat=2):
        p,q,r = words[a],words[b],words[tab[a][b]]
        assert hole(r)==start(p,q) and apply(p,q)==apply(r,p)
    return set(words)


def compatible(s, ranks):
    n = len(next(iter(s)))
    by_hole = [[] for _ in range(n+1)]
    for a in s:
        by_hole[hole(a)].append(a)
    queries = [sum(1<<i for i in t) for t in combinations(range(n),ranks)]
    full = (1<<n)-1
    for a,b in product(s,repeat=2):
        ab = apply(a,b)
        matches = []
        for c in by_hole[start(a,b)]:
            ca = apply(c,a)
            if ca==ab:
                break
            mismatch = sum(1<<j for j,(x,y) in enumerate(
                zip(ab+(n,)*n,ca+(n,)*n)) if x!=y)
            matches.append(full ^ mismatch)
        else:
            if any(not any(q & t == q for t in matches) for q in queries):
                return False
    return True


def separate(r):
    h = 2*r+1
    n = 2*h
    s = {mask(n,range(i)) for i in range(n+1)}
    s.update('0'*h + tail for tail in universe(h))
    s.remove(mask(n,range(h,n-1,2)))
    assert compatible(s,r)
    a = '1'*(n-1)+'0'
    b = mask(n,range(h,n,2))
    assert a in s and b in s
    assert not any((apply(c,a)+(n,))[:r+1] == (apply(a,b)+(n,))[:r+1]
                   for c in s)
    print('Rank separation:', r, 'vs', r+1, 'on', len(s), 'masks')


@cache
def forests(size):
    # A forest is a tuple of trees. A tree is its forest of children.
    if not size:
        return ((),)
    return tuple((x,)+y for k in range(size)
                 for x in forests(k) for y in forests(size-1-k))


def parents(forest):
    v = []

    def visit(f,p):
        for children in f:
            v.append(p)
            visit(children,len(v))
    visit(forest,0)
    return tuple(v)


def descend(f,n):
    last=f[-1]
    if not last:
        return f[:-1]
    if not last[-1]:
        return f[:-1]+(last[:-1],)*(n+1)
    return f[:-1]+(descend(last,n),)


def copy_rule(ps,n):
    t = ps[-1]
    if not t:
        return ps[:-1]
    block = ps[t-1:-1]
    return ps[:t-1]+tuple(p if p<t else p+j*len(block)
                          for j in range(n+1) for p in block)


def forest_check():
    count = 0
    for k in range(1,9):
        for f in forests(k):
            for n in range(7):
                assert parents(descend(f,n))==copy_rule(parents(f),n)
                count += 1
    print('Forest rewrite checks:',count)


if __name__ == '__main__':
    for n in range(1,9):
        rows = laver(n)
        if n==5:
            assert '01011' not in rows
    print('Laver board equations verified at levels 1 to 8.')
    for seed,k,size in [('0',0,2), ('01',1,4), ('011',2,8),
                        ('01101',3,26), ('01011',2,8)]:
        s = grow(seed)
        assert s is not None and len(s)==size and passes(seed)==k
        check_board(s)
        print(seed, 'passes', k, 'board size',len(s))
        if seed=='01101':
            no_ld(s)
    for n in range(1,9):
        shifts={mask(n,list(range(p))+list(range(p+gap,n)))
                for p in range(n+1) for gap in range(1,n+1)}
        assert compatible(shifts,1)
    print('One-rank shift boards verified through width 8.')
    for r in range(1,4):
        separate(r)
    forest_check()

