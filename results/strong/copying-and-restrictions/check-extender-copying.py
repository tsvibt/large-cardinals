# Provenance. Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/check-extender-copying.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Tests for extender-copying.md. Standard Python 3.10+, assertions enabled.
Only the finite arguments are tested here.
"""
from functools import cache
from itertools import product
from array import array


def words(h, d):
    return [w for i in range(1, d+1) for w in product(range(1, h+1), repeat=i)]


def push(s, b):
    return tuple(c for c in s if c >= b) + (b,)


@cache
def path(w):
    if not w:
        return ((),)
    p = path(w[:-1])
    return p + (push(p[-1], w[-1]),)


def read_history(w, v):
    """Return how many letters of w are matched on input v, and first finish.
    None denotes an overshoot. Later letters after a finish do not matter.
    """
    if not w:
        return 0, 0
    k = 0
    for t, a in enumerate(v, 1):
        if a > w[k]:
            return None, None
        if a == w[k]:
            k += 1
            if k == len(w):
                return k, t
    return k, None


@cache
def action(x, y):
    """Insertion from the word scan. None is undefined."""
    if not x or not y:
        return None
    w = x[:-1]
    k, stop = read_history(w, y[:-1])
    if k is None:
        return None
    if stop is None:
        return y if y[-1] < w[k] else None
    return y[:stop] + x[-1:] + y[stop:]


def tree_test(w, y):
    """Independent prefix tree criterion for code membership and totality."""
    p = path(y)
    seen = {s for s in path(w) if s <= p[-1]}
    previous = set(p[:-1])
    return seen <= previous, seen == previous


def tree_product(x, y):
    if not tree_test(x[:-1], y)[0]:
        return None
    a = path(x[:-1])[-1]
    if a > path(y)[-1]:
        return y
    pos = path(y).index(a)
    return y[:pos] + x[-1:] + y[pos:]


def cap(x, y, d):
    """Here () is the adjoined e, and None is undefined."""
    if x is None or y is None:
        return None
    if not x or not y:
        return y
    z = action(x, y)
    return () if z and len(z) > d else z


def test_words(h, d):
    W = words(h, d)
    H = [()] + W
    assert len({frozenset(path(w)) for w in H}) == len(H)
    for w, y in product(H, W):
        yes, full = tree_test(w, y)
        u = y[:-1]
        assert yes == (action(w+(1,), y) is not None)
        assert full == (w[:len(u)] == u and (w == u or y[-1] < w[len(u)]))
        assert set(path(w)) <= set(path(y)) or read_history(w, y)[1] is None
        assert (set(path(w)) <= set(path(y))) == (read_history(w, y)[1] is not None)
    for x, y in product(W, repeat=2):
        assert action(x, y) == tree_product(x, y)
    admissible = 0
    for x, y, z in product(W, repeat=3):
        xy, xz, yz = action(x, y), action(x, z), action(y, z)
        if xy and xz:
            assert bool(action(xy, xz)) == bool(yz)
        if xy and yz:
            assert bool(action(x, yz)) == bool(xz)
        if xy and xz and yz:
            admissible += 1
            assert action(x, yz) == action(xy, xz) is not None
    table = {(x, y): cap(x, y, d) for x, y in product(H, repeat=2)}
    for x, y, z in product(H, repeat=3):
        a, b, c = table[x,y], table[x,z], table[y,z]
        if None not in (a,b,c):
            assert table[x,c] == table[a,b] is not None
    print(f'h={h}, d={d}: {len(W)} visible codes, {admissible} admissible LD triples')
    return len(W)**3


def depth_two(h):
    # Integers below use 0 as a tag, separate from all generator indices.
    # () = e, (i,) = generator, (0,i) = extra, (i,j) = copied pair.
    W = words(h,2)
    L = [()] + W + [(0,i) for i in range(1,h+1)]
    assert len(set(L)) == (h+1)**2

    def op(x, y):
        if not x or not y:
            return y
        if not x[0]:
            return ()
        plain_y = len(y)==2 and y[0] != 0
        if len(x)==1:
            return () if plain_y else (x[0],y[-1])
        if plain_y:
            return y if x[0] > y[0] else ()
        return y if x[0] > y[-1] else (0,y[-1])

    T = {(x,y):op(x,y) for x,y in product(L, repeat=2)}
    for x, y, z in product(L, repeat=3):
        assert T[x,T[y,z]] == T[T[x,y],T[x,z]]
    for x, y in product(W+[()], repeat=2):
        t = cap(x,y,2)
        assert t is None or T[x,y] == t

    def level(x):
        return h+1 if not x else (x[0] if len(x)==2 else 0)
    for x, y in product(L, repeat=2):
        assert (T[x,T[x,y]] == ()) == (level(x) <= level(y))


def classical(n):
    """Classical table of size 2**n. The final element is encoded by 0."""
    m = 1 << n
    T = [array('I', range(m))]
    T.extend(array('I',[0])*m for _ in range(1,m))
    for i in range(m-1,0,-1):
        t = (i+1)%m
        T[i][1] = t
        for j in range(2,m):
            T[i][j] = T[T[i][j-1]][t]
    return T


def test_ladder(through):
    heights = [0]
    for n in range(1, through+1):
        T = classical(n)
        p = next(i for i in range(1,1<<n) if T[1][i] == 0)
        assert p & (p-1) == 0
        a = [1]
        while a[-1] != 0:
            a.append(T[1][a[-1]])
            assert len(a) <= (1<<n)
        d = len(a)-1
        assert d == heights[p.bit_length()-1]+1
        heights.append(d)
        for j in range(d):
            for i in range(j+1):
                assert T[a[i]][a[j]] == a[j+1]
    print('Single-generator depths from A_0 onward:',heights)


def test_inverses():
    def copied_once(v, i, b):
        if not v or v[0]<i:
            return v
        t = v[1:] if v[0]==i else v
        if not t or t[0] < b:
            t = ()
        elif t[0] == b:
            t = t[1:]
        return path((i,)+t)[-1]
    for v in words(4,5):
        if path(v)[-1] != v:
            continue
        for i,b in product(range(1,5),repeat=2):
            u = copied_once(v,i,b)
            assert len(u)<=len(v) and u<=v
    for q in range(1,30):
        v = (1,)*q
        assert path(v+(1,))[-1] == (1,)*(q+1)
        assert path(v+(2,1))[-1] == (2,1)


if __name__ == '__main__':
    assert __debug__
    tests = sum(test_words(h,d) for h,d in [(1,9),(2,5),(3,3),(4,3)])
    print('Total ordered triples tested before truncation:',tests)
    for h in range(1,10):
        depth_two(h)
    print('Sharp depth-two constructions passed for h=1 through 9.')
    test_ladder(10)
    test_inverses()
    print('All checks passed.')
