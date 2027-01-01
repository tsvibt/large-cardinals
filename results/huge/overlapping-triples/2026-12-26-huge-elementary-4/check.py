# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-4/check.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Run python3 check.py with assertions. No dependencies."""
from itertools import product


def classical(n):
    size = 1 << n
    rows = [list(range(size))] + [None] * (size - 1)
    for x in range(size - 1, 0, -1):
        row = [0]
        v = (x + 1) % size
        while v:
            row.append(v)
            v = rows[v][(x + 1) % len(rows[v])]
        rows[x] = row
    return lambda a, b: rows[a][b % len(rows[a])]


def level(x):
    return (x & -x).bit_length() - 2 if x else 4  # 4 represents infinity


def action(S, mul, d):
    assert 0 in S
    masks = {}
    for x in S:
        row = {}
        assert mul(0, x) == x and mul(x, 0) == 0
        for y in S:
            xy = mul(x, y)
            assert xy in S and row.setdefault(d(y), d(xy)) == d(xy)
            assert (mul(x, mul(x, xy)) == 0) == (d(y) >= d(x))
            for z in S:
                assert mul(x, mul(y, z)) == mul(xy, mul(x, z))
        masks[x] = tuple(row[i] for i in sorted(row) if row[i] < 4)
    return masks


def composition(T, mul):
    def comp(p, q):
        while p and q:
            p, q = mul(p, q), p
        return p or q
    for p, q, r in product(T, repeat=3):
        assert comp(p, comp(q, r)) == comp(comp(p, q), r)
        assert mul(comp(p, q), r) == mul(p, mul(q, r))
        assert comp(p, q) == comp(mul(p, q), p)
    return comp


def realize(T, mul, F, h):
    comp = composition(T, mul)
    # The new bottom label indexed by a is a+1, odd, separate from even T.
    def op(p, q):
        if p in T:
            return mul(p, q) if q in T else 1 + comp(p, q - 1)
        a = p - 1
        return F(a, q) if q in T else mul(F(a, q - 1), h(a))
    for a in T:
        assert h(a) in T and F(a, 0) == 0
        assert F(a, F(a, h(a))) == 0
        for p in T:
            assert F(a, p) in T and F(a, F(a, F(a, p))) == 0
            assert mul(F(comp(p, a), p), h(comp(p, a))) == mul(p, h(a))
            Q = mul(F(a, p), h(a))
            assert F(a, h(p)) == mul(Q, h(a))
            for q in T:
                assert F(a, mul(p, q)) == mul(F(a, p), F(a, q))
                assert F(comp(p, a), mul(p, q)) == mul(p, F(a, q))
                assert F(a, F(p, q)) == mul(Q, F(a, q))
    S = T | {a + 1 for a in T}
    action(S, op, level)
    assert (level(1), level(op(1, 1)), level(op(1, op(1, 1)))) == (-1, 0, 1)
    return S, op


def main():
    mul = classical(5)
    B = set(range(32)) - {1, 5, 9, 17}
    T = set(range(0, 32, 2))
    masks = action(B, mul, level)
    assert len(set(masks.values())) == 25
    c = 25
    assert mul(24, c) == c
    assert {mul(a, c) for a in T} == B - T

    def code(x):
        return masks[x], level(mul(mul(x, c), 2)) if level(x) == 0 else None
    assert len({code(x) for x in B}) == 28
    assert {a: code(a)[1] for a in T if level(a) == 0} == {
        2: 2, 6: 3, 10: 3, 14: 4, 18: 2, 22: 4, 26: 4, 30: 4}
    print('28 labels, 25 masks, 28 signatures')

    # Extract the criterion's data from B, then construct a fresh 32-label table.
    F = lambda a, p: mul(mul(a, c), p)
    h = lambda a: mul(mul(a, c), c)
    S, op = realize(T, mul, F, h)
    def project(x):
        return x if x in T else mul(x - 1, c)
    assert {project(x) for x in S} == B
    for x, y in product(S, repeat=2):
        assert project(op(x, y)) == mul(project(x), project(y))
    print('32-label realization and 28-label quotient verified')

    edits = {(4, 2): 22, (8, 2): 26, (16, 2): 26}
    def bad(x, y):
        return edits.get((x, y), mul(x, y))
    M = action(T, mul, level)
    assert action(T, bad, level) == M
    assert all(M[mul(x, y)] == M[bad(x, y)] for x, y in product(T, repeat=2))
    assert all(mul(*pair) != value for pair, value in edits.items())
    for x in T:
        if sum(M[x] == M[y] for y in T) > 1:
            assert any(bad(p, q) == x for p, q in product(T - {0}, repeat=2))
    assert bad(16, 16) == bad(24, 24) == 0
    assert bad(16, 2) == bad(24, 2) == 26
    assert 2 == next(a for a in T if M[a] == (1, 3))
    assert M[4] == (0, 2, 3)
    print('Three edits preserve LD, all masks and all output masks')
    print('Cuts at 2 and 3 now agree on the crossing row')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    main()
