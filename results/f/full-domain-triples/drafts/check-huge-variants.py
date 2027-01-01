# Provenance. Imported 2026-12-31. Source: branch cardinals/full-domain-triples-program, commit 4407ff324c48, path jobs/2026-12-26-full-domain-triples/drafts/check-huge-variants.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite examples for the four modifications of the triple principle.

Run with Python 3.10+ and assertions enabled. An optional project checkout
adds checks against the two five-mark tables of the original construction.
"""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
import sys


def classical(n):
    """Rows of A_n stored by period, with 0 standing for the last element."""
    size = 1 << n
    rows = [list(range(size))] + [None] * (size - 1)
    for a in reversed(range(1, size)):
        r = [0]
        b = (a + 1) % size
        while b:
            r.append(b)
            b = rows[b][(a + 1) % len(rows[b])]
        rows[a] = r

    def mul(a, b):
        return rows[a][b % len(rows[a])]

    def level(a):
        return (a & -a).bit_length() - 1 if a else n

    return mul, level


def generated(mul, seeds):
    seen = set(seeds) | {0}
    new = seen.copy()
    while new:
        products = {mul(x, y) for x in seen for y in new}
        products.update(mul(y, x) for x in seen for y in new)
        new = products - seen
        seen |= new
    return seen


def inspect_table(n, A, mul, level, cap):
    """Check closure, induced actions, comparison and identity laws.
    Left distributivity for the larger algebra is inherited from A_17.
    """
    levels = {level(x) for x in A}
    assert 0 in A and n in levels
    action = {}
    for x in A:
        assert mul(0, x) == x and mul(x, 0) == 0
        f = {}
        for y in A:
            xy = mul(x, y)
            assert xy in A
            assert f.setdefault(level(y), level(xy)) == level(xy)
            t = y
            for _ in range(cap):
                t = mul(x, t)
            assert (t == 0) == (level(x) <= level(y))
        action[x] = tuple(f.get(i) for i in range(n+1))
    return action


def path(x, action, level, length):
    s = [level(x)]
    while len(s) < length:
        s.append(action[x][s[-1]])
    return tuple(s)


def small_example():
    mul, level = classical(5)
    A = set(range(32))
    for a in A:
        for b in A:
            for c in A:
                assert mul(a, mul(b, c)) == mul(mul(a, b), mul(a, c))
    f = inspect_table(5, A, mul, level, 4)
    assert path(1, f, level, 4) == (0, 1, 2, 4)

    B = {x for x in A if mul(x, mul(x, mul(x, x))) == 0}
    assert B == A - {1}
    g = inspect_table(5, B, mul, level, 3)
    marks = (0, 1, 2, 4)
    for x, abc in zip((17, 13, 3, 2), combinations(marks, 3), strict=True):
        assert x in B and path(x, g, level, 3) == abc

    T = lambda y: mul(1, y)
    clip = lambda y: mul(16, mul(16, mul(16, y)))
    assert T(0) == 0 and level(16) == 4 and clip(1) == 17
    for y in B:
        assert T(y) in B and level(T(y)) == f[1][level(y)]
        assert clip(T(y)) == mul(17, y)
        for z in B:
            assert T(mul(y, z)) == mul(T(y), T(z))
    assert all(g[17][i] < 4 for i in range(2))
    assert not any(level(x) == 0 and g[x][0] == 1 and g[x][2] <= 4 for x in B)
    print('A_5: four points via 1. Delete 1: full domain and continuation via 17.')
    print('This four-mark example fails the extra-input test on the same marks.')


def obstruction():
    """All endomorphisms of a 28-element table under two level constraints."""
    mul, level = classical(5)
    B = generated(mul, [25, 2])
    assert B == set(range(32)) - {1, 5, 9, 17}
    masks = inspect_table(5, B, mul, level, 3)
    assert all(mul(x, mul(y, z)) == mul(mul(x, y), mul(x, z))
               for x in B for y in B for z in B)
    assert set(combinations((0,1,2,4),3)) <= {path(x, masks, level, 3) for x in B}
    assert masks[25] == (1,2,5,5,5,5)
    assert [x for x in B if level(x) == 4] == [16]
    assert {x for x in B if path(x, masks, level, 3) == (0,1,2)} == {25}
    assert {x for x in B if path(x, masks, level, 3) == (1,2,4)} == {2}
    assert mul(25, 25) == 26
    assert mul(16, mul(16, mul(16, 2))) == 18
    assert masks[26] == masks[18]

    def extend(s, t):
        h = {0: 0, 25: s, 2: t}
        while True:
            known = list(h)
            for x in known:
                for y in known:
                    rhs = mul(h[x], h[y])
                    if h.setdefault(mul(x,y), rhs) != rhs:
                        return None
            if len(h) == len(known):
                assert set(h) == B
                return h

    rows = {}
    for s in sorted(x for x in B if level(x) == 1):
        for t in sorted(x for x in B if level(x) == 2):
            h = extend(s, t)
            if h is None:
                continue
            action = (1,) + tuple(level(h[1 << i]) for i in range(1,5)) + (5,)
            assert action in ((1,2,4,5,5,5), (1,2,5,5,5,5))
            assert all(level(h[x]) == action[level(x)] for x in B)
            cap = lambda y: mul(16, mul(16, mul(16, y)))
            matches = tuple(x for x in B if all(mul(x, y) == cap(h[y]) for y in B))
            assert all(level(cap(h[y])) == masks[25][level(y)] for y in B)
            rows[s,t] = (action[2], matches)
    assert rows == {(2,12):(4,()), (10,28):(5,(25,)),
                    (18,28):(5,()), (26,28):(5,(25,))}
    print('28 elements: F holds on 0,1,2,4. Only (2,12) shifts all three steps.')
    print('Images of (25,2) -> (image of level 2, rows realizing the clip):', rows)


def extra_input_example():
    mul, level = classical(17)
    # An intermediate input lies strictly between the second and third marks.
    C = generated(mul, [15, 130944])
    assert len(C) == 46 and 65536 in C
    assert {level(x) for x in C} == {0, 4, 7, 8, 11, 12, 15, 16, 17}
    f = inspect_table(17, C, mul, level, 4)
    for x in C:
        for y in C:
            for z in C:
                assert mul(x, mul(y, z)) == mul(mul(x, y), mul(x, z))
    assert path(15, f, level, 4) == (0, 4, 8, 16)
    B = C - {15}
    g = inspect_table(17, B, mul, level, 3)
    triple_set = {path(x, g, level, 3) for x in B}
    assert set(combinations((0, 4, 8, 16), 3)) <= triple_set
    T = lambda y: mul(15, y)
    clip = lambda y: mul(65536, mul(65536, mul(65536, y)))
    assert clip(15) == 65551 and 65551 in B
    assert tuple(g[65551][i] for i in (0, 4, 7, 8)) == (4, 8, 11, 17)
    for y in B:
        assert T(y) in B and level(T(y)) == f[15][level(y)]
        assert clip(T(y)) == mul(65551, y)
    print('46 labels: 15 sends 0,4,7,8 to 4,8,11,16. Its clip in 45 labels sends 8 to infinity.')
    A = generated(mul, [131065, 65522, 13])
    assert len(A) == 1090
    assert {level(x) for x in A} == set(range(18))
    g = inspect_table(17, A, mul, level, 3)
    marks = (0, 1, 2, 16)
    assert path(131065, g, level, 3) == marks[:3]
    assert path(65522, g, level, 3) == marks[1:]
    witnesses = {path(x, g, level, 3): x for x in sorted(A)}
    assert all(t in witnesses for t in combinations(marks, 3))
    assert level(13) == 0 and g[13][:4] == (1, 4, 16, 17)
    print('A_17 subalgebra:', len(A), 'elements. Extra input via 13 on', marks)
    print('Triple witnesses:', [witnesses[t] for t in combinations(marks, 3)])


def old_construction(jobs):
    sys.path.insert(0, str((jobs / '2026-12-26-huge-elementary-8').resolve()))
    from uniform import labels, lift, restrict, verify
    for prune in (True, False):
        cert = dict(stages=[[], []], seeds=[])
        for k in (3, 4, 5):
            levels, seeds = verify(cert, require_six=False)
            D = levels[-1]
            if k < 5:
                cert = lift(D, seeds)
                if prune:
                    cert = restrict(cert)
        E = labels(D)
        assert len(E) == (2226 if prune else 6859)
        assert D.top == 16
        masks = {(D.d(x), tuple(D.d(D.mul(x, D.K(i))) for i in range(18))) for x in E}
        triples = {(s, f[s], f[f[s]]) for s, f in masks}
        gap, full = set(), set()
        for a, b, c, d in combinations(range(17), 4):
            if not set(combinations((a,b,c,d), 3)) <= triples:
                continue
            for s, f in masks:
                if s != a or f[a] != b:
                    continue
                if f[c] <= d:
                    gap.add((a,b,c,d))
                if f[b] == c and f[c-1] < d:
                    full.add((a,b,c,d))
        assert not gap and len(full) == 28
        assert not any(set(combinations(M, 4)) <= full for M in combinations(range(17), 5))
        print(len(E), 'old labels: no four-mark extra-input instance, no five-mark full-domain instance.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Please run with assertions enabled.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=Path, help='jobs directory of the checkout at 9f28ae89')
    args = parser.parse_args()
    small_example()
    obstruction()
    extra_input_example()
    if args.jobs:
        old_construction(args.jobs)
