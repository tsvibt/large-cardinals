# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/measure-forest-check.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for the forest countdown. Python 3.10+, standard library only.

A forest is a tuple of trees, greatest first. A tree is a pair of forests.
The code treats a leaf as ((),()). Normalization merges equal values.
Run without -O so that the assertions are evaluated.
"""
from functools import cache, cmp_to_key
from itertools import product

EMPTY = ()

@cache
def compare(x, y):
    for s, t in zip(x, y):
        if s == t:
            continue
        a, b = s
        c, d = t
        k = compare(a, c)
        if k < 0:
            r = compare(b, (t,))
        elif k > 0:
            r = compare((s,), d)
        else:
            r = compare(b, d)
        if r:
            return r
    return (len(x) > len(y)) - (len(x) < len(y))

forest_key = cmp_to_key(compare)
tree_key = cmp_to_key(lambda s, t: compare((s,), (t,)))

def node(a, b):
    if len(b) == 1 and compare(a, b[0][0]) < 0:
        return b
    return ((a, b),)

def union(x, y):
    return tuple(sorted(x + y, key=tree_key, reverse=True))

@cache
def exact(n):
    if n == 0:
        return (EMPTY,)
    choices = set()
    for i in range(n):
        for j in range(n-i):
            for a, b, rest in product(exact(i), exact(j), exact(n-1-i-j)):
                t = node(a, b)
                if t == b:
                    continue
                if not rest or compare(t, rest[:1]) >= 0:
                    choices.add(t + rest)
    return tuple(sorted(choices, key=forest_key))

@cache
def marks(n):
    return tuple(sorted((v for i in range(n + 1) for v in exact(i)), key=forest_key))

def profile(x, tests):
    # One bin per mark and one per gap, including the exterior gaps.
    lo, hi = 0, len(tests)
    while lo < hi:
        mid = (lo+hi)//2
        r = compare(x, tests[mid])
        if r == 0:
            return 2*mid+1
        if r < 0:
            hi = mid
        else:
            lo = mid+1
    return 2*lo

def check(bound=5):
    universe = marks(bound)
    for i, x in enumerate(universe):
        assert all(compare(x, y) == -1 and compare(y, x) == 1
                   for y in universe[i+1:])
    for n in range(bound+1):
        tests = marks(n)
        p = {v: profile(v, tests) for v in universe}
        tables = {}
        for x, y in product(universe, repeat=2):
            z = node(x, y)
            assert compare(x, z) < 0 and compare(y, z) <= 0
            assert compare(z, ((x, y),)) == 0
            v = (profile(z, tests), profile(union(x, y), tests))
            assert tables.setdefault((p[x], p[y]), v) == v
        print(f"level {n}: {len(tests)} marked values, "
              f"{len(set(p.values()))} profiles seen, "
              f"{len(universe)**2} ordered pairs tested")
    x = EMPTY
    for n in range(9):
        assert x == marks(n)[-1]
        print(f"{n} nodes or fewer: {len(marks(n))} distinct values")
        x = node(x, EMPTY)
    x = marks(2)[-1]
    for n in range(2, 8):
        print("step", n-2, "budget", n, "index from 0", marks(n).index(x))
        x = marks(n+1)[marks(n+1).index(x)-1]

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please enable assertions.")
    check()
