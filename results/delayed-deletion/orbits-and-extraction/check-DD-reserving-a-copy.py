# Provenance. Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/check-DD-reserving-a-copy.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite analogue of DD-reserving-a-copy.md, section 3.

The elementary calculation tests the forward square and first move only.
It does not test admission, ranks, or the selection argument.
"""
from itertools import combinations
from functools import cache


def masks(s):
    for size in range(s + 1):
        yield from combinations(range(s), size)


def value(a, i, s):
    return a[i] if i < len(a) else s


def first(a, s):
    return next((i for i in range(s) if value(a, i, s) != i), s)


def answers(a, b, d, s):
    if first(d, s) != value(a, first(b, s), s):
        return False
    return all(value(d, value(a, i, s), s) == value(a, value(b, i, s), s)
               for i in range(s + 1))


def lift(a, f, e):
    if a == tuple(range(f + 1)):
        return tuple(range(e + 1))
    if a == tuple(range(f)):
        return tuple(range(e))
    return tuple(e if i == f else i for i in a)


def verify(f):
    e = f + 2
    small = tuple(masks(f + 1))
    count = 0

    @cache
    def replies(left, clipped):
        return tuple(d for d in small if answers(left, clipped, d, f + 1))

    for a in small:
        r = len(a)
        if r >= f:
            continue
        for b in masks(e + 1):
            clipped = tuple(i for i in b if i < r)
            for d in replies(a, clipped):
                assert answers(lift(a, f, e), b, lift(d, f, e), e + 1), (f, a, b, d)
                count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions are required")
    counts = [verify(f) for f in range(2, 6)]
    print("Lifted answers for f = 2 through 5:", counts, "total", sum(counts))
    assert sum(counts) == 21056
