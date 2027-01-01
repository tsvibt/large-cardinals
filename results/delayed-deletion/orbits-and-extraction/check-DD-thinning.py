# Provenance. Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/check-DD-thinning.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Verify the finite part of the example in §6 of DD-thinning.md.

Use Python 3.10 or later without -O. The finite core uses 4 for the last
position, subsequently stretched to omega, and 5 for the marker.
"""
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")

ORDER = (
    (0,1,2,3,4),
    (), (0,), (1,), (0,1), (2,), (0,2), (1,2),
    (0,1,2), (3,), (0,3), (1,3), (0,1,3), (2,3), (0,1,2,3),
    (4,), (0,4), (1,4), (0,1,4), (2,4), (0,1,2,4),
    (3,4), (0,1,3,4), (2,3,4), (0,2,4), (1,2,4),
)
RANK = {mask: i for i, mask in enumerate(ORDER)}
assert len(RANK) == len(ORDER)
MARKER = 5


def val(a, i):
    return a[i] if i < len(a) else MARKER


def first(a):
    return next((i for i, x in enumerate(a) if x != i), len(a))


def answers(a, b):
    if first(a) == MARKER:
        return [b]
    return [
        d for d in ORDER
        if RANK[d] < RANK[a]
        and first(d) == val(a, first(b))
        and all(val(d, val(a, x)) == val(a, val(b, x))
                for x in range(MARKER + 1))
    ]


for a, b in product(ORDER, repeat=2):
    assert answers(a, b), (a, b)
for a in ORDER[1:]:
    assert len(a) <= 4
    assert tuple(sorted(set(a))) == a
    assert all(0 <= x <= 4 for x in a)
    assert val(a, 4) == MARKER
    if 4 in a:
        assert a[:-1] in RANK and RANK[a[:-1]] < 14

short, long, right = (0,2), (0,2,4), (1,2)
assert answers(short, right) == [(2,)]
assert answers(long, right) == [(2,3,4)]
for a in ORDER[1:]:
    if a == (0,1,2,3):
        continue
    # Check every possible visible cut on the right of an old list.
    for i in range(len(a)):
        assert tuple(range(a[i])) in RANK
        assert RANK[tuple(range(a[i]))] < RANK[a]
print("Verified", len(ORDER)**2, "ordered pairs and the cut rules.")
print("Short-lift answers", answers(short, right))
print("Long-lift answers", answers(long, right))
