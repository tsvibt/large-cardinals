# Provenance. Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/check-DD-two-source.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Check the local implications in §4 of DD-two-source-obstruction.md.

Run with Python 3.10 or later, without -O. No third-party dependencies.
We enumerate all parent masks obeying (4), and all possible children
obeying the first-move equation and the three requested forward tests.
No rank assumption, embedding or complete-board existence is being tested.
"""
from itertools import combinations

if not __debug__:
    raise RuntimeError("Please run without -O")


def check_placement(s, first, second, third):
    """Place o, l, m, n at 0, first, second, third. The marker is s."""
    masks = [
        visible + (s,) * (s + 1 - size)
        for size in range(s + 1)
        for visible in combinations(range(s), size)
    ]

    def delta(mask):
        return next((i for i in range(s) if mask[i] != i), s)

    def invariant(mask):
        return (
            (delta(mask) in (0, first) or delta(mask) >= second)
            and (mask[0] in (0, first) or mask[0] >= second)
            and (mask[first] == first or mask[first] >= second)
            and (
                (mask[first] != second and mask[0] != second)
                or mask[second] >= third
            )
        )

    parents = [mask for mask in masks if invariant(mask)]
    children = {}
    for mask in masks:
        children.setdefault(delta(mask), []).append(mask)

    triples = middle_hits = interpolations = 0
    for a in parents:
        for b in parents:
            d = a[delta(b)]
            for answer in children[d]:
                if any(answer[a[i]] != a[b[i]] for i in (0, first, second)):
                    continue
                triples += 1
                assert invariant(answer), (a, b, answer)
                if d == second and second < answer[second] < third:
                    middle_hits += 1
                    inherited = (
                        delta(b) == second
                        and a[second] == second
                        and second < b[second] < third
                    )
                    direct = (
                        delta(b) == 0
                        and a[0] == second
                        and b[0] == first
                        and answer[second] == a[first]
                    )
                    assert inherited or direct, (a, b, answer)
                if answer[0] == second and second < answer[first] < third:
                    interpolations += 1
                    inherited = (
                        a[second] == second
                        and b[0] == second
                        and second < b[first] < third
                    )
                    primitive = (
                        delta(a) == first
                        and a[first] == second
                        and b[0] == first
                        and first not in a
                    )
                    assert inherited or primitive, (a, b, answer)
    return triples, middle_hits, interpolations


if __name__ == "__main__":
    rows = [
        check_placement(s, *marks)
        for s in range(4, 9)
        for marks in combinations(range(1, s), 3)
    ]
    totals = tuple(map(sum, zip(*rows)))
    assert len(rows) == 70 and totals == (900402, 37088, 14600)
    print("Placements", len(rows))
    print("Passing triples, middle hits, interpolations", totals)
