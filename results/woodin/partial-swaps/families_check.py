# Provenance. Imported 2026-12-31. Source: branch cardinals/virtual-woodin-partial-swaps, commit ac280d448445, path jobs/2026-12-31-virtual-woodin-partial-swaps/families_check.py in the project's private working repository.
# Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Check the eleven-letter example in families.md using Python 3 with assertions."""
from itertools import combinations, product

letters = set(range(11))
stages = [{0, 1}, {0, 1, 2}, {0, 1, 2, 6, 9}, letters]
rows = {a: {} for a in letters}
rows.update({6: {1: 3}, 7: {1: 3, 2: 4}, 8: {1: 4, 2: 5}, 9: {1: 4}})
intervals = {(0, 1): (6, 9), (0, 2): (10, 10), (1, 2): (10, 10)}
rule = [(1, 2, 3), (1, 2, 4)]
kept = {(0, 0)} | set(combinations(sorted(letters - {0}), 2))
assert len(kept) == 46


def edge(w, v):
    assert w > v
    data = (None,) + w + v
    for positions in rule:
        a, x, y = (data[p] for p in positions)
        if len({a, x, y}) == 3 and rows[a].get(x) != y:
            return False
    return True


def check():
    assert stages[-1] == letters and 0 in stages[0]
    for b, row in rows.items():
        assert all(x < y < b for x, y in row.items())
        assert all(row[x] < row[y] for x, y in combinations(sorted(row), 2))
    for v, w in combinations(sorted(kept), 2):
        assert not edge(w, v)
    for stage, following in zip(stages, stages[1:]):
        assert stage < following and max(stage) < max(following)
        for w in product(stage, repeat=2):
            if w not in kept:
                assert any(v < w and set(v) <= following and edge(w, v) for v in kept)

    for i, j in combinations(range(len(stages)-1), 2):
        lo, hi = max(stages[i]), max(stages[j])
        block = set(range(lo, hi + 1))
        u, v = intervals[i, j]
        assert {u, v} <= stages[j+1] and hi < u <= v
        family = set(range(u, v+1))
        for b in family:
            row = rows[b]
            assert set(row) <= block and all(y > hi for y in row.values())
            allowed = (set(range(hi + 1)) | stages[i]) - (block - set(row))
            for w in product(allowed, repeat=2):
                image = tuple(row.get(x, x) for x in w)
                assert (w in kept) == (image in kept)
        for l in range(j+1, len(stages)-1):
            for b, x in product(family & stages[l], block & stages[l]):
                assert any(rows[b].items() <= rows[c].items() and
                           rows[c].get(x) in stages[l+1] for c in family & stages[l+1])


if __name__ == "__main__":
    check()
    print(f"Passed on {len(letters)} letters and {len(kept)} kept words.")
    rows[8] = {1: 4, 2: 3}
    assert (1, 2) in kept and (rows[8][1], rows[8][2]) not in kept
    try:
        check()
    except AssertionError:
        print("Reversing the last extension fails, as expected.")
    else:
        raise AssertionError("A decreasing row passed.")
