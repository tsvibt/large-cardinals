# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-lower, commit 941b85baaf60, path jobs/2026-12-26-huge-lower-5/width.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Pass the five-mark example directory containing probes.py and check.py."""
from functools import cache
from itertools import combinations, product
from pathlib import Path
import sys

assert __debug__
sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
from probes import SEEDS, S, level, op

marks = (0, 1, 2, 4, 16)
N = 17
assert level(0) == N and len(S) == 2932
assert tuple(SEEDS) == (131065, 131042, 12)
representatives = {level(x): x for x in S}


def at(x, i):
    return level(op(x, representatives[i]))


# Also check the absorbing alternative of the companion note on this table.
for a, b, c in combinations(marks, 3):
    rows = [x for x in S if at(x, a) == b]
    assert rows and all(at(x, c) == N for x in rows)
print("All 10 marked triples satisfy absorption.")


# Work with the three generators. Verify the schedule for their first records.
for i, g in enumerate(SEEDS):
    x = g
    powers = [level(x)]
    for _ in range(7):
        x = op(x, g)
        powers.append(level(x))
    p, q, r = marks[i:i+3]
    assert powers == [p, q, p, r, p, q, p, N]


@cache
def walk(z, t):
    """Subtree size below t, hits of t, maximum depth, longest path to t.

    Size and depth count the starting vertex if below t. The last component
    counts edges, and is -1 if there is no path. Stop at the first level >= t.
    """
    if level(z) >= t:
        return (0, int(level(z) == t), 0, 0 if level(z) == t else -1)
    children = [walk(op(z, g), t) for g in SEEDS]
    far = max(c[3] for c in children)
    return (1 + sum(c[0] for c in children), sum(c[1] for c in children),
            1 + max(c[2] for c in children), 1 + far if far >= 0 else -1)


size, height = 1, 0
print("cut, size, height, hits by first letter, longest hit")
for t in range(N+1):
    data = [walk(g, t) for g in SEEDS]
    assert 1 + sum(c[0] for c in data) == size
    assert max(c[2] for c in data) == height
    if t == N:
        print(t, size, height)
        assert height == len(S)-1 and size.bit_length() == 240
        break
    hits = [c[1] for c in data]
    longest = 1 + max(c[3] for c in data)
    assert 1 <= longest <= height+1
    print(t, size, height, hits, longest)
    allowed = {i for i in range(len(SEEDS)) if marks[i] == t or marks[i+1] <= t <= marks[i+2]}
    assert {i for i, n in enumerate(hits) if n} == allowed
    size *= 1 + sum(hits)
    height += longest

# After any visit strictly inside a gap, a word first reaching a higher
# level in this same gap (possibly the upper mark) must resume as indicated.
for j, (p, q) in enumerate(zip(marks, marks[1:])):
    for z in S:
        t = level(z)
        if p < t < q:
            for i, g in enumerate(SEEDS):
                if i != j-1:
                    assert all(walk(op(z, g), s)[1] == 0 for s in range(t+1, q+1))
print("Interior continuation rule passed.")


def small_cover():
    """Run the word reconstruction explicitly for four levels, two generators."""
    letters = "ab"
    codes = dict(zip(letters, SEEDS))
    # First four *levels*, including unmarked level 3.
    cut = 4
    words = {"": 0}
    front = [""]
    while front:
        w = front.pop()
        for a in letters:
            x = op(words[w], codes[a])
            if level(x) < cut:
                words[w+a] = x
                front.append(w+a)
    assert len(words) == 252
    d = {"": cut}
    current = {""}
    for t in range(cut):
        new = {u+a for u in current for a in letters
               if u+a in words and level(words[u+a]) == t}
        assert new and not (current & new)
        extra = {u+v: d[v] if v else t for u in new for v in current}
        assert len(extra) == len(new) * len(current) and not (current & extra.keys())
        current.update(extra)
        d.update(extra)
    assert current == words.keys() and all(d[w] == level(words[w]) for w in words if w)

    @cache
    def mul(u, v):
        if not u or not v:
            return v
        if len(v) == 1:
            return u+v if u+v in words else ""
        return mul(mul(u, v[:-1]), mul(u, v[-1]))

    for u, v in product(words, repeat=2):
        assert (mul(u, mul(u, mul(u, v))) == "") == (d[u] <= d[v])
        for a in letters:
            if v+a not in words:
                assert mul(mul(u, v), mul(u, a)) == ""
    print("Word reconstruction passed on the 252-element cover at cut 4.")


small_cover()
