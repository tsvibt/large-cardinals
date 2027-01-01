# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-lower, commit 941b85baaf60, path jobs/2026-12-26-huge-lower-3/copies.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Run with Python 3.9+ and assertions. Check the five-mark example in copies.md."""
from pathlib import Path
import sys

# Use the earlier five-mark construction, on the huge-elementary branch.
# Point argv[1] at the directory containing probes.py and check.py.
sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
from probes import S, SEEDS, op, mask, level

assert __debug__
e = 0
c, b, _ = SEEDS
h = op(op(b, c), b)
p = 4


def cut(i, y):
    v = next(x for x in S if level(x) == i)
    return op(v, op(v, op(v, y)))


def read(t):
    return op(op(t, c), b)


u = op(h, cut(4, b))
reset = cut(p, u)
assert (u, reset) == (131050, 131066)
assert level(read(u)) == p and read(reset) == e
crossings = [(5, 6, 130960), (6, 8, 130608), (8, 16, 240)]
for q, r, x in crossings:
    assert (level(x), level(op(x, x)), level(op(x, op(x, x)))) == (p, q, r)


def act(f, z):
    for x in f:
        z = op(x, z)
    return z


all_labels = []
for j, (q0, _, _) in enumerate(crossings):
    D = sorted({cut(q0, t) for t in S if level(t) >= p})
    X = sorted({op(a, u) for a in D})
    assert u == cut(q0, u) and reset in X
    assert all(op(a, s) in X for s in X for a in D)
    maps = [()]
    for _, _, x in crossings[j:]:
        maps += [f + (x,) for f in maps]
    labels = {act(f, t) for f in maps for t in X}
    all_labels.append(labels)
    assert len(labels) == 1 + len(maps)*(len(X) - 1)
    assert all(mask(t) == (0, 2) for t in labels)
    assert all(read(act(f, t)) == act(f, read(t)) for f in maps for t in X)
    for h, (q, r, x) in enumerate(crossings[j:]):
        vj = cut(r, x)
        assert op(x, u) == op(vj, u)
        assert op(vj, op(vj, u)) == reset
        t = u
        for wanted in (p, q, r, 17):
            assert mask(t) == (0, 2) and level(read(t)) == wanted
            if wanted != 17:
                t = op(x, t)
        assert t == reset
        for i, f in enumerate(maps):
            for y in {cut(q0, z) for z in S}:
                target = act(maps[i + (1 << h)], y) if i < (1 << h) else cut(p, y)
                assert op(vj, act(f, y)) == target
    blocks = []
    for i, f in enumerate(maps):
        blocks.append(sorted({level(read(act(f,t))) for t in X} - {17}))
        assert act(f, reset) == reset
        for k, g in enumerate(maps):
            for a in D:
                if a == e:
                    continue
                for t in X:
                    want = reset if i < k else act(g, t) if i > k else act(f, op(a, t))
                    assert op(act(f, a), act(g, t)) == want
                for z in D:
                    want = e if i < k else act(g, z) if i > k else act(f, op(a, z))
                    assert op(act(f, a), act(g, z)) == want
    assert sum(blocks, []) == list(range(4, 4 + (q0 - p)*len(maps)))
    print(q0, len(D), len(X), len(labels), blocks)
assert all_labels[0] == all_labels[1] == all_labels[2]

# Matching the second endpoint on the seed fails on the next hidden label.
x, y = 130608, 240
z = op(130960, u)
assert op(x, op(x, u)) == op(y, u) == 130810
assert z == 131034 and level(read(z)) == 5 and z in all_labels[0]
assert op(x, op(x, z)) == reset
assert op(y, z) == 130554 and level(read(op(y, z))) == 9
assert mask(op(y,z)) == mask(reset) == mask(z)
