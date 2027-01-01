# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-lower, commit 941b85baaf60, path jobs/2026-12-26-huge-lower-4/loss.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Python 3.9+. Verify a loss of information at exactly the second application."""
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Enable assertions")
N = 1 << 18
X, A, B, C, T, W = 65776, 262092, 262124, 255, 260096, 261647


def build():
    # Only the small restriction below is used as an algebra. The recursive
    # array is a convenient way to specify it, independent of any LD theorem.
    rows = [list(range(N))] + [None] * (N - 1)
    for i in reversed(range(1, N)):
        y = (i + 1) % N
        row = [0]
        while y:
            assert y > i and y > row[-1]
            row.append(y)
            y = rows[y][(i+1) % len(rows[y])]
        rows[i] = row

    def op(i, j):
        return rows[i][j % len(rows[i])]

    s = {0, X, A, B, C, T, W}
    while True:
        new = s | {op(i, j) for i, j in product(s, repeat=2)}
        if new == s:
            break
        s = new
    s = sorted(s)
    return s, {i: {j: op(i, j) for j in s} for i in s}


S, table = build()
assert len(S) == 120
idx = {a: i for i, a in enumerate(S)}


def op(i, j):
    return table[i][j]


def d(i):
    return (i & -i).bit_length() - 1 if i else 18


def trajectory(x):
    return d(x), d(op(x, x)), d(op(x, op(x, x)))


def clip(level, x):
    u = next(i for i in S if d(i) == level)
    return op(u, op(u, op(u, x)))


# Check the laws directly on all inputs, including 1,728,000 LD triples.
assert sorted(set(map(d, S))) == [0, 2, 4, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18]
for i in S:
    assert op(0, i) == i and op(i, 0) == 0
    for j in S:
        assert (op(i, op(i, op(i, j))) == 0) == (d(i) <= d(j))
        ij = op(i, j)
        for k in S:
            assert op(i, op(j, k)) == op(ij, op(i, k))
marks = [0, 4, 8, 17]
witnesses = [W, op(op(X, X), W), op(X, W), X]
assert list(map(trajectory, witnesses)) == list(combinations(marks, 3))
print("elements", len(S), "witnesses", witnesses)


def row(i):
    return tuple(op(i, j) for j in S)


def compose(f, g):
    return tuple(f[idx[y]] for y in g)


def refine(both):
    p = {i: d(i) for i in S}
    while True:
        keys, nxt = {}, {}
        for i in S:
            key = (p[i], tuple(p[op(i,j)] for j in S))
            if both:
                key += (tuple(p[op(j,i)] for j in S),)
            nxt[i] = keys.setdefault(key, len(keys))
        if len(keys) == len(set(p.values())):
            return nxt
        p = nxt


def probe(i):
    return op(op(C, i), T)


right, full = refine(False), refine(True)
assert len(set(right.values())) == 100
assert len(set(full.values())) == 103
print("classes under right tests and full tests", len(set(right.values())), len(set(full.values())))
# M consists of distinct functions on the original table, before reduction.
M = {row(i) for i in S}
assert all(compose(f, g) in M for f, g in product(M, repeat=2))
D = {f for f in M if right[f[idx[A]]] != right[f[idx[B]]]}
assert compose(row(C), row(X)) == row(61695)
assert {d(f[idx[X]]) for f in D} == {12, 16}
xx = row(X)
a, b = A, B
images = {clip(6, i) for i in S}
assert len(images) == 7
assert clip(4, a) == clip(4, b) == 262140
assert all(clip(10, op(X, z)) == op(X, z) for z in images)
for j, (size, count) in enumerate([(109, 9), (57, 1), (26, 0), (25, 0)]):
    assert len(M) == size and len(M & D) == count
    if j == 1:
        assert M & D == {row(61695)}
        assert {z for z in S if right[op(z, a)] != right[op(z, b)]} == {C}
    assert row(a) == row(b)
    assert (full[a] == full[b]) == (j >= 2)
    assert (a, b) == [(A, B), (261372, 261884), (131068, 131068), (262140, 262140)][j]
    assert (probe(a), probe(b)) == [(253952, 0), (131072, 0), (0, 0), (0, 0)][j]
    assert len({full[i] for i in images}) == (7, 7, 6, 3)[j]
    print(j, "pair", a, b, "probe", probe(a), probe(b), "rows", size, "remaining tests", count)
    a, b = op(X, a), op(X, b)
    images = {op(X, y) for y in images}
    M = {compose(f, xx) for f in M}
