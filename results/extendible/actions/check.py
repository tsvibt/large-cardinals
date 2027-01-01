# Provenance. Imported 2026-12-31. Source: branch cardinals/extendible-actions, commit 3adeee4ab89a, path jobs/2026-12-26-extendible-actions/check.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Construct both tables, verify all triples and count trajectories."""
from math import factorial
import argparse


def tables(m):
    # At stage zero the future-jump H_i has index i.
    n = m + 1
    mul = [list(range(n))] + [[i] * n for i in range(1, n)]
    app = [list(range(n))] + [[0] * n for _ in range(1, n)]
    tags = {i: i for i in range(1, n)}
    for r in range(1, m + 1):
        # A has block index 0, B has block 1, C_h has block 1+h-r.
        n = len(app)
        size = (m - r + 2) * n
        new_mul, new_app = [], []
        for x in range(size):
            a, p = divmod(x, n)
            row_mul, row_app = [], []
            for y in range(size):
                b, q = divmod(y, n)
                if a == 0:
                    xy = b * n + mul[p][q]
                    star = xy if b else app[p][q]
                elif a == 1:
                    if b:
                        tag = tags[r + b - 1]
                        xy = n + mul[p][tag]
                        star = app[p][tag]
                    else:
                        xy, star = x, 0
                else:
                    xy, star = x, 0
                row_mul.append(xy)
                row_app.append(star)
            new_mul.append(row_mul)
            new_app.append(row_app)
        tags = {i: n * (1 + i - r) for i in range(r + 1, m + 1)}
        mul, app = new_mul, new_app
    return mul, app


def verify(m):
    c, a = tables(m)
    n = len(a)
    assert n == (m + 1) * factorial(m + 1)
    domain = list(range(n))
    assert a[0] == c[0] == domain
    rows = [{y for y in domain if a[x][a[x][y]] == 0} for x in domain]
    levels = sorted({len(u) for u in rows}, reverse=True)
    d = [levels.index(len(u)) for u in rows]
    assert d[0] == m + 1 and all(d[x] < d[0] for x in domain[1:])
    pairs = {(d[x], d[a[x][x]]) for x in domain[1:] if a[x][x]}
    assert pairs == {(i, j) for j in range(m + 1) for i in range(j)}
    # The chosen anchor at each nonfinal stage is the first element
    # of block B. Its index is the size of the preceding algebra.
    anchors = [sum(d.count(j) for j in range(i + 1, m + 2)) for i in range(m)]
    line = []
    for i in range(m + 1):
        if i < m:
            line.append(anchors[i])
        assert all(d[t] == i for t in line)
        images = [a[p][t] for t in line for p in domain if d[p] > i]
        assert sorted(images) == [x for x in domain if d[x] == i]
        if i < m:
            line = [a[anchors[i]][t] for t in line]
    for x in domain:
        assert a[x][0] == 0 and c[x][0] == x
        for y in domain:
            assert (y in rows[x]) == (d[x] <= d[y])
            assert c[a[x][y]][x] == c[x][y]
            for z in domain:
                assert c[c[x][y]][z] == c[x][c[y][z]]
                assert a[c[x][y]][z] == a[x][a[y][z]]
                assert a[x][c[y][z]] == c[a[x][y]][a[x][z]]
                assert a[x][a[y][z]] == a[a[x][y]][a[x][z]]
    print(f'm={m} size={n} levels={[d.count(i) for i in range(m+2)]} '
          f'pairs={len(pairs)} triples=0 distinct_star_rows={len(set(map(tuple,a)))}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max', type=int, default=3, choices=range(1, 5))
    args = parser.parse_args()
    for m in range(1, args.max + 1):
        verify(m)
