# Provenance. Imported 2026-12-31. Source: branch cardinals/unf-variants, commit a87919a0b174, path jobs/2026-12-29-unf-variants/check_unf.py in the project's private working repository.
# Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Direct check of a four-component linearly ordered table. Python 3, no dependencies."""

# Only the strictly moved part is listed, keyed by the first input moved.
runs = [
    (0, [2, 3]), (6, [8, 9]), (0, [6, 7, 8, 9, 10, 11]),
    (1, [5, 6, 11, 12]), (0, [6, 7, 8, 9, 13]),
    (0, [6, 14]), (2, [6, 14, 15]), (0, [2, 16]), (3, [16, 17]),
]
X = range(19)
M = [[min(y, i) for i in X] for y in X]
for c, values in runs:
    y = values[-1]
    M[y] = list(range(c)) + values + [c] * (len(X)-c-len(values))

def verify(M):
    X = range(len(M))
    edges = [set() for _ in X]
    tests = 0
    for y, row in enumerate(M):
        assert len(row) == len(X) and set(row) <= set(X)
        assert max(row) == y
        c, d = row[y], row.index(y)
        if c == y:
            assert row == [min(y, i) for i in X]
        else:
            assert c < d < y and row[c] > d
            assert row[:c] == list(range(c))
            assert all(row[i] < row[i+1] for i in range(d))
            assert all(t == c for t in row[d+1:])
        for i, j in enumerate(row):
            if i < j:
                edges[j].add(i)
        for x in range(d):
            for z in range(d):
                assert row[M[x][z]] == M[row[x]][row[z]]
                tests += 1
    normal = []
    for j, preds in enumerate(edges):
        choices = {normal[i] for i in preds} or {j}
        assert len(choices) == 1
        normal.append(choices.pop())
    roots = sorted(set(normal))
    for b,t in zip(roots, roots[1:]):
        assert {M[y][y] for y in range(b+1,t) if M[y][b] == y} == set(range(b))
    return roots,normal,tests

if __name__ == '__main__':
    roots, normal, tests = verify(M)
    assert roots == [0,1,4,18]
    print("Roots", roots)
    print("Normal forms", normal)
    print("Distributivity instances", tests)
