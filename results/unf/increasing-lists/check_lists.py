# Provenance. Imported 2026-12-31. Source: branch cardinals/unf-increasing-lists, commit 350968181299, path jobs/2026-12-31-unf-increasing-lists/check_lists.py in the project's private working repository.
# Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Test finite increasing lists, with no third-party packages. Run python3 check_lists.py."""
from itertools import product
from check_cubes import check_jumps, prune

if not __debug__:
    raise RuntimeError("Enable assertions")


def table(N, exceptions):
    return [tuple(exceptions.get(y, range(y))) for y in range(N + 1)]


def audit(S):
    indices = range(len(S))
    d = list(map(len, S))
    c, H, rows = [], [], []
    for y, s in enumerate(S):
        assert sorted(set(s)) == list(s) and set(s) <= set(range(y))
        c.append(next(i for i in range(y + 1) if i not in s))
        rows.append(s + (y,) + (c[y],) * (len(S) - d[y] - 1))
        H.append(0 if d[y] == y else 1 + H[d[y]])
    good = {y for y in indices if c[y] < d[y] < rows[y][c[y]]}
    even = {y for y in good if H[d[y]] % 2 == 0}
    for y, f in enumerate(rows):
        assert f[y] == c[y]
        for x in range(d[y]):
            h = f[x]
            for z in range(d[y]):
                assert f[rows[x][z]] == rows[h][f[z]]
            assert (d[h], c[h]) == (f[d[x]], f[c[x]])
            assert H[h] == H[x]
            if x in good and y in good:
                assert h in good
            if x in even and y in even:
                assert h in even
        if y in even:
            for i in range(d[y] + 1):
                assert H[f[i]] // 2 == H[i] // 2
    return d, c, H, rows, even


def rounds(S):
    I = set(range(1, len(S)))
    history = [I]
    while I:
        traces = {k: set() for k in I}
        for y in I:
            k = len(S[y])
            if k in I:
                traces[k].add(tuple(i for i in S[y] if i <= k))
        I = {k for k in I if all(tuple(range(a)) in traces[k] for a in range(k+1))}
        assert len(I) < len(history[-1])
        history.append(I)
    return history


def extract(S, chain):
    """Use the weaker size-descent version. Chain is supplied in ascending order."""
    d, c, H, rows, even = audit(S)
    for k, u in zip(chain, chain[1:]):
        assert 0 < k < u and d[u] == k and H[k] + 1 == H[u]
        for a in range(k):
            assert any(d[y] == k and tuple(i for i in S[y] if i <= k) == tuple(range(a))
                       for y in range(k+1, u+1))
    marks = [k for k in chain if H[k] % 2 == 0]
    offset = len(S)
    jumps = {offset+y: rows[y][:d[y]+1] for y in even}
    copies = {(offset+y, offset+x): offset+rows[y][x]
              for y, x in product(even, repeat=2) if x < d[y]}
    result = prune((list(range(offset)), jumps, copies), marks)
    assert check_jumps(result)[0] == marks
    return marks, len(result[1])


if __name__ == '__main__':
    minimal = table(10, {3: (2,), 7: (4,5,6), 8: (0,5,6), 9: (0,1,6), 10: (0,1,2)})
    assert rounds(minimal)[1:] == [{1,3}, {1}, set()]
    print("Second-round minimum example:", rounds(minimal))
    print("Extracted marks and number of labels:", extract(minimal, [1,3,10]))
    prior = table(18, {3: (2,), 9: (*range(6),8), 11: (6,7,8,9,10),
                       12: (0,5,6,11), 13: (6,7,8,9), 14: (6,),
                       15: (0,1,6,14), 16: (2,), 17: (0,1,2,16)})
    d, c, H, rows, even = audit(prior)
    assert len(even) == 9
    print("Earlier ordered example: 9 good rows with even domain depth.")
    # The older example supplies four marks directly. In this test use its own
    # component minima, independently of the new height argument.
    offset = len(prior)
    labels = {offset+y: rows[y][:d[y]+1] for y in even}
    products = {(offset+y, offset+x): offset+rows[y][x]
                for y, x in product(even, repeat=2) if x < d[y]}
    marks = [0,1,4,18]
    old = (list(range(offset)), labels, products)
    assert check_jumps(old)[0] == marks and check_jumps(prune(old,marks))[0] == marks
    print("Recovered the earlier example's four roots:", marks)
    valid = 0
    for bits in range(1 << 15):
        S = [tuple(i for i in range(y) if bits >> (y*(y-1)//2 + i) & 1) for y in range(6)]
        M = [s + (y,) + (next(i for i in range(y+1) if i not in s),)*(5-len(s))
             for y,s in enumerate(S)]
        if all(M[y][M[x][z]] == M[M[y][x]][M[y][z]] for y,s in enumerate(S)
               for x,z in product(range(len(s)),repeat=2)):
            valid += 1
            audit(S)
            assert len(rounds(S)) <= 3
    print("All 32768 six-index graphs tested, row law passed:", valid)
