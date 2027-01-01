# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-fixed-huge-candidates/check.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Run python3 check.py with assertions on. Standard library, Python 3.9+."""
from functools import cache
from itertools import combinations, product

MARKS = (0, 1, 2, 4, 16)
N = MARKS[-1] + 1
FULL = tuple(range(N))


def find_red():
    """Adding edges may invalidate copies. Only a verified fixed point counts."""
    red = set(combinations(MARKS, 3))
    while True:
        old = red.copy()
        copies = {}
        for p, q, r in sorted(old):
            f = list(range(p)) + [q]
            for t in range(p + 1, q + 1):
                lower = [2*f[y] - f[x] for x, y, z in old if z == t]
                f.append(max([f[-1] + 1] + lower))
            assert f[-1] <= r
            f[-1] = r
            copies[p, q, r] = f
            for x, y, z in old:
                if z <= q:
                    red.add((f[x], f[y], f[z]))
        if red == old:
            return red, copies


def check_red(red, copies):
    assert set(combinations(MARKS, 3)) <= red <= set(combinations(FULL, 3))
    for p, q, r in red:
        f = copies[p, q, r]
        assert len(f) == q+1 and f[:p] == list(range(p))
        assert f[p] == q and f[q] == r
        assert all(x < y for x, y in zip(f, f[1:]))
        assert all((f[x], f[y], f[z]) in red for x, y, z in red if z <= q)


def first(a):
    return next((i for i, x in enumerate(a) if i != x), len(a))


@cache
def gaps(a, b):
    """Necessary for an increasing map sending a(i) to a(b(i))."""
    return all(a[b[i]] - a[b[i-1]] >= a[i] - a[i-1]
               for i in range(1, len(b)) if b[i] < len(a))


def candidates(a, b):
    """Fill gaps in order, stopping after the final forced output."""
    d = first(b)
    if d >= len(a):
        yield FULL
        return
    c = list(range(a[d]))
    for i in range(d, len(b)):
        if b[i] >= len(a):
            break
        c += [None]*(a[i]-len(c)) + [a[b[i]]]

    def fill(i):
        while i < len(c) and c[i] is not None:
            i += 1
        if i == len(c):
            yield tuple(c)
            return
        upper = next(x for x in c[i+1:] if x is not None)
        for t in range(c[i-1] + 1 if i else 1, upper):
            c[i] = t
            yield from fill(i+1)
        c[i] = None

    yield from fill(0)


def find_board():
    board = [(1, 2), (0, 2, 4), (0, 1, 4, 5, 16)]
    seen = set(board)
    while True:
        n = len(board)
        for a, b in product(board[:n], repeat=2):
            for c in candidates(a, b):
                if c in seen:
                    break
                if gaps(c, c) and all(gaps(c, u) and gaps(u, c) for u in board):
                    board.append(c)
                    seen.add(c)
                    break
            else:
                raise ValueError((a, b))
        if len(board) == n:
            gaps.cache_clear()
            return board


def check_board(board):
    """Independent verification uses full maps including the marker."""
    assert len(set(board)) == len(board)
    assert all(tuple(sorted(set(a))) == a and set(a) <= set(FULL) for a in board)
    maps = [a + (N,)*(N+1-len(a)) for a in board]
    d = {a: next((i for i in FULL if a[i] != i), N) for a in maps}
    assert all(d[a] == N or a[a[a[d[a]]]] == N for a in maps)
    triples = {(d[a], a[d[a]], a[a[d[a]]]) for a in maps if a[a[d[a]]] < N}
    assert set(combinations(MARKS, 3)) <= triples
    for a in maps:
        replies = {(d[c], tuple(c[i] for i in a)) for c in maps}
        for b in maps:
            assert (a[d[b]], tuple(a[i] for i in b)) in replies
    return len(triples)


if __name__ == '__main__':
    red, copies = find_red()
    check_red(red, copies)
    print('red triples', len(red))
    board = find_board()
    print('masks', len(board), 'pairs', len(board)**2, 'board triples', check_board(board))


def check_algebra():
    # Classical level 5, omitting the generator 1 after computing the table.
    size = 32
    table = [None]*size
    table[0] = list(range(size))
    for x in range(size-1, 0, -1):
        row = [0]
        y = (x+1) % size
        for _ in range(size-1):
            row.append(y)
            y = table[y][(x+1) % size]
        table[x] = row

    def op(a, b):
        return table[a][b]

    def kills(a, b):
        return op(a, op(a, op(a, b))) == 0

    def level(x):
        return (x & -x).bit_length()-1 if x else 5

    universe = set(range(32)) - {1}
    for x in universe:
        assert op(0, x) == x and op(x, 0) == 0 and kills(x, x)
        for y in universe:
            assert op(x, y) in universe
            assert kills(x, y) == (level(x) <= level(y))
            for z in universe:
                assert op(x, op(y, z)) == op(op(x, y), op(x, z))

    for triple, a in zip(combinations((0, 1, 2, 4), 3), (9, 13, 3, 2)):
        assert triple == (level(a), level(op(a, a)), level(op(a, op(a, a))))
    print('4 marked classes verified in a 31-element algebra')


if __name__ == '__main__':
    check_algebra()
