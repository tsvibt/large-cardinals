# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-fixed-huge-candidates/digits.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Exhaustive small checks for the digit construction. Run python3 digits.py."""
from itertools import combinations


def first(a):
    return next((i for i, v in enumerate(a) if i < v), len(a)-1)


def cuts(n):
    return {tuple(range(j)) + (n,)*(n+1-j) for j in range(n+1)}


def compose(a, b):
    return tuple(a[i] for i in b)


def lift(old, width):
    """Generate directly in the clipped width, with a final sentinel index."""
    n = len(next(iter(old)))-1
    assert width <= 2**n
    gen = cuts(width)
    for u in range(width):
        m = (u & -u).bit_length()-1 if u else n

        def add(values):
            # Final enlargement, including equality, at each possible cutoff.
            row = tuple(range(u))
            for x, offset in enumerate(values):
                if u+offset >= width or offset > 2**m:
                    break
                if offset > x:
                    for last in range(u+offset, width):
                        gen.add(row + (last,) + (width,)*(width-u-x))
                if offset == 2**m:
                    break
                row += (u+offset,)

        add([1])
        for i in range(m):
            add(range(2**i, 2**(i+1)+1))
        for g in old:
            h = g[first(g)]
            if h < m:
                def digits():
                    for x in range(2**h+1):
                        indices = [g[t] for t in range(x.bit_length()) if x & (1 << t)]
                        if n in indices:
                            break
                        yield sum(2**j for j in indices)
                add(digits())
    board = set(gen)
    stack = list(board)
    while stack:
        b = stack.pop()
        for a in gen:
            ab = compose(a, b)
            if ab not in board:
                board.add(ab)
                stack.append(ab)
    print('width', width, 'generators', len(gen), 'masks', len(board), flush=True)
    return board


def verify(board, marks):
    n = len(next(iter(board)))-1
    d = {a: first(a) for a in board}
    for a in board:
        assert len(a) == n+1 and a[n] == n
        assert all(i <= x <= n and (x == n or x < a[i+1])
                   for i,x in enumerate(a[:-1]))
        assert all(y == n or i <= a[d[a]] for i,y in enumerate(a))
        assert a[a[a[d[a]]]] == n
    assert set(combinations(marks, 3)) <= {(d[a], a[d[a]], a[a[d[a]]]) for a in board}
    for a in board:
        replies = {(d[c], compose(c, a)) for c in board}
        for b in board:
            assert (a[d[b]], compose(a, b)) in replies
    print('verified', marks, len(board)**2, 'ordered pairs', flush=True)


if __name__ == '__main__':
    marks = (0, 1)
    board = cuts(2)
    verify(board, marks)
    for _ in range(3):
        marks = (0,) + tuple(2**i for i in marks)
        board = lift(board, marks[-1]+1)
        verify(board, marks)
