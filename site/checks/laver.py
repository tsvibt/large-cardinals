"""Sanity-check the two finite Van Name tests on small tables. No general inference.

Written by OpenAI Codex (GPT model), 30-31 December 2026 as verify_laver.py. Copied unchanged except for this text.
"""
from collections import Counter


def check(n):
    # Positive indexing, with 2**n as the last element. Compute row lengths
    # first, then carry source indices in the same descending row order.
    N = 2 ** n
    table = [[0] * (N + 1) for _ in range(N + 1)]
    table[N] = list(range(N + 1))
    for x in range(N-1, 0, -1):
        table[x][1] = x + 1
        for y in range(1, N):
            table[x][y+1] = table[table[x][y]][x+1]
    period = [None] + [row.index(N) for row in table[1:]]
    for x in range(1, N+1):
        for y in range(1, N+1):
            assert table[x][y] == table[x][1 + (y-1) % period[x]]
            for z in range(1, N+1):
                assert table[x][table[y][z]] == table[table[x][y]][table[x][z]]

    # Generalizations of Laver tables, Prop. 6.3. Left positions are
    # negative. Index 0 of the tuple is a sentinel, never a letter.
    M = {}
    slots = 0
    for x in range(N, 0, -1):
        for y in range(1, N+1):
            if x == N:
                w = tuple(range(y+1))
            elif y == 1:
                w = tuple(range(0, -x-1, -1)) + (1,)
            else:
                prev = M[x, y-1]
                product = M[table[x][y-1], x+1]
                w = (0,) + tuple(prev[-v] if v < 0 else y if v == x+1 else -v for v in product[1:])
            assert len(w) == 1 + table[x][y]
            M[x, y] = w
            for i, m in enumerate(w[1:], 1):
                assert -x <= m <= y and m
                a = table[x][m] if m > 0 else -m
                assert (a-1) & ~(i-1) == 0, ("10.9", n, x, y, i, m)
                slots += 1

    tests = 0
    if n and n & (n-1) == 0:
        for i in range(n+1):
            x = 2**i
            for j in range(n+1):
                a = abs(M[x, period[x]][2**j])
                assert a and a & (a-1) == 0, ("10.10", n, i, j)
                tests += 1
    return period[1], slots, tests, dict(sorted(Counter(period[1:]).items()))


if __name__ == "__main__":
    total = pairs = 0
    for n in range(9):
        p, count, tests, hist = check(n)
        total += count
        pairs += tests
        print(f"n={n} row 1 period={p} ST={count} FM={tests} histogram={hist}")
    print(f"ST slots={total}, FM pairs={pairs}")
