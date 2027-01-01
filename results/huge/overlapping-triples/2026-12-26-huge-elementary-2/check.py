# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-2/check.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Five marks by changing one row. Use Python 3.9+ with assertions enabled."""
from collections import Counter
from itertools import combinations, product

N = 1 << 17
M = N // 2
NEW = 12
SEEDS = (N - 7, N - 30, NEW)
MARKS = (0, 1, 2, 4, 16)


def classical(n):
    """Classical table with 0 as e. Store one period of each row."""
    size = 1 << n
    table = [None] * size
    table[0] = list(range(size))
    for x in range(size - 1, 0, -1):
        row = [0]
        y = (x + 1) % size
        while y:
            assert y > x and y > row[-1]
            row.append(y)
            y = table[y][(x + 1) % len(table[y])]
        assert len(row) & (len(row) - 1) == 0
        assert len(row) <= size // 2
        table[x] = row
    return table


def level(x):
    return (x & -x).bit_length() - 1 if x else 17


def generate(table):
    """Close the seeds. A row of period k reads its inputs modulo k."""
    S = set(SEEDS)
    while True:
        old = S.copy()
        columns = {}
        for x in old:
            row = table[x]
            k = len(row)
            if k not in columns:
                columns[k] = {y % k for y in old}
            S.update(row[i] for i in columns[k])
        if old == S:
            return S


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks")
    big = classical(17)
    small = classical(5)

    def old(x, y):
        return big[x][y % len(big[x])]

    def lift(y):
        return old(NEW, y) % M + M * ((y >> 4) & 1)

    assert len(big[NEW]) == 16
    assert old(NEW, 16) == 0 and lift(16) == M
    for i in range(32):
        assert lift(i) % 32 == small[NEW][i % len(small[NEW])]
        assert level(lift(i)) == (0, 1, 4, 5, 16, 17)[level(i) if i else 5]
    failures = set()
    for x, y in product(range(32), repeat=2):
        xy = small[x][y % len(small[x])]
        if x != 1 and y != 1:
            assert xy != 1
        if lift(xy) != old(lift(x), lift(y)):
            failures.add((x, y))
    assert failures == {(1, y) for y in range(32) if 1 <= y % 8 <= 4}
    print('The new row preserves all products of A5 with 1 deleted.')

    # Replace the row. The original value 12 will never be needed as an output
    # except when the identity acts on 12 itself.
    table = big.copy()
    table[NEW] = [lift(y) for y in range(32)]
    S = generate(table)
    assert len(S) == 2932
    assert {x % 32 for x in S} == set(range(32)) - {1, 5, 9, 17}
    assert set(map(level, S)) == set(range(18))
    assert 0 in S

    def mul(x, y):
        return table[x][y % len(table[x])]

    # Check all input pairs in one period of each row, including inputs
    # outside S for the mask calculation only.
    counts = Counter()
    for x in S:
        row = table[x]
        r = len(row).bit_length() - 1
        action = [level(mul(x, 1 << j)) for j in range(17)] + [17]
        assert row[0] == 0 and mul(0, x) == x
        assert all(level(y) == action[level(i)] for i, y in enumerate(row))
        assert action[r:] == [17] * (18 - r)
        assert action[:r] == sorted(set(action[:r])) and 17 not in action[:r]
        for i in range(18):
            assert (action[action[action[i]]] == 17) == (level(x) <= i)
        counts[tuple(action[:r])] += 1
        if x:
            assert NEW not in row
    assert len(counts) == 906 and counts[(0, 4)] == 331
    print('Elements', len(S), 'masks', len(counts), 'labels on (0,4)', counts[(0, 4)])

    def trajectory(x):
        y = mul(x, x)
        return level(x), level(y), level(mul(x, y))

    assert list(map(trajectory, SEEDS)) == [MARKS[i:i+3] for i in range(3)]
    for t in combinations(MARKS, 3):
        print('Triple', t, 'witness', min(x for x in S if trajectory(x) == t))


if __name__ == '__main__':
    main()
