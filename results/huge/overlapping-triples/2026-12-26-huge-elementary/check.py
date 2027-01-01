# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary/check.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Run python3 check.py with assertions enabled. No dependencies."""
from collections import Counter
from itertools import combinations, product


def laver():
    size = 32
    table = [None] * size
    table[0] = list(range(size))
    for a in range(size - 1, 0, -1):
        first = (a + 1) % size
        row = [0, first]
        while len(row) < size:
            row.append(table[row[-1]][first])
        table[a] = row
    return lambda a, b: table[a][b]


def count(n):
    """Disjoint contributions in the last section of README."""
    assert n >= 5 and (n - 1) % 4 == 0
    cuts = n + 1
    singles = n * (n - 1) // 2
    triples = sum(3 * (n - h - 3) + 3 * (n - h - 4)
                  for h in range(0, n - 1, 4))
    extra = sum(n - h - 3 + n - h - 4 for h in range(0, n - 1, 4))
    return cuts, singles, triples, extra


def verify():
    op = laver()
    A = {2, 25}
    while True:
        B = A | {op(x, y) for x, y in product(A, repeat=2)}
        if B == A:
            break
        A = B
    assert A == set(range(32)) - {1, 5, 9, 17}
    assert len(A) == sum(count(5)) == 28

    def d(x):
        return (x & -x).bit_length() - 1 if x else 5

    def orbit(x):
        return d(x), d(op(x, x)), d(op(x, op(x, x)))

    assert set(map(d, A)) == set(range(6))
    assert set(combinations((0, 1, 2, 4), 3)) <= set(map(orbit, A))
    assert orbit(2) == (1, 2, 4) and orbit(25) == (0, 1, 2)
    masks = {}
    for a in A:
        assert op(0, a) == a and op(a, 0) == 0
        row = {}
        for b in A:
            ab = op(a, b)
            assert ab in A
            assert (op(a, op(a, ab)) == 0) == (d(a) <= d(b))
            assert row.setdefault(d(b), d(ab)) == d(ab)
            for c in A:
                assert op(a, op(b, c)) == op(ab, op(a, c))
        masks[a] = tuple(row[i] for i in range(5) if row[i] < 5)
    multiplicity = Counter(masks.values())
    assert len(multiplicity) == 25
    assert {m: v for m, v in multiplicity.items() if v > 1} == {(0, 2): 3, (0, 3): 2}
    print('Verified 28 elements, 25 masks, 4 marks and', len(A)**3, 'LD tests')
    for n in (5, 17, 65537):
        print('width', n, 'pieces', count(n), 'total', sum(count(n)))


if __name__ == '__main__':
    verify()
