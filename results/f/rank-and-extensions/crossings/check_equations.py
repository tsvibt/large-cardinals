# Provenance. Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-rank-and-extensions/crossings/check_equations.py in the project's private working repository.
# Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for equations.md, using the residue convention with e=0."""
from itertools import combinations, product
from array import array
from sys import argv
from functools import lru_cache


def table(n):
    size = 1 << n
    rows = [None] * size

    def mul(x, y):
        if x == 0:
            return y
        row = rows[x]
        return row[(y - 1) % len(row)]

    for x in reversed(range(1, size)):
        start = (x + 1) % size
        row = array('I', [start])
        while row[-1]:
            nxt = mul(row[-1], start)
            assert not nxt or nxt > row[-1]
            row.append(nxt)
        assert size % len(row) == 0
        rows[x] = row
    return mul


def level(x, n):
    return (x & -x).bit_length() - 1 if x else n


def cube_and_gates(mul, n):
    def D(x, y):
        return mul(y, mul(y, mul(y, x)))

    cube = [x for x in range(1 << n) if D(x, x) == 0]
    domain = set(cube)
    levels = [level(x, n) for x in range(1 << n)]
    for x, y in product(cube, repeat=2):
        assert mul(x, y) in domain
        assert (D(x, y) == 0) == (levels[y] <= levels[x])
        if levels[x] < levels[y]:
            assert levels[D(x, y)] == levels[x]
    for h in cube:
        for x, y in product(cube, repeat=2):
            gate = D(h, D(h, D(x, y)))
            assert gate == (h if levels[x] < levels[y] and levels[x] <= levels[h] else 0)
        for x, y in product([h, 0], repeat=2):
            assert D(x, D(h, y)) == (h if x and y else 0)
    return len(cube)


def search(n, mul):
    """Find an assignment for the first equation. Run on cube rows only."""
    size = 1 << n
    lookup = [level(x, n) for x in range(size)]
    by_triple = {}
    for x in range(1, size):
        a = lookup[x]
        b = lookup[mul(x, x)]
        c = lookup[mul(x, mul(x, x))]
        if c < n and not mul(x, mul(x, mul(x, x))):
            by_triple.setdefault((a, b, c), []).append(x)
    @lru_cache(maxsize=None)
    def best_x(p, q, t, b):
        # Pick the smallest output level. All later maps preserve order.
        return min(((lookup[mul(x, mul(x, 1 << q))], x)
                    for x in by_triple.get((p, t, b), ())), default=(n, None))

    @lru_cache(maxsize=None)
    def acts_on(a, b, c, point, twice):
        for row in by_triple.get((a, b, c), ()):
            output = mul(row, 1 << point)
            if output and (not twice or mul(row, output)):
                return row
        return None

    for p, q, t, b, c in combinations(range(n), 5):
        j, x = best_x(p, q, t, b)
        if j >= c:
            continue
        y = acts_on(t, b, c, j, False)
        z = acts_on(q, b, c, t, True)
        if y and z:
            return (p, q, t, b, c), (x, y, z)


if __name__ == "__main__":
    for n in range(3, int(argv[1]) + 1 if len(argv) > 1 else 16):
        mult = table(n)
        if n <= 6:
            print(n, "cube size", cube_and_gates(mult, n))
        witness = search(n, mult)
        print(f"order 2^{n}, T_3 witness {witness}")
        if witness:
            break
        del mult
