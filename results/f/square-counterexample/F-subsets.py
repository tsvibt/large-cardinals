# Provenance. Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-square-counterexample/F-subsets.py in the project's private working repository.
# Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Square-preorder examples and their common-endpoint extensions. Python 3."""
from math import comb


def first(s):
    return (s & -s).bit_length() - 1


def mul(x, y):
    if not x:
        return y
    i = first(x)
    tail = x ^ (1 << i)
    out = y & ((1 << i) - 1)
    if not tail:
        return out
    j = first(tail)
    a = y & (1 << i)
    if (j - i) % 2:
        if a:
            out |= tail if i and y & (1 << (i - 1)) else 1 << j
    else:
        b = y & (1 << (i + 1))
        if a:
            out |= tail if b else 1 << j
        elif b:
            rest = tail ^ (1 << j)
            out |= rest & -rest
    return out


def generators(n):
    x, y = (1 << n) - 2, 3
    return x, y, mul(x, y)


def extension(n):
    x, y, z = generators(n)
    high = 1 << n
    # Input masks required for the new bit to be present.
    flags = {1: 1, 2: 2, 4: 4, 8: 8, y: 2, 5: 2, 6: 3, x: 4, z: 4}

    def operation(a, b):
        if not a:
            return b
        if not b or b == high:
            return 0
        result = mul(a % high, b % high)
        if a > high:
            mask = flags[a - high]
            if b & mask == mask:
                result |= high
        return result

    return operation, [high | t for t in flags]


def distances(letters, operation=mul):
    # Breadth-first search on left-associated words, with e as the empty word.
    d = {0: 0}
    queue = [0]
    for x in queue:
        for y in letters:
            z = operation(x, y)
            if z not in d:
                d[z] = d[x] + 1
                queue.append(z)
    return d


def check_table(op, labels, levels, exponent):
    h = sorted(labels)
    size = len(h)
    index = {x: i for i, x in enumerate(h)}
    d = [first(x) if x else levels for x in h]
    a = [[index[op(x, y)] for y in h] for x in h]
    assert h[0] == 0 and a[0] == list(range(size))
    assert set(d) == set(range(levels + 1))
    for i, row in enumerate(a):
        assert row[0] == 0
        action = {}
        for j, ij in enumerate(row):
            assert action.setdefault(d[j], d[ij]) == d[ij]
            v = row[ij] if exponent == 2 else row[row[ij]]
            assert (v == 0) == (d[i] <= d[j])
            lhs_inner, rhs_outer = a[j], a[ij]
            for k in range(size):
                assert row[lhs_inner[k]] == rhs_outer[row[k]]


def check(n, exhaustive):
    x, y, z = generators(n)
    b = 1 << n
    two = distances((x, y))
    three = distances((x, y, z))
    assert two.keys() == three.keys()
    assert all(t in two for t in range(0, b, 2))
    assert all(t == y or t & 3 != 3 for t in two)
    assert all(mul(t, x) == t - 2 or mul(mul(t, y), y) == t - 2
               for t in range(2, b, 2))

    def image(t, j):
        u = mul(t, 1 << j)
        return first(u) if u else n

    actions = {tuple(image(t, j) for j in range(n)) for t in two if t}
    assert len(actions) == n + comb(n, 2) + sum(
        (j // 2) * (n - 1 - j) for j in range(n))
    reading = min(three[t] for t in three
                  if any(image(t, j) == n - 1 for j in range(3)))
    assert reading == 2 ** (n - 3) - 1
    assert min(three[t] for t in three if first(t) == n - 1) == (
        2 ** (n - 3) + (n % 2))
    # Check the two-letter descent from each even positive integer.
    for v in range(4, 1 << (n - 1), 2):
        i = first(2 * v)
        j = first(2 * (v - 2))
        g, h = (z, y) if i > 2 or j % 2 == 0 else (x, x)
        assert mul(mul(2 * v, g), h) == 2 * (v - 2)
    start = min(two[t] for t in two if first(t) == n - 1)
    m = n - 1
    j = 2 * ((m - 1) // 2)
    s0 = (1 << (m - 1)) + (1 << (j - 1)) + 1
    assert start == 3 + sum(1 + first(s - 1) % 2
                            for s in range(s0 + 1, 1 << m))

    op, lifts = extension(n)
    assert all(u - b in two for u in lifts)
    lifted = set(two) | {b} | set(lifts)
    for u in lifted:
        assert op(b, u) == u % b
    for g, a, c in [(y, 0, 1), (x, 1, 2), (z, 0, 2)]:
        assert first(g + b) == a
        assert first(op(g + b, 1 << a)) == c
        assert op(g + b, 1 << c) == b
    assert op(z + b, 2) == 8
    assert op(y + b, 4) == 0
    raised = distances((x + b, y + b, z + b), op)
    assert set(raised) == lifted
    assert min(raised[u] for u in raised
               if any(first(op(u, 1 << i)) == m for i in range(3))) == reading
    h = (1 << (m - 1)) + (1 << (m - 2)) + 1

    def cost(u):
        return (u >> 1) + (u & 1)

    for u in three:
        if (u >> 1) > h:
            assert all(image(u, i) != m for i in range(3))
            for g in (x, y, z):
                v = mul(u, g)
                assert v < (1 << m) or cost(v) >= cost(u) - 1
        else:
            assert cost(u) <= h
    if exhaustive:
        check_table(mul, range(b), n, 2)
        check_table(mul, two, n, 2)
        check_table(op, lifted, n + 1, 3)
    return len(two), len(actions), start, reading, len(lifted)


if __name__ == "__main__":
    print("n    |H|   actions  start(XY)  reading(XYZ)  lifted  full_LD")
    for n in range(4, 16):
        full = n <= 9
        size, maps, start, read, lifted = check(n, full)
        print(f"{n:2} {size:6} {maps:8} {start:10} {read:13} {lifted:7}  {full}",
              flush=True)
