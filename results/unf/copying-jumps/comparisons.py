# Provenance. Imported 2026-12-31. Source: branch cardinals/vopenka-copying-jumps, commit 14730b01e769, path jobs/2026-12-28-vopenka-copying-jumps/comparisons.py in the project's private working repository.
# Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Small checks of the range and comparison arguments. Python 3, assertions on.
The separated example checks the square law, all products, and bit extraction.
It does not need a fan. The last example uses only the individual suffix edits.
"""
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")


def critical(row):
    return next(i for i, y in enumerate(row) if i != y)


def jump(a, b):
    return tuple(range(a)) + tuple(range(b + 1, 2*b + 2 - a))


def copy(f, g):
    """Try the least possible increasing fill. No general existence assumed."""
    assert g[-1] < len(f)-1
    forced = {f[i]: f[y] for i, y in enumerate(g)}
    out = []
    for i in range(f[len(g)-1]+1):
        out.append(forced.get(i, out[-1]+1 if out else 0))
    h = tuple(out)
    assert (critical(h), len(h)-1, h[-1]) == (f[critical(g)], f[len(g)-1], f[g[-1]])
    assert all(x < y for x, y in zip(h, h[1:])) and h[critical(h)] >= len(h)
    assert all(h[f[i]] == f[y] for i, y in enumerate(g))
    return h


def closure(generators):
    for f in generators:
        assert all(x < y for x, y in zip(f, f[1:]))
        assert f[critical(f)] >= len(f)
    rows = set(generators)
    table = {}
    while True:
        new = {(f, g): copy(f, g) for f, g in product(rows, repeat=2)
               if g[-1] < len(f)-1 and (f, g) not in table}
        if not new:
            break
        table.update(new)
        rows.update(new.values())
    ld_tests = 0
    for (p, q), h in table.items():
        if q[-1] < critical(p):
            assert q == h
        for r in rows:
            if (q, r) in table:
                assert table[p,table[q,r]] == table[h,table[p,r]]
                ld_tests += 1
    for p in rows:
        images = [h for (f, g), h in table.items() if p == f]
        assert len(images) == len(set(images))
    return rows, table, ld_tests


def normal_forms(generators, last):
    rows, table, ld_tests = closure(generators)
    assert all(f[-1] <= last for f in rows)
    forms = []
    for y in range(last+1):
        previous = {i for f in rows for i, x in enumerate(f) if x == y and i < y}
        forms.append(set.union(*(forms[x] for x in previous)) if previous else {y})
    roots = [i for i, x in enumerate(forms) if x == {i}]
    for b, d in zip(roots, roots[1:]):
        for a in range(b):
            assert any(critical(f) == a and len(f)-1 == b and f[-1] < d for f in rows)
    print(len(rows), "rows,", len(table), "products,", ld_tests, "LD tests, roots", roots)
    return forms, rows


def examples():
    first = [(2,3), (0,5,6,11,12)]
    old, rows = normal_forms(first + [(5,6,7,8,9), (0,1,5,6,7), (0,1,2,5,6)], 13)
    assert len(rows) == 13 and old[5] == {0,1}
    new, rows = normal_forms(first + [(6,7,8,9,10), (0,1,8,9,10), (0,1,2,9,10)], 13)
    assert len(rows) == 9
    assert new == [{a} for a in [0,1,0,1,4,1,0,1,0,1,4,1,4,13]]
    more, rows = normal_forms([(2,3), (0,1,2,5,6), (0,7,8,15,16),
                               (8,9,10,11,12), (0,1,10,11,12)], 17)
    assert len(rows) == 12 and all(len(u) == 1 for u in more)
    assert [i for i,u in enumerate(more) if u == {i}] == [0,1,4,17]
    print("Verified incompatible reductions at 5 in the old example, unique roots in the new one.")


def separated(d):
    b, generators = d + 1, []
    for a in range(d):
        g = jump(a, b) if a == 0 else tuple(range(a)) + tuple(
            b + 1 + (b+2)*(x-a) for x in range(a, b+1))
        generators.append(g)
        b = generators[-1][-1] + 1
    codes = [d]
    for f in generators:
        codes += [f[x] for x in codes]
    assert codes == sorted(set(codes))
    rows, table, ld_tests = closure(generators)
    edges = {(n, codes.index(f[x]), critical(f)) for f in rows for n, x in enumerate(codes)
             if x < len(f) and f[x] > x and f[x] in codes}
    assert edges == {(n, n+(1 << i), i) for n in range(2**d) for i in range(d)
                     if not n & (1 << i)}
    for n, z in enumerate(codes):
        seen = {critical(h) for h in rows if h[critical(h)] <= z <= h[-1]}
        exact = {critical(h) for h in rows if z in h[critical(h):]}
        expected = {i for i in range(d) if n & (1 << i)}
        assert seen == exact == expected
    print(d, "coordinates,", len(rows), "rows,", len(table), "products,",
          ld_tests, "LD tests, codes", codes)


def suffix(d):
    for bits in product(range(2), repeat=d+1):
        p = [jump(0, d)] * 2
        for i, bit in enumerate(bits):
            if i == 0 or bit != bits[i-1]:
                b = max(p[0][-1], p[1][-1]) + 1
                k = jump(p[bit][i], b)
                h = copy(k, p[bit])
                assert h[:i] == p[bit][:i] and h[i] > p[1-bit][-1]
                p[bit] = h
        assert all(p[b][i] > p[1-b][i] for i,b in enumerate(bits))
    print("Suffix comparisons checked for", 2**(d+1), "patterns")


if __name__ == "__main__":
    examples()
    for d in range(1, 3):
        separated(d)
    suffix(7)
