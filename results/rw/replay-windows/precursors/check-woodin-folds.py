# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/precursors/check-woodin-folds.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""One complete blue transition, plus small quotient tests. Python 3.10+, no dependencies.

The move starts from n=1. It is not a winning tree. All fold arrays on the
new board, including those indexed by newly active letters, are checked.
"""
from itertools import combinations, product


def apply_table(domain, f):
    return {x: f(x) for x in domain}


def compose(f, g):
    return {x: f[g[x]] for x in g}


def check_board(points, r, b, active, rows):
    assert 0 < r < b and {0, r, b} | active <= set(points)
    expected = {(col, u) for col, c in [('R', r), ('B', b)] for u in active if u > c}
    assert set(rows) == expected
    for (col, u), f in rows.items():
        c = r if col == 'R' else b
        assert set(f) == set(points) and set(f.values()) <= set(points)
        assert [f[x] for x in points] == sorted(f.values())
        for x in points:
            assert f[x] <= x and (x > u or f[x] == min(x, c))
        if col == 'R' and u < b:
            assert f[b] == b


def word_pairs(U, Y, gens):
    ids = (apply_table(U, lambda x: x), apply_table(Y, lambda x: x))
    todo, seen = [ids], set()
    while todo:
        a, b = todo.pop()
        k = tuple(a[x] for x in U), tuple(b[x] for x in Y)
        if k in seen:
            continue
        seen.add(k)
        yield a, b
        for f, g in gens:
            todo.append((compose(f, a), compose(g, b)))


def example():
    # The integers on the two boards are actual shared positions.
    r, u, a, b, guard = 1, 2, 3, 4, 5
    d0, w, d1, d2, t, s, h = 6, 7, 8, 9, 10, 11, 12
    kg, l0, k0, kw, l1, k1, l2, k2 = range(13, 21)
    m = 32
    X = [0, r, u, b, t]
    active = {u, b, t}
    U, Y = list(range(k2+1)) + [m], list(range(m+1))
    e = dict(zip(U, [0, r, u, a, h, kg, k0, kw, k1, k2] + list(range(21, 33)),
                 strict=True))
    q = {y: min(x for x in U if y <= e[x]) for y in Y}
    D, L = {0: d0, r: d1, u: d2}, {0: l0, r: l1, u: l2}
    v = b
    old = {
        ('R', u): apply_table(U, lambda x: {u: r, d1: w, d2: w}.get(x, x)),
        ('R', b): apply_table(U, lambda x: min(x, r) if x <= b else x),
        ('R', t): apply_table(U, lambda x: min(x, r) if x <= t else x),
        ('R', s): apply_table(U, lambda x: min(x, r) if x <= h else x),
        ('B', t): apply_table(U, q.get),
        ('B', s): apply_table(U, lambda x: min(x, b) if x <= s else x)
    }
    start = {key: apply_table(X, f.get) for key, f in old.items() if key[1] in active}
    check_board(X, r, b, active, start)
    check_board(U, r, b, active | {s}, old)
    assert r < u < b == v < t and start['R', v][t] > r
    assert set(U) <= set(Y) and e[max(U)] == max(Y)
    assert all(e[x] < e[z] for x, z in combinations(U, 2))
    assert all(e[x] == x for x in U if x < b) and e[b] == h
    assert all(old['B', t][x] == q[x] for x in U)
    new_active = set(U) | set(e.values())
    new = {}
    for col, c in [('R', r), ('B', h)]:
        for z in new_active:
            if z > c:
                new[col, z] = apply_table(Y, lambda y: min(c, y) if y <= z else y)
    for (col, z), f in old.items():
        new[col, e[z]] = apply_table(Y, lambda y: min(y, e[f[q[y]]]))
    for x in U:
        if x <= s:
            new["R", u][x] = old["R", u][x]
    check_board(Y, r, h, new_active, new)
    lifted = {k: new[k[0], e[k[1]]] for k in old}
    for k in old:
        assert compose(lifted[k], e) == compose(e, old[k])
        assert compose(q, lifted[k]) == compose(old[k], q)
    fixed_tests = 0
    for i in range(1, len(start)+1):
        for keys in combinations(start, i):
            for x in X:
                z = min(y for y in U if y > x and all(old[k][y] == y for k in keys))
                zz = min(y for y in Y if y > e[x] and all(lifted[k][y] == y for k in keys))
                assert e[z] == zz
                fixed_tests += 1
    assert t < s < h and old['R', s][h] == r and new['R', s][h] == h
    for k in old:
        if k[0] == 'R' and k[1] < s:
            assert old[k][s] == s
            assert all(old[k][x] == new[k][x] for x in U if x <= s)
    I = [x for x in X if x < b]
    assert set(D) == set(L) == set(I)
    assert all(D[x] < D[z] and L[x] < L[z] for x, z in combinations(I, 2))
    for x in I:
        assert D[x] in U and L[x] in U and e[D[x]] in U
        assert v < D[x] < t and e[v] < L[x] < e[D[x]]
        assert old['B', t][L[x]] == D[x]
    pairs = list(word_pairs(U, Y, [(old[k], lifted[k]) for k in start
                                   if k[0] == 'R' and k[1] < b]))
    for f, g in pairs:
        for x, z in product(I, repeat=2):
            assert (f[z] <= x) == (f[D[z]] <= D[x]) == (g[L[z]] <= L[x])
            if z > x and f[z] <= x:
                assert f[D[x]] < D[x]
    print('Blue transition verified. Chain sizes:', len(X), len(U), len(Y))
    print('Common fixed-point tests:', fixed_tests, 'distinct product pairs:', len(pairs))
    print('Old chain:', U)
    print('Injection:', list(e.values()))
    print('Quotient on Y:', list(q.values()))


def exhaust():
    total = good = blocked = 0
    for m in range(2, 8):
        Y = list(range(m))
        for subsize in range(2, m+1):
            for mid in combinations(range(1, m-1), subsize-2):
                U = [0, *mid, m-1]
                for emid in combinations(range(1, m-1), subsize-2):
                    e = dict(zip(U, [0, *emid, m-1]))
                    if any(e[x] < x for x in U):
                        continue
                    q = {y: min(x for x in U if y <= e[x]) for y in Y}
                    p = {x: q[x] for x in U}
                    for c in U[:-1]:
                        if e[c] <= c or any(e[x] != x for x in U if x < c):
                            continue
                        first = min(x for x in U if x > c and p[x] == x)
                        total += 1
                        # Largest possible lift satisfying both equations.
                        g = {y: min(y, e[p[q[y]]]) for y in Y}
                        assert compose(g, e) == compose(e, p)
                        assert compose(q, g) == compose(p, q)
                        if min(y for y in Y if y > e[c] and g[y] == y) == e[first]:
                            assert e[first] == first
                            assert [y for y in Y if q[y] == first] == [first]
                            good += 1
                        elif e[first] != first:
                            blocked += 1
    print('Small quotients:', total, 'passed the first fixed-point test:', good,
          'moved first fixed point:', blocked)
    assert good and blocked


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so assertions are checked')
    example()
    exhaust()
