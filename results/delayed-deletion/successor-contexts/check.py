# Provenance. Imported 2026-12-31. Source: branch cardinals/dd-successor-contexts, commit 4bffeea187e7, path jobs/2026-12-31-dd-successor-contexts/check.py in the project's private working repository.
# Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks of the DD successor and history examples. Python 3."""
from itertools import product


def comp(a, b):
    return tuple(a[i] for i in b)


def d(a):
    return next((i for i, x in enumerate(a) if x != i), len(a) - 1)


def masks(n):
    # Smallest integers first, bit 0 on the left.
    for bits in range(1 << n):
        v = tuple(i for i in range(n) if bits & (1 << i))
        yield v + (n,) * (n + 1 - len(v))


def answer(a, b, c):
    return d(c) == a[d(b)] and comp(c, a) == comp(a, b)


def dd_table(board):
    return {(a, b): next(c for c in board if answer(a, b, c))
            for a, b in product(board, repeat=2)}


def laver(n):
    N = 1 << n
    rows = {N: [None] + list(range(1, N + 1))}
    for i in reversed(range(1, N)):
        row = [None, i + 1]
        for j in range(2, N + 1):
            row.append(rows[row[-1]][i + 1])
        rows[i] = row
    return rows


def val(j):
    return (j & -j).bit_length() - 1


def classical(n):
    t = laver(n)
    return {i: tuple(val(row[1 << q]) for q in range(n + 1))
            for i, row in t.items()}


def padded(seq, s):
    return seq + (s,) * (s + 1 - len(seq))


def fifth():
    s = 5
    tables = classical(s)
    board = [a for a in masks(s) if a in tables.values()]
    h = tables[1]
    assert len(board) == 26 and h == padded((1, 2, 4), s)
    op = dd_table(board)
    seen = {h}
    while True:
        more = {op[x, y] for x, y in product(seen, repeat=2)}
        if more <= seen:
            break
        seen.update(more)
    assert seen == set(board)
    x, y, z = op[h, op[h, op[h, h]]], op[h, h], h

    def compare(a, b, c):
        u, v = op[a, op[b, c]], op[op[a, b], op[a, c]]
        gap = (u[0] == v[0] == 2 and u[1] < s and v[1] == s)
        for _ in range(5):
            assert d(u) == d(v)
            u, v = op[u, h], op[v, h]
        assert gap == (d(u) < s and d(v) == s)
        return d(u), d(v)

    assert compare(x, y, z) == (3, 5)
    for repair in (False, True):
        if repair:
            c = op[op[h, h], h]
            special = padded(c[:2], s)
            assert special in board and 2 < special[1] < s
            for a, b in op:
                if a[:2] == (0, 2) and b[0] == 1 and a[b[1]] == s:
                    assert answer(a, b, special)
                    op[a, b] = special
        failures = covered = 0
        for a, b, c in product(board, repeat=3):
            left, right = compare(a, b, c)
            if left < s and right == s:
                failures += 1
                covered += int(c[0] != 1 or c[1] == 2)
        if repair:
            assert not covered
        print("repaired, triples, offset-5 failures, in covered class:",
              repair, len(board)**3, failures, covered)


def gap_checks():
    for n in range(5, 11):
        m = set(classical(n).values())
        count = some = 0
        for a, b in product(m, repeat=2):
            if a[:2] != (0, 2) or b[0] != 1:
                continue
            opts = [c[1] for c in m if answer(a, b, c)]
            count += 1
            some += int(max(opts) >= a[2])
            assert min(opts) < a[2]
        print("level, eligible pairs, pairs allowing a bad choice:",
              n, count, some)


def shortest(a, b):
    s = len(a) - 1
    p = a[d(b)]
    if p == s:
        return tuple(range(s + 1))
    ab = comp(a, b)
    c = list(range(p))
    for i in range(d(b), ab.index(s)):
        while len(c) < a[i]:
            c.append(c[-1] + 1)
        c.append(ab[i])
    return padded(tuple(c), s)


def nine():
    h = padded((1, 2, 4, 8), 9)
    m = {h}
    while True:
        extra = {shortest(a, b) for a, b in product(m, repeat=2)}
        if extra <= m:
            break
        m.update(extra)
    assert len(m) == 116
    assert all(answer(a, b, shortest(a, b)) for a, b in product(m, repeat=2))
    return h, m


def ordered(h, m, n):
    # One fixed value per tag. Include (1,1) and all j<i.
    N, t = 1 << n, laver(n)
    e = tuple(range(len(h)))
    domains = {1: {h}, N: {e}}
    assigned, options = {}, {}

    def search(i):
        if i == N:
            return True
        for a in sorted(domains[i]):
            assigned[i] = a
            old = {}
            for j in range(1, max(2, i)):
                b, k = assigned[j], t[i][j]
                if (a, b) not in options:
                    options[a, b] = {c for c in m if answer(a, b, c)}
                old.setdefault(k, domains.get(k, m))
                domains[k] = domains.get(k, m) & options[a, b]
                if not domains[k]:
                    break
            else:
                if search(i+1):
                    return True
            domains.update(old)
        return False

    return search(1)


def histories():
    h, m = nine()
    assert comp(h, comp(h, h))[0] == 4
    # A single history against the root passes every zero test at level 4.
    spine = [(1, 2, 4, 8), (0, 2, 4), (2, 3, 4), (0, 1, 3, 4),
             (1, 3), (0, 3), (3,), (0, 1, 2), (1, 2), (0, 2),
             (2,), (0, 1), (1,), (0,), ()]
    spine = [padded(a, 9) for a in spine]
    t = laver(4)
    assert spine[0] == h and set(spine) <= m
    for i, a in enumerate(spine, 1):
        if i < 15:
            assert answer(a, h, spine[i])
        for j, b in enumerate(spine[:i], 1):
            if t[i][j] == 16:
                assert a[d(b)] == 9
    j1 = classical(4)[1]
    assert j1[j1[j1[0]]] == 4
    # Explicit assignment for the whole branching construction at level 5.
    t = laver(5)
    label = {i: padded(tuple(x for x in a if x < 5), 9)
             for i, a in classical(5).items()}
    label[1], label[32] = h, tuple(range(10))
    assert set(label.values()) <= m
    for i in range(1, 32):
        for j in range(1, i+1):
            assert answer(label[i], label[j], label[t[i][j]])
    print("width 9, level 4 single history and level 5 all histories passed")
    for n in range(4, 10):
        success = ordered(h, m, n)
        print("level, single name per tag, strict ancestors + (1,1):", n, success)
        assert success == (n == 5)


def split():
    for n in range(5, 11):
        N, t, m = 1 << n, laver(n), classical(n)
        x = 1
        for _ in range(3):
            x = t[1][x]
        assert d(m[x]) == 4
        while m[x][4] < n:
            new = t[t[x][x]][x]
            assert d(m[new]) == 4 and m[new][4] > m[x][4]
            x = new
        assert m[x] == padded((0, 1, 2, 3), n)
        p, q = t[x][2], N-6
        assert m[p] == m[q] == padded((0, 2), n)
        assert m[p+1] == padded((2, 3), n)
        assert m[q+1] == padded((2,), n)
        u, v = q-1, t[x][1]
        assert m[u] == m[v] == padded((1, 2), n)
        assert t[v][v] == p and t[u][v] == q
        print("level, cut, long and short predecessor tags:", n, x, p, q)


def duplicate():
    from collections import deque
    s = 5
    rows = classical(s)
    board = [a for a in masks(s) if a in rows.values()]
    h, e = rows[1], rows[32]
    # Breadth-first search for a shortest successor path.
    paths = {h: [h]}
    todo = deque([h])
    while e not in paths:
        a = todo.popleft()
        for c in board:
            if c not in paths and answer(a, h, c):
                paths[c] = paths[a] + [c]
                todo.append(c)
    path = paths[e]
    prescribed = dict(zip(path, path[1:]))
    p = padded((0, 2), s)
    short, long = (p, True), (p, False)
    names = [(a, False) for a in board] + [short]
    g, end = (h, False), (e, False)
    op = {}
    for x, y in product(names, repeat=2):
        a, b = x[0], y[0]
        if x == end:
            op[x, y] = y
            continue
        if x == short and b[0] == 1:
            c = padded((2,), s)
        elif a[:2] == (0, 2) and b[0] == 1 and a[b[1]] == s:
            c = padded((2, 3), s)
        elif y == g and a in prescribed:
            c = prescribed[a]
        else:
            c = next(v for v in board if answer(a, b, v))
        assert c in board and answer(a, b, c)
        op[x, y] = (c, c == p and a[0] == 1)
    assert op[short, g][0] == padded((2,), s)
    assert op[long, g][0] == padded((2, 3), s)
    node = g
    for expected in path[1:]:
        node = op[node, g]
        assert node[0] == expected
    assert node == end
    counts = [0] * 8
    for x, y, z in product(names, repeat=3):
        u, v = op[x, op[y, z]], op[op[x, y], op[x, z]]
        for j in range(len(counts)):
            if v == end and u != end:
                counts[j] += 1
            u, v = op[u, g], op[v, g]
    assert counts[:6] == [0]*6
    print("names, shortest return index, failures 0..7:",
          len(names), len(path), counts)


def untrimmed():
    s = 4
    board = [a for a in masks(s) if a not in
             (padded((1, 2, 3), s), padded((0, 2, 3), s))]
    op = dd_table(board)
    cycle = [(1, 2), (0, 2), (2, 3), (0, 1, 3), (1, 3),
             (0, 3), (3,), (0, 1, 2)]
    cycle = [padded(x, s) for x in cycle]
    h = cycle[0]
    for a, b in zip(cycle, cycle[1:] + cycle[:1]):
        assert a in board and d(a) < s
        op[a, h] = b
    assert all(answer(a, b, c) for (a, b), c in op.items())
    print("complete board, nonterminal cycle:", len(board), len(cycle))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    fifth()
    gap_checks()
    histories()
    untrimmed()
    split()
    duplicate()
