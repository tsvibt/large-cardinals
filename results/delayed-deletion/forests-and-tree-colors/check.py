# Provenance. Imported 2026-12-31. Source: branch cardinals/dd-forests-and-tree-colors, commit 06de7bb6ba94, path jobs/2026-12-31-dd-forests-and-tree-colors/check.py in the project's private working repository.
# Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for DD, forests, monoids and the two tree tests. Python 3."""
from itertools import product, combinations


def comp(a, b):
    return tuple(a[i] for i in b)


def d(a):
    return next((i for i, x in enumerate(a) if x != i), len(a) - 1)


def length(a):
    return tuple(sum(x < i for x in a) for i in range(len(a)))


def roots(a):
    return frozenset(i for i, x in enumerate(a) if i == x)


def periodic(a):
    s = frozenset(range(len(a)))
    for _ in a:
        s = frozenset(a[i] for i in s)
    return s


def pre(a, s):
    return frozenset(i for i, x in enumerate(a) if x in s)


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


def forest_reverse(family, p):
    n = len(family[0])
    levels = sorted({p[a] for a in family} | {frozenset(range(n))}, key=len)
    assert all(x < y for x, y in zip(levels, levels[1:]))
    actions = {}
    for a in family:
        row = tuple(levels.index(pre(a, f)) for f in levels)
        assert d(row) == levels.index(p[a])
        assert all(i < j or i == j == len(levels) - 1
                   for i, j in zip(row, row[1:]))
        actions[a] = row
    for a, b in product(family, repeat=2):
        c = next(c for c in family if comp(a, c) == comp(b, a)
                 and p[c] == pre(a, p[b]))
        assert answer(actions[a], actions[b], actions[c])
    for h in family:
        level = p[h]
        survivors = {actions[a] for a in family if p[a] >= level}
        offset = levels.index(level)
        short = {a: tuple(x - offset for x in a[offset:]) for a in survivors}
        assert d(short[actions[h]]) == 0
        x = 0
        image = set(range(n))
        for _ in range(n + 1):
            assert (x < len(levels) - 1 - offset) == (not image <= level)
            x = short[actions[h]][x]
            image = {h[i] for i in image}
    return actions


def small_families():
    # Exhaust every nonempty family of self-maps on two points, and every
    # family of stationary maps on three points. Filter first by nestedness.
    for n, just_forests in ((2, False), (3, True)):
        maps = list(product(range(n), repeat=n))
        p = {a: periodic(a) for a in maps}
        if just_forests:
            maps = [a for a in maps if p[a] == roots(a)]
        replies = {(a, b): {c for c in maps if pre(a, p[b]) == p[c]
                            and comp(a, c) == comp(b, a)}
                   for a, b in product(maps, repeat=2)}
        tested = good = 0
        for mask in range(1, 1 << len(maps)):
            m = {a for i, a in enumerate(maps) if mask & (1 << i)}
            if any(not (p[a] <= p[b] or p[b] <= p[a])
                   for a, b in combinations(m, 2)):
                continue
            tested += 1
            if not all(replies[k] & m for k in product(m, repeat=2)):
                continue
            forest_reverse(tuple(m), p)
            good += 1
        print("maps/points, families, nested, passing:", len(maps), n,
              (1 << len(maps)) - 1, tested, good)


def check_pairs():
    ntests = 0
    for n in range(1, 7):
        m = tuple(masks(n))
        t = {a: length(a) for a in m}
        f = {a: roots(t[a]) for a in m}
        for a, b in product(m, repeat=2):
            assert length(comp(a, b)) == comp(t[b], t[a])
            target = pre(t[a], f[b])
            for c in m:
                ntests += 1
                assert answer(a, b, c) == (f[c] == target and
                                         comp(t[a], t[c]) == comp(t[b], t[a]))
    print("all mask triple comparisons, widths 1..6:", ntests)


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


def classical():
    for n in range(1, 7):
        table = laver(n)
        tags = range(1, (1 << n) + 1)
        action = {i: tuple(val(table[i][1 << q]) for q in range(n + 1))
                  for i in tags}
        for i, j in product(tags, repeat=2):
            h = table[i][j]
            assert val(h) == action[i][val(j)]
            assert (val(h) == val(j)) == (val(i) > val(j) or val(j) == n)
            assert answer(action[i], action[j], action[h])
            for k in tags:
                assert table[i][table[j][k]] == table[h][table[i][k]]
        print("level, first row period, visible masks:", n, table[1].index(1 << n),
              len(set(action.values())))



def level_five():
    n = 5
    table = laver(n)
    rows = {tuple(val(row[1 << q]) for q in range(n + 1)) for row in table.values()}
    m = [a for a in masks(n) if a in rows]
    h = (1, 2, 4, 5, 5, 5)
    op = dd_table(m)
    family = tuple(map(length, m))
    reverse = forest_reverse(family, {a: roots(a) for a in family})
    assert all(reverse[length(a)] == a for a in m)
    assert {a for a in m if comp(a, a) == a} == {
        tuple(i if i < j else n for i in range(n + 1)) for j in range(n + 1)}
    for a, b in product(m, repeat=2):
        assert comp(a, b) in m
        c = op[a, b]
        assert (d(c) == d(b)) == (d(a) > d(b) or d(b) == n)
        for x in m:
            assert (comp(x, comp(a, b)) == comp(x, a)) == (comp(x, c) == x)
            assert d(op[a, op[b, x]]) == d(op[c, op[a, x]])
    print("level 5 complete pairs, simultaneous and color triples:", len(op), len(m)**3)

    # Look for a root-preserving coloring failing just one level down the left.
    # Restrict to the subalgebra generated by the starter.
    seen = {h: "g"}
    for _ in range(len(m)):
        for a, b in product(list(seen), repeat=2):
            c = op[a, b]
            name = "(" + seen[a] + seen[b] + ")"
            if c not in seen or len(name) < len(seen[c]):
                seen[c] = name
    left = {h: 1}
    a = h
    while op[a, h] not in left:
        a = op[a, h]
        left[a] = len(left) + 1
    failures = []
    for a, b, c in product(seen, repeat=3):
        u, v = op[a, op[b, c]], op[op[a, b], op[a, c]]
        if u == v:
            continue
        for t, index in left.items():
            if d(op[u, t]) != d(op[v, t]):
                names = tuple(seen[i] for i in (a, b, c))
                failures.append((sum(map(len, names)) + 2*index, names, index,
                                 d(u), d(op[u, t]), d(op[v, t])))
    print("generated, distinct left comb values:", len(seen), len(left))
    print("left-edge failure, cost, (x,y,z), comb index, root, appended colors:",
          min(failures) if failures else None)


def small_failure():
    # Width four. Omit exactly 0111 and 1011, with the first bit on the left.
    m = [a for a in masks(4) if a not in ((1, 2, 3, 4, 4), (0, 2, 3, 4, 4))]
    h = (1, 2, 4, 4, 4)
    op = dd_table(m)
    x = op[h, h]
    y = op[h, x]
    op[x, h] = (2, 3, 4, 4, 4)
    assert all(answer(a, b, c) for (a, b), c in op.items())
    for a, b, w in product(m, repeat=3):
        assert d(op[a, op[b, w]]) == d(op[op[a, b], op[a, w]])
    u = op[x, op[y, h]]
    v = op[op[x, y], op[x, h]]
    assert d(u) == d(v) == 0
    assert (d(op[u, x]), d(op[v, x])) == (4, 3)
    print("width 4 root triple tests, appended colors:", len(m)**3, 4, 3)


if __name__ == "__main__":
    assert __debug__, "enable assertions"
    check_pairs()
    small_families()
    classical()
    level_five()
    small_failure()
