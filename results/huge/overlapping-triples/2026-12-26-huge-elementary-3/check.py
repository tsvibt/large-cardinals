# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-3/check.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Run python3 check.py. No dependencies, assertions must be enabled."""
from itertools import product, combinations


def classical(n):
    size = 1 << n
    table = [list(range(size))] + [None] * (size - 1)
    for x in range(size - 1, 0, -1):
        row = [0]
        y = (x + 1) % size
        while y:
            assert y > x and row[-1] < y
            row.append(y)
            y = table[y][(x + 1) % len(table[y])]
        assert len(row) & (len(row) - 1) == 0
        table[x] = row
    return table


def extension(T, mul, d):
    """T has integer labels, e=0, d(0) above all visible levels."""
    Z = {t for t in T if d(t) == 0}
    A = {t for t in T - Z if all(mul(z, t) == 0 for z in Z)}

    def C(t):
        return 0 if not t else ('C', t)

    def U(t, p):
        return mul(t, mul(t, mul(t, p)))

    H = T | {C(t) for t in T - Z}
    V = H - Z
    B = {('B', z, t) for z, t in product(Z, A)}
    P = H | B
    X = {('X', z, t) for z, t in product(Z, A)}
    W = {('W', h) for h in V}
    S = P | X | W

    def cut(t):
        return C(t) if t in T else t

    def op(a, b):
        if a in P:
            if b in W:
                return 'W', op(a, b[1])
            if b in B or b in X:
                tag, z, t = b
                if a in V:
                    return tag, op(a, z), op(a, t)
                if tag == 'B':
                    return cut(op(a, z))
                return 'W', op(a, z)
            if a in B:
                return C(a[2]) if b in Z else 0
            if b not in T:
                return C(op(a, b[1]))
            if a not in T:
                return U(a[1], b)
            return mul(a, b)
        if a in W:
            return 0 if b in P else cut(a[1])
        _, z, t = a
        if b in X:
            return 'B', z, t
        if b in W:
            return 'B', U(t, z), 0
        if b in V:
            return 0
        return C(t)

    def level(a):
        if a in T:
            return d(a)
        if a in V:
            return d(a[1])
        if a in B:
            return 0
        return -1

    for z, t in product(Z, A):
        x = ('X', z, t)
        assert op(x, x) == ('B', z, t)
        assert op(x, op(x, x)) == C(t)
        for p in T - Z:
            assert op(p, x) == ('X', mul(p, z), mul(p, t))
    return S, op, level, A


def check_extension(n):
    table = classical(n)

    def mul(x, y):
        return table[x][y % len(table[x])]

    def d(x):
        return (x & -x).bit_length() - 1 if x else n

    T = {x for x in range(1 << n) if mul(x, mul(x, mul(x, x))) == 0}
    assert all(mul(x, y) in T for x, y in product(T, repeat=2))
    S, op, level, A = extension(T, mul, d)
    assert all(op(x, y) == mul(x, y) for x, y in product(T, repeat=2))
    idx = {x: i for i, x in enumerate(S)}
    P = [[idx[op(x, y)] for y in S] for x in S]
    D = list(map(level, S))
    for i, a in enumerate(P):
        assert a[idx[0]] == idx[0] and P[idx[0]][i] == i
        for j, b in enumerate(P):
            assert (a[a[a[j]]] == idx[0]) == (D[i] <= D[j])
            ab = P[a[j]]
            for k in range(len(S)):
                assert a[b[k]] == ab[a[k]]
    print('T', len(T), 'endpoints', sorted({d(t) for t in A if t}),
          'extension', len(S), 'LD tests', len(S)**3)


def check_feedback():
    """The one-row proof only needs a 31-element homomorphism check."""
    table = classical(17)
    orig = table[12]
    small = classical(5)
    assert len(orig) == 16
    J = [orig[y % 16] % 65536 + (y // 16) * 65536 for y in range(32)]
    domain = set(range(32)) - {1}
    for i, j in product(domain, repeat=2):
        k = small[i][j % len(small[i])]
        assert k in domain and J[k] == table[J[i]][J[j] % len(table[J[i]])]
    table[12] = J

    def mul(x, y):
        return table[x][y % len(table[x])]

    def level(x):
        return (x & -x).bit_length() - 1 if x else 17

    def trajectory(x):
        return level(x), level(mul(x, x)), level(mul(x, mul(x, x)))

    S = {131065, 131042, 12}
    while True:
        old = S.copy()
        columns = {}
        for a in old:
            k = len(table[a])
            if k not in columns:
                columns[k] = {x % k for x in old}
            S.update(table[a][j] for j in columns[k])
        if old == S:
            break
    x = 65529
    assert len(S) == 2932 and x not in S and set(table[x]) <= S
    # Literal crossings over the original 2,932-element table.
    Z = {v for v in S if level(v) == 0}
    A = {t for t in S if level(t) > 0 and all(mul(z, t) == 0 for z in Z)}
    assert len(Z) == 738 and len(A) == 114
    assert A == {t for t in S if level(t) >= 9}
    assert sum(level(t) == 9 for t in A) == 46
    assert all(mul(t, 131065) == 131065 for t in A)
    assert mul(61952, 61952) == 64512 and mul(61952, 64512) == 65536
    assert trajectory(61952) == (9, 10, 16)
    assert mul(65536, 61952) != 61952
    print('Literal crossing endpoint segment', len(A), 'elements from level 9')

    S.add(x)
    for a in S:
        assert a % 32 in domain
        assert mul(0, a) == a and mul(a, 0) == 0
        if a:
            assert len(table[a]) <= 65536 and 12 not in table[a]
            assert mul(a, x) == mul(a, 131065)
        action = [level(mul(a, 1 << j)) for j in range(17)] + [17]
        assert all(level(v) == action[level(i)] for i, v in enumerate(table[a]))
        assert action[len(table[a]).bit_length()-1:] == [17] * (19-len(table[a]).bit_length())
        for j in range(18):
            assert (action[action[action[j]]] == 17) == (level(a) <= j)
    assert {a for a in S if level(a) == 16} == {65536}
    assert set(combinations((0, 1, 2, 4, 16), 3)) <= set(map(trajectory, S))
    assert trajectory(131042) == (1, 2, 4) and trajectory(12) == (2, 4, 16)
    assert trajectory(x) == (0, 1, 2) and trajectory(65533) == (0, 1, 16)
    for i in range(x, x + 4):
        assert mul(i, 131065) == i + 1 and mul(i, x) == i + 1
    assert mul(65533, 131042) == 65536
    assert mul(65536, x) == 131065 and mul(65536, 131042) == 131042
    assert mul(65531, 131042) == 65536
    assert [level(mul(x, 1 << j)) for j in range(3)] == [1, 2, 17]
    assert [level(mul(65530, 1 << j)) for j in range(3)] == [0, 2, 17]
    print('Feedback base', len(S), 'levels 0 through 16, probes verified')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for width in range(1, 6):
        check_extension(width)
    check_feedback()
