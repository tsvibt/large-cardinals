#!/usr/bin/env python3
# Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of
# Tsvi Benson-Tilsen, 2027-01-01, for the note finiteness-in-PA.md in this folder.
# Revised the same day after two reports: comment corrected, test of (L2) added.
# Not peer reviewed. Plain standard library.
"""Small-case test of the lemmas in finiteness-in-PA.md, sections 4 to 6.

It lists every finite table with a left identity e, x*e = e, left distributivity and the
total preorder "U_x y = e", with at most 4 labels, and adds Laver tables. In each it forms
the whole family of images A_w and tests: level facts (L1) to (L7), the path bound, the
size bound for every generating set (tables with at most 8 labels), and the closed
bound for B. "path minus bound" is the longest path minus 2^s - 1, at its largest. (L2) is tested
once in each table, for all pairs, with the identity U_w' = U_y U_x from its proof.
Sections 2, 3 and 7 and part B are not tested. A test of small cases is not a proof."""
import itertools, time

def B(s, m):
    b = 1
    for r in range(1, s + 1):
        b = 1 + m * sum(b ** j for j in range(2 ** r))
    return b

def tables(n):
    """All n-label tables with e = n-1 that satisfy the three laws."""
    e = n - 1
    R = range(n)
    for v in itertools.product(R, repeat=(n - 1) ** 2):
        t = [list(v[i * (n - 1):(i + 1) * (n - 1)]) + [e] for i in range(n - 1)] + [list(R)]
        if all(t[x][t[y][z]] == t[t[x][y]][t[x][z]]
               for x in range(n - 1) for y in range(n - 1) for z in range(n - 1)):
            yield t

def laver(k):
    """Laver table on 1..2^k, label 2^k is e; returned with labels shifted to 0..2^k-1."""
    N = 2 ** k
    t = [[0] * (N + 1) for _ in range(N + 1)]
    for y in range(1, N + 1):
        t[N][y] = y
    for x in range(N - 1, 0, -1):
        t[x][1] = x + 1
        for y in range(1, N):
            t[x][y + 1] = t[t[x][y]][x + 1]
    return [[t[x][y] - 1 for y in range(1, N + 1)] for x in range(1, N + 1)]

def drop(t, gone):
    keep = [x for x in range(len(t)) if x not in gone]
    new = {x: i for i, x in enumerate(keep)}
    return [[new[t[x][y]] for y in keep] for x in keep]

def levels(t):
    """Level of each label, or None if U_x y = e is not a total preorder with e alone on top."""
    n, e = len(t), len(t) - 1
    le = [[t[x][t[x][t[x][y]]] == e for y in range(n)] for x in range(n)]
    rank = [sum(le[y][x] for y in range(n)) for x in range(n)]
    if any(le[x][y] != (rank[x] <= rank[y]) for x in range(n) for y in range(n)):
        return None
    if [x for x in range(n) if rank[x] == rank[e]] != [e]:
        return None
    vals = sorted(set(rank))
    return [vals.index(r) for r in rank]

def closure(t, gens):
    have = set(gens) | {len(t) - 1}
    while True:
        new = {t[x][y] for x in have for y in have} - have
        if not new:
            return have
        have |= new

def family(t):
    """All images A_w with one composite H_w for each."""
    n = len(t)
    start = tuple(range(n))
    seen, todo = {start}, [start]
    while todo:
        H = todo.pop()
        yield H
        for p in range(n):
            K = tuple(t[p][a] for a in H)
            if K not in seen:
                seen.add(K)
                todo.append(K)

def longest(t, S, d):
    e = len(t) - 1
    memo = {}
    def go(x):
        if x not in memo:
            memo[x] = 1 + max([go(z) for z in {t[x][y] for y in S} - {e}], default=0)
        return memo[x]
    return max([go(x) for x in S if x != e], default=0)

def test(t, sizes, count):
    d = levels(t)
    if d is None:
        return False
    n, e, top = len(t), len(t) - 1, max(d)
    U = lambda x, y: t[x][t[x][t[x][y]]]
    for x in range(n):
        for y in range(n):
            if d[x] < d[y]:
                w = U(y, x)
                assert w != e and d[w] == d[x]
                assert all(U(w, z) == U(y, U(x, z)) for z in range(n))
    for H in family(t):
        S = set(H)
        assert all(t[x][y] in S for x in S for y in S) and e in S
        for x in range(n):
            assert d[H[x]] >= d[x]
            for y in range(n):
                if d[x] <= d[y]: assert d[H[x]] <= d[H[y]]
                if d[x] < d[y] and H[x] != e: assert d[H[x]] < d[H[y]]
        L = {d[x] for x in S} - {top}
        r = len(L)
        for p in S - {e}:
            assert all(t[p][x] == e for x in S if d[x] == max(L))
            assert all(d[t[p][x]] == d[x] for x in S if d[x] < d[p])
            assert len({d[t[p][x]] for x in S} - {top}) <= r - 1
        assert longest(t, S, d) <= 2 ** r - 1
        count['images'] += 1
    count['path minus bound'] = max(count['path minus bound'], longest(t, set(range(n)), d) - (2 ** top - 1))
    if sizes:
        for m in range(n):
            for G in itertools.combinations(range(n - 1), m):
                if len(closure(t, G)) == n:
                    assert n <= B(top, m)
                    count['generating sets'] += 1
    return True

if __name__ == '__main__':
    t0 = time.time()
    for n in range(1, 5):
        c = {'images': 0, 'generating sets': 0, 'path minus bound': -10 ** 9}
        al = list(tables(n))
        good = sum(test(t, True, c) for t in al)
        print(f'labels {n}: {len(al)} tables with the laws, {good} with the preorder;', c)
    for k in range(1, 6):
        c = {'images': 0, 'generating sets': 0, 'path minus bound': -10 ** 9}
        t = laver(k)
        print(f'Laver table {2**k}:', test(t, k <= 3, c), c)
        if k >= 2:
            c = {'images': 0, 'generating sets': 0, 'path minus bound': -10 ** 9}
            print(f'Laver table {2**k} without label 1:', test(drop(t, {0}), k <= 3, c), c)
    for s in range(0, 5):
        for m in range(0, 5):
            assert B(s, m) <= (2 * m + 1) ** (2 ** (s * (s + 1) // 2) - 1)
    print('closed bound for B holds for s, m < 5; B(s,1) =', [B(s, 1) for s in range(4)])
    print('seconds: %.1f' % (time.time() - t0))
