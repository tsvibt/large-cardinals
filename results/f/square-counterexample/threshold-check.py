# Provenance. Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-square-counterexample/threshold-check.py in the project's private working repository.
# Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Local checks on classical tables. Run with Python 3, assertions enabled."""
from collections import Counter, defaultdict
from itertools import combinations


def check(n):
    N = 1 << n

    def val(i):
        return (i & -i).bit_length() - 1 if i else n

    rows = [None] * N

    def mul(i, j):
        if not i:
            return j
        period = rows[i]
        return period[(j - 1) & (len(period) - 1)]

    for i in range(N - 1, 0, -1):
        j = (i + 1) % N
        r = [j]
        while r[-1]:
            assert r[-1] > i
            r.append(mul(r[-1], j))
        assert (len(r) & (len(r) - 1)) == 0
        rows[i] = r

    def root(i):
        return N - (1 << i)

    def cut(i, x):
        return mul(root(i), x)

    F = [[val(mul(x, root(i))) for i in range(n + 1)] for x in range(N)]
    count = Counter()
    incoming = defaultdict(set)
    for x in range(1, N):
        s = val(x)
        b = F[x][s]
        B = F[x][b]
        if B < n and F[x][B] == n:
            incoming[B].add((s, b, cut(B, x)))
    for B, triples in incoming.items():
        # All choices for each pair may be used simultaneously here.
        pairs = {(u, v) for u, v, g in triples}
        marks = sorted({v for p in pairs for v in p})

        def closure(I):
            letters = [g for u, v, g in triples if u in I and v in I]
            queue = [0]
            seen = {0}
            for x in queue:
                for g in letters:
                    y = mul(x, g)
                    if y not in seen:
                        queue.append(y)
                        seen.add(y)
            return seen

        for size in [2, 3, 4]:
            for I in combinations(marks, size):
                if not all(p in pairs for p in combinations(I, 2)):
                    continue
                H = closure(I)
                count['supports'] += 1
                levels = {val(x) for x in H if x}
                assert all(mul(x, y) in H for x in H for y in H)
                for a in levels:
                    assert any(val(z) == a and mul(z, z) == 0 for z in H)
                for d in range(1, B):
                    lo = tuple(i for i in I if i < d)
                    K = {val(x) for x in closure(lo) if x} | set(lo)
                    assert {i for i in levels if i < d} == {i for i in K if i < d}
                    count['localizations'] += 1
                for x in H - {0}:
                    assert cut(B, x) == x
                    stop = next(p for p in range(B + 1) if F[x][p] >= B)
                    if stop not in levels:
                        count['missing'] += 1
                        assert val(x) < stop < F[x][val(x)] < B
                    for L in range(val(x)+1, B+1):
                        z = cut(L, x)
                        if L in I:
                            assert z in H
                        assert all((F[x][i] < L) == (F[z][i] < B) for i in range(B))
                        count['projections'] += 1

        # A can be any square row below B, not just generated ones.
        As = {cut(B, x) for x in range(1, N) if val(x) < B}
        As = [a for a in As if F[a][F[a][val(a)]] == n]
        for A in As:
            f = F[A]
            for u, v, g in triples:
                if v <= u+1 or f[v] >= B:
                    continue
                W = mul(A, g)
                lam = next(i for i in range(B+1) if F[W][i] >= B)
                assert f[u] < lam <= f[v] < B
                for p in range(u+1, v):
                    count['last_steps'] += 1
                    assert F[W][f[p]] == f[F[g][p]]
                    if f[p] >= lam:
                        count['shorten'] += 1
                        assert v < next(i for i in range(B+1) if f[i] >= B) <= F[g][p]
                    else:
                        assert f[p] < lam <= f[v] and f[F[g][p]] < B
                        if v < lam:
                            count['jump'] += 1
    return count



def example():
    """A finite witness with an omitted level at the domain boundary."""
    from pathlib import Path
    from runpy import run_path
    sq = run_path(str(Path(__file__).with_name('F-subsets.py')))
    mul, first = sq['mul'], sq['first']
    m = 6
    n = m + 1
    b = 1 << n
    X, Y, Z = (1 << m) + 6, 3, (1 << m) + 5
    H = set(sq['distances']([X, Y, Z]))
    flags = {1: 1, 2: 2, 4: 4, 1 << m: 1 << m, 3: 2, 5: 2, 6: 3, X: 4, Z: 4}

    def op(u, v):
        if not u:
            return v
        if not v or v == b:
            return 0
        a = mul(u % b, v % b)
        if u > b:
            f = flags[u-b]
            if (v & f) == f:
                a += b
        return a

    labels = H | {b} | {u+b for u in flags} | {1 << i for i in range(3, m)}
    sq['check_table'](op, labels, n+1, 3)
    assert {first(z) for z in H if z} == {0, 1, 2, m}
    for g, i, j in [(X, 1, 2), (Y, 0, 1), (Z, 0, 2)]:
        assert first(op(g+b, 1 << i)) == j and op(g+b, 1 << j) == b
        assert op(b, g+b) == g
    assert op(Z+b, Y+b) == (1 << m) + 4

    # Double the levels and add all cuts. Full verification below is independent
    # of any general result about this construction.
    top = 2*(n+1)
    def start(z):
        return 2*first(z) if z else top

    def image(z, t):
        if not z or t == top:
            return t
        h, r = divmod(t, 2)
        return min(top, start(op(z, 1 << h)) + r)

    def norm(z, t):
        if not z or t == top:
            return z, t
        h = (t+1)//2
        return (op(1 << h, z) if h <= n else z), t

    pairs = sorted({norm(z, t) for z in labels for t in range(top+1)
                    if not z or start(z) < t})
    idx = {pair: i for i, pair in enumerate(pairs)}
    e = idx[0, top]
    level = [start(z) if z else t for z, t in pairs]

    def product(a, b):
        x, t = pairs[a]
        y, s = pairs[b]
        if image(x, level[b]) >= t:
            return e
        return idx[norm(op(x, y), min(t, image(x, s)))]

    ids = range(len(pairs))
    table = [[product(i, j) for j in ids] for i in ids]
    roots = [idx[0, t] for t in range(top+1)]
    action = [[level[row[p]] for p in roots] for row in table]
    assert {i for i in ids if level[i] == top} == {e}
    assert set(level) == set(range(top+1))
    for i, row in enumerate(table):
        assert row[e] == e and table[e][i] == i
        for j in ids:
            assert level[row[j]] == action[i][level[j]]
            assert (row[row[row[j]]] == e) == (level[i] <= level[j])
            y, z = table[j], table[row[j]]
            for k in ids:
                assert row[y[k]] == z[row[k]]

    B = 2*n
    x, g, A = [idx[u+b, top] for u in (X, Y, Z)]
    for z, s, t in [(g, 0, 2), (A, 0, 4), (x, 2, 4)]:
        assert level[z] == s and action[z][s] == t and action[z][t] == B
    letters = [table[roots[B]][z] for z in (x, g, A)]
    sub = {e, *letters}
    todo = list(sub)
    for a in todo:
        for c in list(sub):
            for z in [table[a][c], table[c][a]]:
                if z not in sub:
                    sub.add(z)
                    todo.append(z)
    assert {level[u] for u in sub if u != e} == {0, 2, 4, 12}
    W = table[A][g]
    cutoff = next(i for i in range(B) if action[W][i] >= B)
    assert cutoff == 6
    assert (action[A][1], action[A][2], action[A][action[g][1]]) == (5, 12, 13)
    assert action[g][4] == top
    print('base, doubled, generated cut, first killed:',
          len(labels), len(pairs), len(sub), cutoff)


if __name__ == '__main__':
    example()
    for n in range(7, 16):
        print(2**n, dict(check(n)), flush=True)
