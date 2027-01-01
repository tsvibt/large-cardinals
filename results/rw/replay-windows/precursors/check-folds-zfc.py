# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/precursors/check-folds-zfc.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Explicit strategy for section 2 of woodin-folds.md. Python 3.10+, no -O.
Checks bounded plays including all words and all families of rows at each step.
"""
from bisect import bisect_left
from collections import Counter
from dataclasses import dataclass
from itertools import count
from random import Random


@dataclass
class Board:
    N: int                 # points 0,...,N-1, all active
    r: int
    b: int
    a: int                 # strict bound, initially N
    C: int                 # start of tail, initially N
    K: tuple               # transported t_1,...,t_n
    rows: dict             # (color, index) -> list of images

    def choices(self):
        for t in range(self.r+1, self.a):
            yield 'R', t, None
            for v in range(self.b, t):
                if self.rows['R', v][t] > self.r:
                    yield 'B', t, v

    def zone(self, x):
        return -1 if x < self.b else sum(k <= x for k in self.K)


def start(n):
    N = n + 4
    rows = {('R', z): [min(x, 1) if x <= z else x for x in range(N)]
            for z in range(2, N)}
    for z in range(4, N):
        rows['B', z] = [min(x, 3) for x in range(N)]
    return Board(N, 1, 3, N, N, tuple(range(4, N)), rows)


def invariant(D):
    N, r, b, a, C = D.N, D.r, D.b, D.a, D.C
    assert 0 < r < b < C <= N and r < a <= C
    assert [b, *D.K, C] == sorted(set([b, *D.K, C]))
    for (col, z), f in D.rows.items():
        if z < C:
            assert all(f[x] == x for x in range(C, N))
        if col == 'B':
            if z < a:
                assert all(f[x] == b for x in range(b, C))
            continue
        assert all(f[y] == y for y in f)
        if z < b:
            assert all(f[k] == k for k in D.K if k < a)
        elif z < a:
            cut = next((k for k in D.K if z < k < a), a)
            assert (all(f[x] == r for x in range(b, a)) or
                    all(f[x] == (r if x < cut else x) for x in range(b, a)))


def extend(D, move):
    # Gap labels are temporary. The list U orders them.
    col, t, v = move
    N, r, b, a, C = D.N, D.r, D.b, D.a, D.C
    fresh = count(N).__next__
    T = fresh()
    U = [*range(N), T]
    active = set(range(N))
    old = {key: dict(enumerate(f)) | {T: T} for key, f in D.rows.items()}
    p = old[col, t]
    d, ell, s = [], [], None

    def protect(x):
        g = fresh()
        U.insert(U.index(x), g)
        for f in old.values():
            f[g] = g if f[x] == x else f[x]

    if col == 'R':
        if max(i for i in range(N) if p[i] == r) == t:
            h = fresh()
            y = U[t+1]
            for (color, z), f in old.items():
                if f is p:
                    f[h] = r
                elif color == 'R':
                    f[h] = h if f[y] == y else f[y]
                else:
                    f[h] = b if t >= b else h
            U.insert(t+1, h)
        for x, multiplicity in Counter(p.values()).items():
            if multiplicity > 1:
                protect(x)
    else:
        K = next(k for k in D.K if k > v)
        assert K <= t
        protect(b)
        w, d, ell, klist = [[fresh() for _ in range(b)] for _ in range(4)]
        s, h = fresh(), fresh()
        active.add(s)
        i = U.index(K)
        U[i:i] = [u for pair in zip(w, d) for u in pair]
        high = [s, h] + [u for pair in zip(ell, klist) for u in pair]
        i = U.index(C if C < N else T)
        U[i:i] = high
        for (color, z), f in old.items():
            for x in range(b):
                if color == 'B':
                    f[w[x]] = f[d[x]] = b
                elif z < b:
                    f[w[x]] = f[d[x]] = w[f[x]]
                elif z < a and f[K-1] == K-1:
                    f[w[x]], f[d[x]] = w[x], d[x]
                else:
                    f[w[x]] = f[d[x]] = r
            for y in high:
                f[y] = (y if z < C else r) if color == 'R' else f[C-1]
        for x in range(b):
            p[ell[x]] = p[klist[x]] = d[x]
        for color, c in [('R', r), ('B', b)]:
            before = set(U[:U.index(c)])
            old[color, s] = {x: x if x == T or C <= x < N or x in before else c
                             for x in U}
    # Renumber U, recording X -> U by i.
    i = {u: x for x, u in enumerate(U)}
    F = {(color, i[z]): [i[f[x]] for x in U] for (color, z), f in old.items()}
    return (i, {i[x] for x in active}, F, i.get(s),
            [i[x] for x in d], [i[x] for x in ell], i[C if C < N else T])


def step(D, move, stats):
    invariant(D)
    col, t, v = move
    i, active, F, s, d, ell, cut = extend(D, move)
    p = F[col, i[t]]
    U = range(len(p))
    fibres = [[] for _ in U]
    for x in U:
        fibres[p[x]].append(x)
    q, e, j = [], [], [None] * len(p)
    for x, fibre in enumerate(fibres):
        for u in fibre:
            j[u] = len(q)
            q.append(x)
        if not fibre:
            q.append(x)
        e.append(len(q)-1)
    Y = range(len(q))
    r, b, a, C = e[i[D.r]], e[i[D.b]], e[i[t]], e[cut]
    rows = {}
    for (color, z), f in F.items():
        g = [min(y, e[f[q[y]]]) for y in Y]
        if col == 'B' and color == 'R' and z < i[D.b]:
            for x in range(s+1):
                g[j[x]] = j[f[x]]
        rows[color, e[z]] = g
    if col == 'B':
        for (color, z), f in F.items():
            if color == 'R' and i[D.b] <= z < s:
                assert ('R', j[z]) not in rows
                g = list(Y)
                for x in range(s+1):
                    g[j[x]] = j[f[x]]
                rows['R', j[z]] = g
    for color, mark in [('R', r), ('B', b)]:
        for z in range(mark+1, len(q)):
            if (color, z) not in rows:
                stop = C-1 if b <= z < C else z
                rows[color, z] = [min(mark, y) if y <= stop else y for y in Y]
    E = Board(len(q), r, b, a, C, tuple(e[i[x]] for x in D.K), rows)
    verify(D, move, E, i, active, F, s, d, ell, j, e, stats)
    invariant(E)
    level = D.zone(t)
    assert all(E.zone(y) <= level for y in range(E.r+1, E.a))
    assert sum(E.zone(y) == level for y in range(E.r+1, E.a)) < sum(
        D.zone(x) == level for x in range(D.r+1, D.a))
    assert E.N <= 16*D.N
    stats[col] += 1
    stats['largest'] = max(stats['largest'], E.N)
    return E, [e[i[x]] for x in range(D.N)], [j[x] for x in ell], [e[x] for x in d]


def board_check(N, r, b, active, rows):
    assert 0 < r < b < N and active <= set(range(N))
    assert set(rows) == {(c, z) for c, m in [('R', r), ('B', b)] for z in active if z > m}
    for (color, z), f in rows.items():
        m = r if color == 'R' else b
        assert len(f) == N and f[0] == 0
        assert all(f[x-1] <= f[x] <= x for x in range(1, N)), (color, z, f)
        assert all(f[x] == min(x, m) for x in range(z+1))
        if color == 'R' and z < b:
            assert f[b] == b


def verify(D, move, E, i, active, F, s, d, ell, j, e, stats):
    # Independent checks use the three increasing inclusions i, j, e.
    col, t, v = move
    X, U, Y = range(D.N), range(len(j)), range(E.N)
    r, b, t0 = i[D.r], i[D.b], i[t]
    c = r if col == 'R' else b
    h = e[c]
    board_check(len(j), r, b, active, F)
    board_check(E.N, E.r, E.b, set(Y), E.rows)
    assert move in D.choices()
    assert {i[x] for x in X} <= active
    for seq in ([i[x] for x in X], j, e):
        assert seq[0] == 0 and seq == sorted(set(seq))
    assert j[-1] < E.N and e[-1] == E.N-1 and h in j and h > j[t0]
    assert (E.r, E.b, E.a) == (e[r], e[b], e[t0])
    assert all(e[x] == j[x] for x in range(c))
    q = [bisect_left(e, y) for y in Y]
    assert [q[j[x]] for x in U] == F[col, t0]
    lifted = {(l, z): E.rows[l, e[z]] for l, z in F}
    for key, f in F.items():
        g = lifted[key]
        assert all(g[e[x]] == e[f[x]] for x in U)
        assert all(q[g[y]] == f[q[y]] for y in Y)
    oldkeys = [(l, i[z]) for l, z in D.rows]
    for (l, z), old in D.rows.items():
        f = F[l, i[z]]
        assert all(f[i[x]] == i[old[x]] for x in X)
        assert f[-1] == U[-1] and U[-1] > i[D.N-1]
    # Every violating family would fail also for the maximal family fixing
    # an early y. Check that entire family against the last original input.
    orig = [i[x] for x in X]
    for y in Y:
        x = q[y]
        if x == 0 or y == e[x]:
            continue
        fixed = [F[k] for k in oldkeys if lifted[k][y] == y]
        if fixed:
            lo = orig[bisect_left(orig, x)-1]
            assert any(all(f[z] == z for f in fixed) for z in range(lo+1, x))
            stats['split_fixed'] += 1
    if col == 'R':
        return
    assert s in active and j[t0] < j[s] < h
    assert F['R', s][j.index(h)] == r and E.rows['R', j[s]][h] == h
    for (color, z), f in F.items():
        if color == 'R' and z < s:
            assert f[s] == s
            g = E.rows['R', j[z]]
            assert all(g[j[x]] == j[f[x]] for x in range(s+1))
    assert len(d) == len(ell) == D.b
    assert d == sorted(set(d)) and ell == sorted(set(ell))
    assert all(i[v] < x < t0 and e[i[v]] < j[l] < e[x] and e[x] in j and
               F['B', t0][l] == x for x, l in zip(d, ell))
    # Reachable triples encode exactly the three evaluations of all words.
    L = [j[x] for x in ell]
    work = list(zip(range(D.b), d, L))
    seen = set()
    generators = [(D.rows['R', z], F['R', i[z]], lifted['R', i[z]])
                  for z in range(D.r+1, D.b)]
    while work:
        x, y, z = work.pop()
        if (x, y, z) in seen:
            continue
        seen.add((x, y, z))
        assert x == bisect_left(d, y) == bisect_left(L, z)
        work.extend((f[x], g[y], hrow[z]) for f, g, hrow in generators)
    stats['word_triples'] += len(seen)


def run():
    stats = Counter()

    def visit(D, depth):
        if depth:
            for move in D.choices():
                visit(step(D, move, stats)[0], depth-1)

    for n, depth in [(1, 3), (2, 2), (3, 2)]:
        D = start(n)
        board_check(D.N, D.r, D.b, set(range(D.N)), D.rows)
        assert all(D.rows['R', x][x+1] > D.r for x in range(D.b, D.N-1))
        visit(D, depth)
        print(f'All plays through depth {depth} for n={n} passed.')
    D = start(1)
    D, _, L, K = step(D, ('B', 4, 3), stats)
    todo = sorted(L + K)
    while todo:
        D, tr, _, _ = step(D, ('R', todo.pop(), None), stats)
        todo = [tr[x] for x in todo]
    print('Descending red replay passed. Final size', D.N)
    D = start(2)
    D, tr, L, K = step(D, ('B', 5, 4), stats)
    v, todo = tr[3], sorted(L+K)
    sizes = [D.N]
    for _ in range(2):
        D, tr, _, _ = step(D, ('B', todo.pop(), v), stats)
        v, todo = tr[v], [tr[x] for x in todo]
        sizes.append(D.N)
    print('Repeated blue trigger passed. Sizes', sizes)
    rng = Random(186)
    for _ in range(16):
        D = start(rng.randrange(1, 6))
        for _ in range(8):
            choices = list(D.choices())
            if not choices or D.N > 110:
                break
            D = step(D, rng.choice(choices), stats)[0]
    print('Including sampled plays:', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable assertions.')
    run()
