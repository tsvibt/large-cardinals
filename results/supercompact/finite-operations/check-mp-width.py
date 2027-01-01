# Provenance. Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/check-mp-width.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for mp-width.md. Python 3.10+, standard library only.
Check the two concrete wide-map constructions without the later hull maps.
Also enumerate the two-coordinate obstruction with arbitrary extra rows.
"""
from itertools import combinations, product


def path_table(n, free=True):
    # Tokens are a tag and a nonempty tuple of vertices. Every token
    # except 'w' is a point. Each 'w' shares its height with 'h'.
    levels = []
    moves = []
    end = {}

    def visit(s):
        if free:
            levels.append(('o', s))
            for k in range(s[0]):
                visit((k,) + s)
        levels.append(('h', s))
        moves.append(('w', s))

    for j in range(n):
        levels.extend([('p', (j,)), ('e', (j,))])
        for i in range(j):
            visit((i, j))
        end[j] = len(levels) - 1

    ht = {x: i for i, x in enumerate(levels)}
    ht.update({x: ht['h', x[1]] for x in moves})
    tokens = levels + moves

    def p(w):
        return 'p', w[1][:1]

    def q(w):
        return 'p', w[1][-1:]

    def copy(w, x):
        a, b = w[1][0], w[1][-1]
        tag, s = x
        if s[-1] < a:
            return x
        if s[-1] > a:
            return None
        if tag == 'p':
            return q(w)
        if tag == 'e':
            return ('o', w[1]) if free else ('e', (b,))
        return tag, (s + w[1][1:] if free else (s[0], b))

    app = {w: {x: copy(w, x) for x in tokens if ht[x] <= end[w[1][0]]}
           for w in moves}
    squares = 0
    for w, d in app.items():
        assert d[p(w)] == q(w)
        assert all(x in d and d[x] == x for x in tokens if ht[x] < ht[p(w)])
        assert len(d) == len(set(d.values()))
        assert max(map(ht.get, d)) < ht[q(w)]
        assert max(map(ht.get, d.values())) < ht[w]
        img = [ht[d[u]] for u in levels if u in d]
        assert img == sorted(set(img))
        for x, xx in d.items():
            assert d[levels[ht[x]]] == levels[ht[xx]]
            assert (x[0] == 'w') == (xx[0] == 'w')
            if x[0] != 'w':
                continue
            assert (d[p(x)], d[q(x)]) == (p(xx), q(xx))
            assert set(app[x]) == set(app[xx])
            assert all(d[t] == t for t in app[x])
            for y, yy in d.items():
                assert (y in app[x]) == (yy in app[xx])
                if y in app[x]:
                    assert d[app[x][y]] == app[xx][yy]
                    squares += 1

    # In the free version every increasing path has a unique observation
    # at the marker of its first vertex. In the flat version they coincide.
    paths = 0
    for a, b in combinations(range(n), 2):
        values = set()
        for size in range(b-a):
            for inside in combinations(range(a+1, b), size):
                vertices = (a,) + inside + (b,)
                z = 'e', (a,)
                path_move = None
                for i, j in zip(vertices, vertices[1:]):
                    edge = 'w', (i, j)
                    z = app[edge][z]
                    path_move = edge if path_move is None else app[edge][path_move]
                assert z == app[path_move]['e', (a,)]
                values.add(z)
                paths += 1
        assert len(values) == (2**(b-a-1) if free else 1)

    # Formula (2) of the original MP note, and its use with repeated starts.
    for u in moves:
        incoming = [x for x in app[u] if x in app and q(x) == p(u)]
        for l, m in product(incoming, repeat=2):
            val = app[app[u][l]].get(app[m].get(p(l)))
            assert (val == q(u)) == (ht[p(l)] < ht[p(m)])
    return len(moves), len(levels), squares, paths


def nested():
    # Section 7 with finite sample cutoffs. Test structural equations only.
    # A token (block, kind, path) is local when block is an integer, and
    # global when block is None. Levels appear in their actual table order.
    levels, moves, end = [], [], {}
    alpha = (1, 2, 3)
    def visit(g, s):
        levels.append((g, 'o', s))
        for k in range(s[0]):
            visit(g, (k,)+s)
        levels.append((g, 'h', s))
        moves.append((g, 'w', s))

    def build(g, n):
        for j in range(n):
            levels.append((g, 'p', (j,)))
            if g is None:
                build(j, alpha[j]+3)
            levels.append((g, 'e', (j,)))
            for i in range(j):
                visit(g, (i, j))
            end[g, j] = len(levels)-1

    build(None, len(alpha))
    ht = {x: i for i, x in enumerate(levels)}
    ht.update({x: ht[x[0], 'h', x[2]] for x in moves})
    p = {x: (x[0], 'p', x[2][:1]) for x in moves}
    q = {x: (x[0], 'p', x[2][-1:]) for x in moves}
    def image(w, t):
        g, _, path = w
        block, tag, s = t
        i, j = path[0], path[-1]
        if ht[t] < ht[p[w]]:
            return t
        if g is None and block is not None:
            assert block == i
            return j, tag, tuple(a if a < alpha[i] else a+alpha[j]-alpha[i] for a in s)
        assert g == block
        if tag == 'p':
            return q[w]
        if tag == 'e':
            return g, 'o', path
        return g, tag, s + path[1:]

    app = {w: {x: image(w, x) for x in levels+moves
               if ht[x] <= end[w[0], w[2][0]]} for w in moves}
    cases = 0
    for w, d in app.items():
        assert d[p[w]] == q[w]
        assert max(map(ht.get, d)) < ht[q[w]]
        assert max(map(ht.get, d.values())) < ht[w]
        assert len(d) == len(set(d.values()))
        assert all(d[levels[ht[x]]] == levels[ht[y]] for x, y in d.items())
        vals = [ht[d[x]] for x in levels if x in d]
        assert vals == sorted(set(vals))
        for x in moves:
            if x not in d:
                continue
            xx = d[x]
            assert (p[xx], q[xx]) == (d[p[x]], d[q[x]])
            for t, tt in d.items():
                assert (t in app[x]) == (tt in app[xx])
                if t in app[x]:
                    assert d[app[x][t]] == app[xx][tt]
                    cases += 1
    def starts(w):
        return {p[x] for x in app[w] if x in q and q[x] == p[w]}
    for i, j in combinations(range(len(alpha)), 2):
        x = None, 'w', (i, j)
        y = i, 'w', (alpha[i]+1, alpha[i]+2)
        old = {app[x][z] for z in starts(y)}
        new = starts(app[x][y]) - old
        assert new == {(j, 'p', (k,)) for k in range(alpha[i], alpha[j])}
        assert all(min(map(ht.get, old)) < ht[t] < max(map(ht.get, old)) for t in new)
    return len(moves), len(levels), cases


def score(A):
    # One witness row, exactly the two-case rule of the note.
    f = {}
    for a, b in sorted(A, key=max):
        z = max(a, b)
        for (s, t), v in f.items():
            if max(s, t) < max(a, b):
                if (a < b and a < s) or (a > b and s < b and t == b and v == b):
                    z = min(z, s)
        f[a, b] = z
    return f


def holes(limit=6):
    # Work on the projection to starting points. Coordinate closure in
    # arity two means diagonals plus any undirected graph of pairs.
    total = compatible = 0
    for m in range(3, limit+1):
        F = tuple(range(m))
        for E in combinations(F, 3):
            optional = [pair for pair in combinations(F, 2) if not set(pair) <= set(E)]
            base = set(product(E, repeat=2)) | {(x, x) for x in F}
            for bits in range(1 << len(optional)):
                A = set(base)
                for k, (s, t) in enumerate(optional):
                    if (bits >> k) & 1:
                        A.update([(s, t), (t, s)])
                f = score(A)
                total += 1
                for s, t in A:
                    if s < t:
                        assert f[s, t] == s+1
                    if t < s:
                        assert f[s, t] == (t-1 if (t-1, t) in A else s)
                a, b, c = E
                if f[c, a] < a or f[c, b] < b:
                    assert f[c, a] != f[c, b] or (f[c, a] < a) != (f[c, b] < b)
                    continue
                compatible += 1
                assert a < b-1 and (b-1, b) not in A
                assert (a-1, a) not in A
                assert bits != (1 << len(optional)) - 1
    return total, compatible


if __name__ == '__main__':
    for free in (False, True):
        print('free' if free else 'flat', '(moves, levels, squares, paths)', path_table(7, free))
    print('nested (moves, levels, squares)', nested())
    print('domains with marked triples, passing the two-row slide test', holes())
