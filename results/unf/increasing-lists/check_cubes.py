# Provenance. Imported 2026-12-31. Source: branch cardinals/unf-increasing-lists, commit 350968181299, path jobs/2026-12-31-unf-increasing-lists/check_cubes.py in the project's private working repository.
# Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Check the two cubes translation of finite UNF examples, in both directions.

Run python3 check_cubes.py with assertions enabled, no dependencies.
A system is (points, rows, copies), where labels and point names are disjoint
integers and each row lists its images in order. The test examples name their
points 0,...,N, but pruning may leave gaps. Tables are dicts of dicts.
"""
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")


def components(points, edges):
    part = {p: p for p in points}
    for x, y in edges:
        a, b = sorted([part[x], part[y]])
        if a < b:
            for p in part:
                if part[p] == b:
                    part[p] = a
    return sorted(set(part.values()))


def data(system):
    points, rows, _ = system
    domain = {x: points[len(row)-1] for x, row in rows.items()}
    end = {x: row[-1] for x, row in rows.items()}
    crit = {x: next(p for p, q in zip(points, row) if p != q)
            for x, row in rows.items()}
    evaluate = {x: dict(zip(points, row)) for x, row in rows.items()}
    return crit, domain, end, evaluate


def check_jumps(system, unique=True):
    """Check all jump laws, including label laws, independently of the table."""
    points, rows, copies = system
    assert points == sorted(set(points)) and set(points).isdisjoint(rows)
    c, d, end, ev = data(system)
    assert set(copies) == {(x, y) for x, y in product(rows, repeat=2)
                            if end[y] < d[x]}
    for x, row in rows.items():
        assert len(row) <= len(points) and sorted(set(row)) == list(row)
        assert set(row) <= set(points)
        assert c[x] < d[x] < ev[x][c[x]]
        images = [copies[x, y] for y in rows if end[y] < d[x]]
        assert len(images) == len(set(images))
    triples = 0
    for (x, y), h in copies.items():
        assert h in rows and (end[y] >= c[x] or h == y)
        for coord in (c, d, end):
            assert coord[h] == ev[x][coord[y]]
        for p, q in ev[y].items():
            assert ev[h][ev[x][p]] == ev[x][q]
        for z in rows:
            if (y, z) in copies:
                assert copies[x, copies[y, z]] == copies[h, copies[x, z]]
                triples += 1
    edges = {(p, q) for graph in ev.values() for p, q in graph.items() if p < q}
    marks = components(points, edges)
    forms = {}
    for y in points:
        sources = [forms[p] for p, q in edges if q == y]
        forms[y] = set().union(*sources) if sources else {y}
    confluent = all(len(a) == 1 for a in forms.values())
    if unique:
        assert confluent
        assert marks == [p for p in points if forms[p] == {p}]
    for b, t in zip(marks, marks[1:]):
        for p in points:
            if p < b:
                assert any(c[x] == p and d[x] == b and end[x] < t for x in rows)
    return marks, confluent, triples


def encode(system):
    """Off-domain points stay fixed. Ineligible label pairs return the square."""
    points, rows, copies = system
    c, d, end, ev = data(system)
    m = {x: {} for x in points + list(rows)}
    for i in points:
        for j in points:
            m[i][j] = min(i, j)
        for g in rows:
            m[i][g] = g if end[g] < i else c[g]
    for f in rows:
        for i in points:
            m[f][i] = ev[f].get(i, i)
        for g in rows:
            m[f][g] = copies.get((f, g), d[f])
    return m


def check_and_decode(m):
    """Read the idempotents and degree terms using only the multiplication."""
    u = set(m)
    assert all(set(row) == u and set(row.values()) <= u for row in m.values())
    s = {x: m[x][x] for x in u}
    l = {x: m[s[x]][x] for x in u}
    r = {x: m[x][s[x]] for x in u}
    points = sorted(p for p in u if s[p] == p)
    # In these examples the point names are in their semilattice order.
    assert all(m[i][j] == min(i, j) for i, j in product(points, repeat=2))
    assert all(l[x] in points and s[x] in points and r[x] in points for x in u)
    cuts = {p: {y for y in u if r[y] < p} for p in points}
    for part in cuts.values():
        assert all(m[y][z] in part for y, z in product(part, repeat=2))
    labels = u - set(points)
    for x in labels:
        assert l[x] < s[x] < r[x]
        a = cuts[s[x]]
        assert {m[x][y] for y in a} <= cuts[r[x]]
        assert len({m[x][y] for y in a}) == len(a)
        for y in a:
            if r[y] < l[x]:
                assert m[x][y] == y
            else:
                assert r[m[x][y]] > s[x]
            for z in a:
                assert m[x][m[y][z]] == m[m[x][y]][m[x][z]]
    # These constructed tables satisfy the optional left-ideal condition.
    # For a general table, the upward graph only uses products in P.
    assert all(m[x][p] in points for x in u for p in points)
    edges = {(p, m[x][p]) for p in points for x in u
             if m[x][p] in points and p < m[x][p]}
    marks = components(points, edges)
    # All three graphs agree here, since nonidempotent rows fix the tail.
    # In a general table a tail could contribute extra upward or downward edges.
    via_labels = {(p, m[x][p]) for p in points for x in labels if p != m[x][p]}
    via_domains = {(p, m[x][p]) for p in points for x in labels
                   if p <= s[x] and p != m[x][p]}
    assert edges == via_labels == via_domains
    for b, t in product(marks, repeat=2):
        if b < t:
            for p in points:
                if p < b:
                    assert any(s[x] == b and m[b][x] == p and m[x][b] < t
                               for x in u)
    rows = {x: tuple(m[x][p] for p in points if p <= s[x]) for x in labels}
    copies = {(x, y): m[x][y] for x, y in product(labels, repeat=2)
              if r[y] < s[x]}
    return (points, rows, copies), marks


def prune(system, marks):
    """Close component minima under the needed witnesses, copies, evaluations."""
    points, rows, copies = system
    c, d, end, ev = data(system)
    kept, labels = set(marks), set()
    while True:
        before = len(kept), len(labels)
        for b, t in zip(marks, marks[1:]):
            for p in kept:
                if p < b:
                    labels.add(min(x for x in rows
                                   if c[x] == p and d[x] == b and end[x] < t))
        labels.update({h for (x, y), h in copies.items() if x in labels and y in labels})
        kept.update({q for x in labels for p, q in ev[x].items() if p in kept})
        if before == (len(kept), len(labels)):
            break
    assert all({c[x], d[x], end[x]} <= kept for x in labels)
    return (sorted(kept),
            {x: tuple(ev[x][p] for p in sorted(kept) if p <= d[x]) for x in labels},
            {(x, y): h for (x, y), h in copies.items() if x in labels and y in labels})


def example(size, generators, multiplicity=1):
    """Least increasing fillers for these examples only, then duplicate labels."""
    rows = list(generators)
    copies = {}
    for f in rows:
        # Use a separate loop below, since new right operands can arise later.
        assert f[-1] < size
    while True:
        old = len(rows)
        for f, g in product(rows, repeat=2):
            if g[-1] >= len(f)-1 or (f, g) in copies:
                continue
            forced = {f[i]: f[q] for i, q in enumerate(g)}
            h = []
            for i in range(f[len(g)-1]+1):
                h.append(forced.get(i, h[-1]+1 if h else 0))
            h = tuple(h)
            assert list(h) == sorted(set(h)) and h[-1] < size
            if h not in rows:
                rows.append(h)
            copies[f, g] = h
        if old == len(rows):
            break
    index = {(f, k): size+i for i, (f, k) in enumerate(product(rows, range(multiplicity)))}
    return (list(range(size)), {x: f for (f, k), x in index.items()},
            {(x, y): index[copies[f, g], j] for (f, i), x in index.items()
             for (g, j), y in index.items() if (f, g) in copies})


def run(name, system, expected, confluent=True):
    marks, actual, triples = check_jumps(system, unique=False)
    assert actual == confluent and marks == expected
    table = encode(system)
    back, minima = check_and_decode(table)
    assert back == system and minima == marks
    reduced = prune(back, minima)
    assert check_jumps(reduced)[0] == minima
    assert check_and_decode(encode(reduced)) == (reduced, minima)
    print(f"{name}: {len(system[0])} points, {len(system[1])} labels, "
          f"{len(system[2])} products, {triples} LD triples, minima {minima}, "
          f"after pruning {len(reduced[0])} points and {len(reduced[1])} labels")


if __name__ == "__main__":
    small = [(2, 3), (0, 5, 6, 11, 12), (6, 7, 8, 9, 10),
             (0, 1, 8, 9, 10), (0, 1, 2, 9, 10)]
    large = [(2, 3), (0, 1, 2, 5, 6), (0, 7, 8, 15, 16),
             (8, 9, 10, 11, 12), (0, 1, 10, 11, 12)]
    run("sharp", example(14, small), [0, 1, 4, 13])
    run("mixed", example(18, large), [0, 1, 4, 17])
    run("twins", example(18, large, 2), [0, 1, 4, 17])
    # Two extra jumps merge the last mark 13 with a second irreducible 14.
    extra = [tuple(range(13)) + (15, 17), tuple(range(14)) + (16, 17)]
    run("two local roots", example(18, small+extra), [0, 1, 4, 13], False)
