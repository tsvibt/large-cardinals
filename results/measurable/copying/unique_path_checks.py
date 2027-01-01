# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/unique_path_checks.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for Two positions on a path. Python 3.10+, no dependencies.

Run with python3 unique_path_checks.py. This tests finite examples and the
tagged-fibre combinatorics. It does not verify the arithmetic reduction.
Columns are integers with bit j set for member j. Vertex order is integer order.
"""
from itertools import product


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def below(a):
    return (1 << a) - 1


def read(C, x, F, kind):
    """First two entries, with None for any absent position."""
    if kind == '+':
        choices = (z for z in bits(C[F]) if C[z] >> x & 1)
    elif kind == '-':
        choices = bits(C[F] & ~C[x])
    elif kind == '>=':
        choices = bits(C[F] & ~below(x))
    else:
        raise ValueError(kind)
    return next(choices, None), next(choices, None)


def good_support(C, z, b):
    return C[z].bit_length() <= b


def masks(C, old, positions, sharp):
    """Distinct truth sets of all single tests, restricted to positions."""
    z = tuple(positions)
    const = [tuple([a] * len(z)) for a in old]
    leaves = const + [z]
    expressions = set(leaves)
    specs = [(u, v, '+') for u, v in product(leaves, repeat=2)]
    if sharp:
        specs = ([(u, z, '+') for u in const] + [(z, v, '+') for v in const]
                 + [(const[0], z, '-')])  # old starts at 0
    else:
        specs += [(u, v, k) for u, v in product(leaves, repeat=2)
                  for k in ('-', '>=')]
    for u, v, k in specs:
        vals = [read(C, x, F, k) for x, F in zip(u, v)]
        for j in (0, 1):
            expressions.add(tuple((row[j] or 0) if sharp else row[j] for row in vals))
    tests = set()
    for u, v in product(expressions, repeat=2):
        eq = lt = edge = 0
        for t, x, y in zip(z, u, v):
            if x is None or y is None:
                continue
            if x == y:
                eq |= 1 << t
            elif x < y:
                lt |= 1 << t
                if C[y] >> x & 1:
                    edge |= 1 << t
        tests.update((eq, lt, edge))
    return tests


def differences(C, Xi, Xn, sharp):
    old = sorted(Xi)
    positions = sorted(z for z in Xn if good_support(C, z, max(old)))
    tests = masks(C, old, positions, sharp)
    out = set()
    for a in old:
        W = sum(1 << z for z in positions if good_support(C, z, a))
        sub = {A & W for A in tests}
        if sharp:
            out.update(sub)
        else:
            for A in sub:
                out.update(A & ~B for B in sub)
    return out


def verify(C, X, h, marks, sharp):
    """Check the entire finite definition for either version. Returns a reason."""
    V = set(range(len(C)))
    if not (len(X) >= 2 and 0 < h < len(C) and {0, h} <= X[0]
            and X[-1] <= V and any({b, u} <= X[0] for b, u in marks)):
        return 'bad input'
    if not all({b, u} <= X[-1] and b > h for b, u in marks):
        return 'bad mark'
    if any(c < 0 or c.bit_length() > j for j, c in enumerate(C)):
        return 'backward edge'
    if len({C[t] for t in X[-1]}) != len(X[-1]):
        return 'duplicate column'
    prev = 0
    for Xi in X:
        pre = {z for z in Xi if z < h}
        if pre != set(range(len(pre))) or len(pre) <= prev:
            return 'bad prefix'
        prev = len(pre)
    final = sum(1 << z for z in X[-1])
    for Xi, Y in zip(X, X[1:]):
        if not Xi <= Y:
            return 'not nested'
        for x, F in product(Xi, repeat=2):
            for k in ('+', '-', '>='):
                if any(z is not None and z not in Y for z in read(C, x, F, k)):
                    return 'late answer'
        required = differences(C, Xi, X[-1], sharp)
        if not required <= {C[t] & final for t in Y}:
            return 'missing column'

        def problem(b, u, p):
            c = max(x for x in Xi if x < b)
            if any(good_support(C, z, c) and not (C[p] >> z & 1)
                   for z in X[-1]):
                return 'initial containment'
            for F, x in product(sorted(Xi), sorted(X[-1])):
                if x >= p:
                    continue
                if sharp:
                    first, second = read(C, x, F, '+')
                    questions = (first,) if second is None else ()
                else:
                    questions = [v for k in ('+', '-', '>=') for v in read(C, x, F, k)]
                for z in questions:
                    if z is not None and good_support(C, z, b):
                        if ((C[z] >> p) ^ (C[u] >> z)) & 1:
                            return f'copy fails for x={x}, z={z}, F={F}, p={p}, u={u}'
            return None

        for b, u in marks:
            if {b, u} <= Xi:
                failures = [problem(b, u, p) for p, v in marks
                            if {p, v} <= Y and p < b]
                if None not in failures:
                    return failures[0] if failures else 'no child'
    return 'pass'


def example(sharp):
    # Place all subsets of [0,5) in the first 32 columns. The old vertices
    # are 0,2,5. Any additional required column contains a point >=5, so it
    # cannot change the tests on W_5. The fifth vertex (index 4) is the copy.
    C = [0, 1, 3, 2, 15, 16]
    C += sorted(set(range(32)) - set(C))
    if sharp:
        nor_check(C)
    X0 = {0, 2, 5}
    C += sorted(differences(C, X0, set(range(32)), sharp) - set(C))
    X = [X0, set(range(len(C)))]
    ok = verify(C, X, 2, [(5, 0), (4, 0)], sharp)
    bad = verify(C, X, 2, [(5, 2), (4, 0)], sharp)
    assert ok == 'pass' and bad.startswith('copy fails'), (ok, bad)
    print('One comparison' if sharp else 'Full', len(C), 'vertices:', ok, '| modified:', bad)


def fibre_check(n=8):
    """All partial regressive maps on [0,n), including the empty map."""
    count = 0
    for f in product(*(range(-1, x) for x in range(n))):
        count += 1
        colors = []
        for y in f:
            colors.append(0 if y == -1 else 1 - colors[y])
        full = [{t for t, y in enumerate(f) if y == x} | {x} for x in range(n)]
        for x in range(n):
            hits = [j for j, block in enumerate(full) if x in block]
            assert x in hits and len(hits) <= 2
        for color in (0, 1):
            A = {t for t in range(n) if f[t] >= 0 and colors[t] == color}
            S = {f[t] for t in A}
            assert not (A & S)
            blocks = {x: {x} | {t for t in A if f[t] == x} for x in S}
            for p in A:
                x = f[p]
                assert [y for y in S if x in blocks[y]] == [x]
                assert x < p and p in blocks[x]
    print('Partial regressive maps:', count, 'passed, both colors checked')


def nor_check(C):
    # All distinct pairs of the first 32 sets. Their singleton columns
    # exist here for the first 5 vertices. Add the rest to test the identity.
    C = C[:32]
    C += [1 << i for i in range(5, 32)]
    singles = [C.index(1 << i) for i in range(32)]
    for z in range(5):
        P = [read(C, z, F, '+')[0] or 0 for F in singles]
        for s, t in product(range(32), repeat=2):
            nor = P[s] == (P[t] if s != t else 0)
            assert nor == (not ((C[s] | C[t]) >> z & 1))
    print('NOR: 5120 comparisons passed, including the empty column')


def record_check():
    # Enumerate temporary vertices with arbitrary extra contents in a small
    # graph. Values are 0,1. Tags are 2,3 and the record marker is 4.
    # Each tag has two possible fields. There are four correct parent records.
    C = [0, 1, 2, 2, 2]
    def add(*xs):
        C.append(sum(1 << i for i in set(xs)))
        return len(C) - 1
    fields = [[add(t, x) for x in range(2)] for t in (2, 3)]
    parents = {add(4, fields[0][x], fields[1][y]): (x, y)
               for x, y in product(range(2), repeat=2)}
    # Membership among these labels is used only for the projection tests.
    # This small fixture is not itself claimed to satisfy the graph rules.
    def inside(x, y):
        return bool(C[y] >> x & 1)
    def compare(x, y):
        return (x == y, x < y, inside(x, y))
    v = len(C)
    C.append(0)
    realized = set()
    for mask in range(1 << v):
        C[v] = mask
        q, other = read(C, 4, v, '+')
        if q not in parents or other is not None:
            continue
        u, w = [read(C, t, v, '+')[0] or 0 for t in (2, 3)]
        if not inside(u, q) or not inside(w, q):
            continue
        entries = [a or 0 for a in read(C, 0, v, '-')]
        for x, y in product(entries, repeat=2):
            if x < 2 and y < 2 and inside(x, u) and inside(y, w):
                assert (x, y) == parents[q]
                assert compare(x, y) == compare(*parents[q])
                realized.add(q)
    assert realized == set(parents)
    print('Temporary records:', 1 << v, 'checked, all four value pairs recovered')


if __name__ == '__main__':
    example(True)
    example(False)
    fibre_check()
    record_check()

