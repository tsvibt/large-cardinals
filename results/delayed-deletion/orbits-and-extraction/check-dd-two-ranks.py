# Provenance. Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/check-dd-two-ranks.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Symbolic base cases for DD-two-ranks.md. Run without -O, Python >= 3.10.

The rational numbers encode order, not numerical mask positions.
The generic closure and the spacing bounds are proved in the note.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import pairwise

if not __debug__:
    raise SystemExit("Run without -O")
# A small table used only to choose fillers. Check every choice directly below.
LOW = {tuple(map(int, t)) for t in (
    "", "0", "01", "012", "0123", "01234", "0124", "013", "0134", "014",
    "02", "024", "03", "04", "1", "12", "124", "13", "14", "2", "23",
    "234", "24", "3", "34", "4")}
W, V, E = Q(21, 4), Q(11, 2), Q(7)
MID = Q(43, 8)
START = (1, 2, 4, Q(41, 8), E)


def proj(p):
    return tuple(x for x in p if x < 5)


def delta(p):
    return next((i for i, x in enumerate(p) if i != x), len(p))


def at(p, i):
    return p[i] if i < len(p) else 5


@cache
def low_choice(a, b):
    return min((c for c in LOW if delta(c) == at(a, delta(b))
                and all(at(c, x) == at(a, at(b, i)) for i, x in enumerate(a))),
               key=lambda c: (-len(c), c))


def fill(r, y):
    if r == [3, 4]:
        return MID
    if r in ([1, 2, 4], [0, 2, 4], [2, 3, 4], [0, 1, 4]):
        return 5 + (y - 5) / 10
    left = max(Q(5), r[-1]) if r else Q(5)
    top = (W if left < W else V if left < V else E) if r and r[-1] >= 4 else E
    return (left + min(y, top)) / 2


@cache
def recipe(p, b):
    """p is the first five values of f, b lists the outputs of g below 5."""
    forced = tuple((p[i], p[j]) for i, j in enumerate(b) if j < len(p))
    low = low_choice(proj(p), b)
    r = []
    for x, y in forced:
        while len(r) < min(x, 5):
            r.append(low[len(r)] if len(r) < len(low) else fill(r, y))
        if x < 5:
            r.append(y)
    return tuple(r), forced


N = Q(50001, 10000)  # formal name for n+1
SEEDS = LOW | {(*p[:-1], N) for p in LOW if p and p[-1] == 4} | {
    (0, 3, V), (1, 3, Q(6)), (2, 4, MID), (2, MID, V), (3, 4, MID), START}
symbols = {N, MID, V, Q(6), E}


def band(x):
    assert x >= 4
    return int(x >= MID) + int(x >= V)


def register(p):
    for x in p:
        assert type(x) is int and 0 <= x <= 4 or type(x) is Q and N <= x <= E
        if x > 4:
            symbols.add(x)
    assert all(x < y for x, y in pairwise(p))


def right(p):
    """Check the first three values and low projection used by an upper left mask."""
    register(p)
    assert proj(p) in LOW
    if N in p:
        assert p[-1] == N and (*p[:-1], 4) in LOW
    if len(p) < 3:
        return
    a, x, y = p[:3]
    if x <= 3:
        if y > 4:
            if (a, x) == (0, 3):
                assert y >= V
            elif (a, x) == (1, 3):
                assert y >= 6
            else:
                assert (a, x, 4) in LOW
    elif a in (0, 1):
        assert y > N  # massive gap even when x = 4
    elif a == 2:
        assert (x == 4 and y >= MID) or (x == MID and y >= V)
    elif a == 3:
        assert x == 4 and y >= MID
    elif a == 4:
        assert x < MID and y > N


def check_links(p):
    if delta(p) == 2 and len(p) >= 3:
        x = p[2]
        if x < len(p):
            assert (x == 3 and p[3] >= 4) or (x == 4 and p[4] >= MID)
            assert len(p) == x+1 or (x == 3 and len(p) == 5 and p[4] == E)
    if delta(p) == 3 and len(p) >= 5:
        assert (p[3] == 4 and p[4] >= MID) or (p[3] == MID and p[4] >= V)


def audit(p, b, r, pairs):
    i = delta(b)
    d = p[i]
    assert pairs == tuple((p[k], p[t]) for k, t in enumerate(b) if t < len(p))
    moved = pairs[i:]
    assert moved[0][0] == d and all(x < y for x, y in moved)
    assert all(x == y < d for x, y in pairs[:i])
    assert all(x < X and y < Y for (x, y), (X, Y) in pairwise(pairs))
    end = moved[-1][0]
    if d >= 4:
        assert all(band(x) == band(d) for x, y in moved)
        assert all(band(y) == band(d) for x, y in moved[:-1])
        assert all(y > N for x, y in moved[1:])
        if len(moved) > 1:
            assert N not in {t for xy in moved for t in xy}
        return 'upper'
    right(r)
    assert len(r) == min(5, end+1) and delta(r) == d
    assert all(r[x] == y for x, y in pairs if x <= 4)
    assert r[-1] == moved[-1][1] if end <= 4 else r[-1] < moved[-1][1]
    if end <= 4:
        return 'short'
    anchors = list(enumerate(r)) + [(x, y) for x, y in moved if x > 4]
    assert all(x < X and y < Y for (x, y), (X, Y) in pairwise(anchors))
    v = tuple(y for x, y in anchors if y < 4)
    assert v in {(), (0,), (1,), (0, 1)}
    if v == (0, 1):
        assert r[2] == end == MID and anchors[-1][1] >= V
    high = [(x, y) for x, y in anchors if y >= 4]
    assert high[0][0] == len(v)
    assert N not in [y for x,y in high]
    if high[0][1] == 4:
        assert v in {(), (0,)}
    if v == (1,):
        assert high[0][1] >= MID
    assert all(y > N for x, y in high[1:])
    assert all(band(y) == band(high[0][1]) for x, y in high[:-1])
    assert all(y > x for x, y in high)
    for (u,y), (v,Y) in pairwise(high):
        if v > 4 and v > y:
            assert y > N and v > N and band(v) == band(y)
    return 'long'


def levels():
    # A direct check of the small level arithmetic used in the generic proof.
    for k, p in enumerate((2, 8, 14)):
        others = ((), (6,), (6,12))[k]
        assert all(m <= p-2 for m in others)
        assert p-1 >= 1
        # A short source, a long source and a 4-starting source respectively.
        assert 18 - 4 >= p
        assert 18 - 2 >= p+1
        assert (4-1, 11-2, 18-2)[k] >= p+1
    assert 9-2 >= 6 and 4-1 >= 2


def run():
    levels()
    short = SEEDS.copy()
    done = set()
    outputs = {'upper': set(), 'long': set(), 'short': set()}
    active = 0
    while short - done:
        p = (short-done).pop()
        done.add(p)
        assert len(p) <= 5
        right(p)
        check_links(p)
        for b in LOW:
            i = delta(b)
            if i == len(b) or b[i] >= len(p):
                continue  # a cut suffices
            active += 1
            r, pairs = recipe(p, b)
            kind = audit(p, b, r, pairs)
            outputs[kind].add((r, pairs))
            if kind == 'short':
                short.add(r)
    assert symbols == {x for p in short for x in p if x > 4} | {
        x for p, _ in outputs['long'] for x in p if x > 4}
    assert min(symbols) == N and max(symbols) == E
    assert len({x for x in symbols if MID < x < V}) >= 1
    print(f'{len(short)} short rows, {len(symbols)} large symbols, '
          f'{len(short)*len(LOW)} challenges, {active} active')
    print('Distinct outputs with their forced pairs:', {k: len(v) for k,v in outputs.items()})
    print('Long low projections:', sorted({proj(r) for r, _ in outputs['long']}))

    # Check every possible small-destination branch after an upper left action.
    for b in LOW:
        assert b[:3] in LOW
        if len(b) > 3 and b[3] == 4:
            assert b in {(0, 1, 2, 4), (0, 1, 3, 4)}
        if b and b[-1] == 4:
            assert (*b[:-1], N) in short
    print('Low truncations and terminal substitutions checked.')

    def step(f, g, long=False):
        assert f in short
        b = proj(g)
        r, pairs = recipe(f, b)
        assert audit(f, b, r, pairs) == ('long' if long else 'short')
        if not long:
            assert r in short
        return r, pairs

    rows = [None, START]
    for _ in range(9):
        rows.append(step(rows[-1], START)[0])
    j, r, g, q = rows[1:5]
    R = step(q, g)[0]
    K, M = step(R, j)[0], step(R, g)[0]
    H, _ = step(K, q)
    I, pairs = step(M, q, long=True)
    assert R == (3, 4, MID, E) and rows[8][4] == MID and len(rows[10]) <= 4
    assert delta(H) == 2 and H[2] == 4 and H[4] == MID
    assert delta(I) == 2 and I[2] == MID and (MID, E) in pairs
    X = step(r, g)[0]
    assert X[0] == 4 and 4 < X[1] < X[2] == r[3] < MID
    print('Ten rows, two abutting links, and the input order for (I,X) checked.')
    # Verify the two distinct obstructions in section 9 on sample parameters.
    for n in (4, 5, 30, 10000):
        d = n+2
        def F(t):
            return t if t < d else t+1
        a,b,c = (F(t) for t in (d-1, d, d+1))
        assert d-1 > n and c-b < b-a
        assert (a,b,c) == (d-1,d+1,d+2)
        assert b-1 >= n+1 and c-b >= b-(b-1)
    print('Checked the omitted-rank example at four cutoffs.')


if __name__ == '__main__':
    run()
