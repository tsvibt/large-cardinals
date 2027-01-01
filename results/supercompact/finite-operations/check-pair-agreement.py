# Provenance. Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/check-pair-agreement.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for supercompact-pair-agreement.md. Run with Python 3.10+.

No packages required. Each proper sample has exactly one row. The strategy
test uses only the recorded projections of those rows. The failure of the
global pair test is checked by backtracking, without using the parity proof.
"""
from itertools import combinations, product
from random import Random

N = 16
K = 3
VERTICES = tuple(range(N))
ALL = (1 << N) - 1
RNG = Random(20261226)


def parity_row(mask):
    """One row on a subset of the cycle with antipodal chords.

    Pick an absent vertex, fill the chord bits and one cycle edge, then
    propagate the cycle bits to place the unique parity error there.
    Code the first two incident bits by one token in 0..3.
    """
    assert mask != ALL
    defect = RNG.choice([v for v in VERTICES if not (mask >> v) & 1])
    chord = [RNG.randrange(2) for _ in range(N // 2)]
    initial = incoming = RNG.randrange(2)
    row = {}
    for j in range(1, N + 1):
        v = (defect + j) % N
        other = chord[v % (N // 2)]
        outgoing = incoming ^ other ^ int(v == 0) ^ int(v == defect)
        if mask >> v & 1:
            row[v] = 2 * incoming + other
        incoming = outgoing
    assert incoming == initial
    return row


def projections():
    seen = {p: set() for d in range(K + 1) for p in combinations(VERTICES, d)}
    for mask in range(ALL):
        row = parity_row(mask)
        keys = sorted(row)
        for v in keys:
            nxt, opp = (v + 1) % N, (v + N // 2) % N
            b, c = divmod(row[v], 2)
            if nxt in row:
                assert (b ^ c ^ int(v == 0)) == row[nxt] // 2
            if opp in row:
                assert c == row[opp] % 2
        for d in range(K + 1):
            for p in combinations(keys, d):
                seen[p].add(tuple(row[v] for v in p))
    return seen


def count_global(seen):
    def visit(word):
        v = len(word)
        if v == N:
            return 1
        return sum(visit(word + (a,)) for (a,) in seen[v,]
                   if all((b, a) in seen[u, v] for u, b in enumerate(word)))
    return visit(())


def strategy(seen):
    """Prune positions until all erasures and one-point extensions work."""
    good = {p: set(values) for p, values in seen.items()}
    while True:
        changed = False
        for d in range(K, 0, -1):
            for p in combinations(VERTICES, d):
                for j in range(d):
                    q = p[:j] + p[j+1:]
                    proj = {a[:j] + a[j+1:] for a in good[p]}
                    before = len(good[q])
                    good[q].intersection_update(proj)
                    changed |= before != len(good[q])
        for d in range(1, K + 1):
            for p in combinations(VERTICES, d):
                for j in range(d):
                    q = p[:j] + p[j+1:]
                    keep = {a for a in good[p] if a[:j] + a[j+1:] in good[q]}
                    changed |= keep != good[p]
                    good[p] = keep
        if not changed:
            break
    assert () in good[()]
    for p, values in good.items():
        for j in range(len(p)):
            q = p[:j] + p[j+1:]
            assert {a[:j] + a[j+1:] for a in values} == good[q]
    return good


def check_guard():
    """All subsets of a guard g and four tags. Data vertices are appended.

    A data vertex answers itself unless the guard and all tags are present.
    In that case it names its parity token. This case has a proper data row.
    """
    g, tags = 4, set(range(4))
    allowed = {}
    for flag in (False, True):
        for mask in range(16):
            s = {v for v in tags if mask >> v & 1}
            f = {v: v for v in s}
            if flag:
                s.add(g)
                first_gap = next((v for v in range(4) if v not in s), 4)
                f[g] = first_gap - 1 if first_gap else g
                allowed.setdefault(f[g], set()).update(s)
                assert (f[g] == 3) == (tags <= s)
            assert set(f) == s and all(f[f[i]] == f[i] for i in s)
            if not (flag and tags <= s):
                assert f.get(g) != 3
    assert [a for a in allowed if tags <= allowed[a]] == [3]
    print("All 32 guard/tag patterns checked. Only the last tag can win.")


def check_star():
    # The center and three leaves have two private choices each. Use the
    # three triples through the center to witness a common center response.
    subsets = ((0, 1), (0, 2), (1, 2))
    for vals in product(range(2), repeat=3):
        assert any(set().union(*(set(s) for s, b in zip(subsets, vals) if b == a))
                   == {0, 1, 2} for a in range(2))
    # Shared choices. Each proper sample selects an owner with absent successor.
    covered = {v: set() for v in range(4)}
    for mask in range(1, 15, 2):
        s = {v for v in range(4) if mask >> v & 1}
        x = min(v for v in s if (v + 1) % 4 not in s)
        covered[x].update(s)
    assert all(len(s) < 4 for s in covered.values())
    print("Four-player star checked. Private threshold 3, shared threshold 4.")


def check_full_extension():
    """A deterministic 15-point example. All observed singles extend.

    Each demand is the closure of a possible pair under its targets.
    Assign it an unused sample by adding vertices as fixed points.
    """
    n = 15
    m = n - 1
    points = tuple(range(n))

    def color(v, a):
        return (a + int(a != v)) % m

    demands = set()
    for i, j in combinations(points, 2):
        for a, b in product(points, repeat=2):
            f = {i: a, j: b}
            if f.get(a, a) != a or f.get(b, b) != b:
                continue
            f[a], f[b] = a, b
            if len({color(x, y) for x, y in f.items()}) == len(f):
                demands.add(tuple(sorted(f.items())))
    rows = {}
    for demand in sorted(demands, key=lambda x: (-len(x), x)):
        f = dict(demand)
        colors = {color(x, y) for x, y in demand}
        extra = sum(1 << i for i in points if i not in f and i % m not in colors)
        base = sum(1 << x for x in f)
        added = 0
        while True:
            mask = base | added
            if mask not in rows and not (added & 1 and added >> m):
                rows[mask] = f | {a: a for a in points if added >> a & 1}
                break
            assert added != extra, "no unused extension"
            added = (added - extra) & extra

    support = {(i, j): set() for i in points for j in points if i != j}
    singles = {i: set() for i in points}
    for mask in range((1 << n) - 1):
        s = {v for v in points if mask >> v & 1}
        if mask in rows:
            f = rows[mask]
        else:
            f = {v: v for v in s}
            if 0 in s and m in s:
                t = next(v for v in range(m) if v in s and (v+1) % m not in s)
                f[m] = t
        assert set(f) == s and all(f[f[i]] == f[i] for i in s)
        assert len({color(x, y) for x, y in f.items()}) == len(s)
        for v in s:
            singles[v].add(f[v])
            for w in s - {v}:
                support[v, w].add((f[v], f[w]))
    for (v, w), pairs in support.items():
        assert {a for a, b in pairs} == singles[v]
        assert all(color(v, a) != color(w, b) for a, b in pairs)
    assert len(rows) == len(demands)
    print(f"Full extension: {n} points, {len(demands):,} demands, {(1<<n)-1:,} rows.")
    print(f"All {sum(map(len, singles.values()))} recorded arrows extend to every other input.")
    print(f"Pair supports require {n} distinct colors out of {m}.")


def check_ordered_paths():
    """Try every idempotent global map on up to 8 named points, using
    the pair projections of proper rows first to reduce the search."""
    def path(s):
        row = {}
        m = len(s)//2
        for i in range(m):
            left = s[0 if i == 0 else 2*i-1]
            right = s[2*m-1 if i == m-1 else 2*i+2]
            root = left if i == 0 else right
            row[left] = row[right] = root
        if len(s)%2:
            row[s[-1]] = s[-1]
        return row

    for m in range(3, 51):
        v = tuple(range(2*m))
        f = path(v)
        edges = [(0, 2)] + [(2*i-3, 2*i) for i in range(2, m)] + [(2*m-3, 2*m-1)]
        for i in range(1, m-1):
            t = [a for a in v if a not in edges[i]]
            r = path(t)
            errors = {a for a in t if f[a] != r[a]}
            assert errors <= set(edges[i-1] + edges[i+1])
    print("Deleting interior pairs checked on paths of 3 through 50 pairs.")
    for n in range(2, 9):
        v = tuple(range(n))
        pairs = list(combinations(v, 2))
        rows = [path(s) for size in range(2, n) for s in combinations(v, size)]
        for r in rows:
            assert all(r[r[i]] == r[i] for i in r)
        options = {(i, j): {(r[i], r[j]) for r in rows if i in r and j in r}
                   for i, j in pairs}
        def visit(word):
            i = len(word)
            if i == n:
                exact = [r for r in rows if all(word[x] == r[x] for x in r)]
                assert not all(any(x in r and y in r for r in exact) for x,y in pairs)
                return 1
            return sum(visit(word+(a,)) for a in v
                       if all((b, a) in options[j, i] for j, b in enumerate(word)))
        count = visit(())
        print(f"Ordered paths of size {n}: {count} pair solutions, 0 exact covers.")


if __name__ == "__main__":
    check_ordered_paths()
    check_full_extension()
    check_star()
    check_guard()
    records = projections()
    print(f"Data rows including empty sample: {ALL:,}")
    n_global = count_global(records)
    print("Global pair solutions:", n_global)
    assert n_global == 0
    good = strategy(records)
    for d in range(K + 1):
        before, after = (sum(len(a) for p, a in table.items() if len(p) == d)
                         for table in (records, good))
        print(f"Data positions of size {d}: {before:,} seen, {after:,} survive")
    print("All checks passed.")
