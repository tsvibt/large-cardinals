# Provenance. Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/check-supercompact-moving-points.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Audit finite parts of supercompact-moving-points.md with Python 3.
These checks concern the slot and score arguments, not the set-theoretic proof.
"""
from itertools import combinations, product
from random import Random


def omit(i, k):
    return k + (k >= i)


def check_slots(bound=14):
    cofaces = slides = 0
    for m in range(2, bound + 1):
        for i in range(m):
            for j in range(i, m):
                for k in range(m - 1):
                    assert omit(i, omit(j, k)) == omit(j + 1, omit(i, k))
                    cofaces += 1
        for degree in range(1, m):
            occ = set(combinations(range(m), degree))
            linked = {tuple(range(degree))}
            for row in sorted(occ):
                assert row in linked
                for i in row:
                    if i + 1 == m or i + 1 in row:
                        continue
                    shifted = tuple(a + (a == i) for a in row)
                    src = tuple(a - (a > i) for a in row)
                    assert i in src and min(src) <= i
                    assert tuple(omit(i, a) for a in src) == shifted
                    assert tuple(omit(i + 1, a) for a in src) == row
                    linked.add(shifted)
                    slides += 1
            assert linked == occ
    return cofaces, slides


def check_equations(bound=8):
    # Exhaustively solve the composition equations on points. Only the
    # normalized 0th map and the first value of the 1st map are fixed.
    prev = ((1,), (0,))
    tested = 0
    for m in range(3, bound + 1):
        # Each increasing injection is specified by its omitted position.
        choices = list(combinations(range(m), m - 1))
        row = [tuple(range(1, m))]
        for i in range(1, m):
            good = []
            for u in choices:
                tested += 1
                if i == 1 and u[0] != 0:
                    continue
                if all(row[j][prev[i - 1][k]] == u[prev[j][k]]
                       for j in range(i) for k in range(m - 2)):
                    good.append(u)
            # For i=1 the equations compare the tail. The first value
            # is fixed by normalization. Later positions are forced.
            assert good == [tuple(omit(i, k) for k in range(m - 1))]
            row.append(good[0])
        prev = row
    return tested


def local_scores(trials=180):
    # Work on the incoming moves of one receiver. Distinct tokens may have
    # the same start. Use partial point maps satisfying the endpoint tests.
    # Only point observations (2) and score hits are used in this audit.
    rng = Random(36102026)
    comparisons = rows_checked = 0
    for _ in range(trials):
        starts = [0, 1, 2, 3, 4] + [rng.randrange(5)]
        rng.shuffle(starts)
        moves = list(range(len(starts)))
        B, C = 7, 20
        act = [{a: a for a in range(p)} | {p: B} |
               {a: B + a - p for a in range(p+1, B) if rng.randrange(2)}
               for p in starts]
        copied = [{a: a for a in range(p)} | {p: C} |
                  {a: C + a - p for a in range(p+1, C) if rng.randrange(2)}
                  for p in starts]

        def hit(left, z):
            return copied[left].get(z) == C

        def lt(x, y):
            return hit(x, act[y].get(starts[x]))

        for x, y in product(moves, repeat=2):
            assert lt(x, y) == (starts[x] < starts[y])

        arity = 2
        rows = {(x, x) for x in moves}
        for x, y in product(moves, repeat=2):
            if rng.randrange(4) == 0:
                rows.update([(x, y), (y, x)])

        def project(row):
            return tuple(starts[x] for x in row)

        dom = set(map(project, rows))
        # A random disjunction of conjunctions of signed strict comparisons
        # on the current tuple, candidate, one earlier tuple and its score.
        rule = [[(rng.randrange(6), rng.randrange(6), bool(rng.randrange(2)))
                 for _ in range(rng.randint(1, 4))] for _ in range(3)]

        def run(v, less):
            return any(all(less(v[i], v[j]) == sign for i, j, sign in clause)
                       for clause in rule)

        expected = {}
        for a in sorted(dom, key=max):
            z0 = max(a)
            eligible = [a1 for a1 in dom if max(a1) < z0]
            scores = [z for z in set(starts) if z < z0
                      if any(run(a+(z,)+b+(expected[b],), int.__lt__)
                             for b in eligible)]
            expected[a] = min([z0]+scores)
        actual = {}
        for a in sorted(rows, key=lambda row: max(project(row))):
            z0 = max(project(a))
            low = [b for b in rows if max(project(b)) < z0]
            nominees = {z0}
            # Repeated lower rows are allowed. The first and third rows
            # are read only at their first coordinate.
            for z, b, y in product({c[0] for c in low}, low, {c[0] for c in low}):
                if hit(y, actual[b]):
                    comparisons += 1
                    if run(a+(z,)+b+(y,), lt):
                        nominees.add(starts[z])
            actual[a] = min(nominees)
            assert actual[a] == expected[project(a)]
            rows_checked += 1
    return rows_checked, comparisons


if __name__ == "__main__":
    print("coface coordinates and adjacent slides", check_slots())
    print("candidate omission maps checked", check_equations(14))
    print("scored rows and witness tests", local_scores())
