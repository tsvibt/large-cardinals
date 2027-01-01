# Provenance. Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/check-replay-restrictions.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Check the finite rounds of replay-and-restrictions.md and a one-cell example.

Python 3.10+. Rows are sparse dictionaries. Unlisted values mean zero.
These examples test the finite definitions, not the consistency proofs.
"""
from dataclasses import dataclass, field
from itertools import product
from copy import deepcopy


@dataclass
class Table:
    size: int
    rows: dict = field(default_factory=lambda: {1: {0: 1}})
    K: dict = field(default_factory=dict)
    S: dict = field(default_factory=dict)

    def val(self, f, x):
        return self.rows.get(f, {}).get(x, 0)

    def valid(self):
        assert self.size >= 2 and not self.rows.get(0) and self.rows[1] == {0: 1}
        for f, row in self.rows.items():
            assert 0 <= f < self.size
            assert all(0 <= x < f and 0 < y <= f for x, y in row.items())
        for col in (self.K, self.S):
            assert all(0 <= x < self.size and 0 <= y < self.size for x, y in col.items())

    def first_failure(self, u, v):
        return min((x for x, y in self.rows.get(u, {}).items()
                    if self.val(v, x) != y), default=None)


@dataclass
class Witness:
    A: Table
    B: Table
    k: int
    L: int
    s: int


class MissingRestriction(ValueError):
    pass


def check(w, rounds, closed):
    A, B, k, L, s = w.A, w.B, w.k, w.L, w.s
    A.valid()
    B.valid()
    assert rounds >= 1 and 1 < k < A.size <= B.size and 0 <= L < A.size
    assert 0 <= s < B.size
    move = lambda x: B.val(s, x)
    r = B.val(move(L), k)
    assert k < move(k) and r < move(k)
    marks = {0, 1, k, L, s, move(L), move(k), r}
    tested = 0
    for _ in range(rounds):
        old = sorted(x for x in marks if x < A.size)
        target = sorted(marks)
        new = marks.copy()

        def record(x):
            new.add(x)
            return x

        def read(table, f, x):
            return record(table.val(f, x))

        for table, labels in ((A, old), (B, target)):
            for u in labels:
                assert u + 1 < table.size
                new.update((u + 1, table.K.get(u, 0), table.S.get(u, 0)))
                for v in labels:
                    read(table, u, v)
                    if u != v:
                        assert table.rows.get(u, {}) != table.rows.get(v, {})
                    key = table.first_failure(u, v)
                    if key is not None:
                        new.add(key)
            for b, a, t, x in product(labels, repeat=4):
                expected = a if a < b and t < b and x < t else 0
                assert read(table, read(table, read(table, table.K.get(b, 0), a), t), x) == expected
                expected = read(table, read(table, a, x), read(table, t, x)) if max(a, t, x) < b else 0
                assert read(table, read(table, read(table, table.S.get(b, 0), a), t), x) == expected
                tested += 2

        assert all(move(x) < move(y) for x, y in zip(old, old[1:]))
        for x in target:
            if x >= A.size:
                assert move(x) == 0
        for x in old:
            if x < k:
                assert move(x) == x
            assert A.val(L, x) < k and (x < k or A.val(L, x) == 0)
            for left, right in ((A.K, B.K), (A.S, B.S)):
                assert read(B, s, left.get(x, 0)) == record(right.get(move(x), 0))
            for f in old:
                assert read(B, s, read(A, f, x)) == read(B, move(f), move(x))
        for f, x in product(target, repeat=2):
            expected = A.val(f, x) if max(f, x) < A.size else 0
            assert read(B, read(B, r, f), x) == expected

        if closed:
            for f in old:
                z = B.val(r, f)
                if z not in marks:
                    continue
                for g in target:
                    if B.first_failure(g, z) is None:
                        h = next((h for h in range(A.size) if B.val(r, h) == g), None)
                        if h is None:
                            raise MissingRestriction(f"row {g} is a restriction of r[{f}] = {z}, with no replay preimage")
                        new.add(h)
        marks = new
    return tested, len(marks)


def build_columns(table, labels, cutoffs, start):
    """Tabulate just the triples queried at this round. Allocate new boundary names."""
    cursor = start

    def name(row):
        nonlocal cursor
        row = {x: y for x, y in row.items() if y}
        if not row:
            return 0
        z = cursor
        cursor += 1
        assert z not in table.rows and z < table.size
        assert all(x < z and y <= z for x, y in row.items())
        table.rows[z] = row
        return z

    for b in cutoffs:
        inputs = sorted(x for x in labels if x < b)
        table.K[b] = name({a: name({t: name({x: a for x in inputs if x < t})
                                    for t in inputs}) for a in inputs})
        table.S[b] = name({f: name({g: name({x: table.val(table.val(f, x), table.val(g, x))
                                             for x in inputs}) for g in inputs}) for f in inputs})
    return cursor


def one_round():
    A, B = Table(32), Table(1500)
    k, L, r, sk, sL, s = 3, 4, 100, 200, 201, 1000
    old = [0, 1, k, L]
    target = old + [r, sk, sL, s]
    A.rows.update({k: {0: k}, L: {1: 1, 2: 1}})
    B.rows.update({
        3: {2: 2}, 4: {1: 1, 2: 1}, 5: {0: k},
        r: {1: 1, k: 5, L: 4}, sk: {0: sk},
        sL: {1: 1, 2: 1, k: r}, s: {1: 1, 2: 2, k: sk, L: sL},
    })
    build_columns(A, old, old, 6)
    assert build_columns(B, target, [sk, sL], 202) < s
    for x in old:
        for left, right in ((A.K, B.K), (A.S, B.S)):
            if left[x]:
                B.rows[s][left[x]] = right[B.val(s, x)]
    build_columns(B, target, [0, 1, k, L, r, s], s+1)
    return Witness(A, B, k, L, s)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that checks are active")
    positive = one_round()
    negative = deepcopy(positive)
    negative.B.rows[3][2] = 1
    for label, witness, closed in (("original", positive, False), ("original", positive, True),
                                   ("changed", negative, False), ("changed", negative, True)):
        try:
            tests, count = check(witness, 1, closed)
        except MissingRestriction as exc:
            assert witness is negative and closed
            print(label, "closed", "FAIL as expected:", exc)
        else:
            assert witness is positive or not closed
            print(label, "closed" if closed else "plain", "PASS", tests,
                  "column equations,", count, "marks after round one")
