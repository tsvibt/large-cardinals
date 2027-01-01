# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/mitchell_matches.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Small-rule variant in the Mitchell-order research note, Section 7.

Python 3.10 or later, standard library only. Run with assertions enabled.
Columns are bitsets in increasing vertex order, including the real point 0.
-1 denotes the missing output, which only points to itself.
An invalid instance fails an assertion or raises KeyError for a missing
product. The examples below use the *full* existence requirement.
"""
from itertools import product
from functools import lru_cache

def bits(m):
    while m:
        r = m & -m
        yield r.bit_length() - 1
        m ^= r

def mask(S):
    return sum(1 << t for t in S)

def initial(a):
    return (1 << a) - 1

class Table:
    def __init__(self, C):
        assert all(0 <= c < 1 << v for v, c in enumerate(C))
        self.C = tuple(C)

    def edge(self, x, y):
        if x < 0 or y < 0:
            return x == y
        return bool((self.C[y] >> x) & 1)

    @lru_cache(maxsize=100000)
    def look(self, x, y):
        C = self.C
        p = (t for t in bits(C[y]) if self.edge(x, t))
        d = bits(C[x] ^ C[y])
        r = bits(C[y] & ~initial(x))
        return (next(p, -1), next(p, -1), next(d, -1), next(d, -1), next(r, -1))

    def expand(self, S):
        return set(S) | {r for x, y in product(S, repeat=2)
                         for r in self.look(x, y) if r >= 0}

    def patterns(self, S, Z):
        """All full-product target columns (traces on Z), before matching."""
        pos = sorted(z for z in Z if self.C[z].bit_length() <= max(S))
        readings = {tuple(pos), (-1,)*len(pos)}
        # Constants from L(S), including the first tail positions.
        for t in self.expand(S):
            readings.add((t,)*len(pos))
        # The two members, first difference, and paths in both directions.
        for slot in range(2):
            readings.add(tuple(self.look(z, 0)[slot+2] for z in pos))
        for t in S:
            readings.add(tuple(self.look(z, t)[2] for z in pos))
            for slot in range(2):
                readings.add(tuple(self.look(t, z)[slot] for z in pos))
                readings.add(tuple(self.look(z, t)[slot] for z in pos))
        tests = set()
        for u, v in product(readings, repeat=2):
            tests.add(mask(z for z, x, y in zip(pos, u, v) if self.edge(x, y)))
        return {test & mask(z for z in pos if self.C[z].bit_length() <= a)
                for a in S for test in tests}


class Run(Table):
    def __init__(self, C, h, stages):
        super().__init__(C)
        self.h, self.X = h, stages
        assert len(stages) >= 2 and 0 < h and {0, h} <= stages[0]
        assert all(X <= Y for X, Y in zip(stages, stages[1:]))
        assert stages[-1] <= set(range(len(C)))
        prev = 0
        for X in stages:
            low = {a for a in X if a < h}
            assert low == set(range(len(low))) and len(low) > prev
            prev = len(low)
        self.Y = sorted(self.expand(stages[-1]))
        self.Z = self.expand(self.Y)
        zmask = mask(self.Z)
        self.columns = {C[y] & zmask: y for y in self.Y}
        assert len(self.columns) == len(self.Y)
        for X, Xnew in zip(stages, stages[1:]):
            assert self.outputs(frozenset(X)) <= Xnew  # totality and timing
            assert self.expand(X) <= self.outputs(frozenset(X))  # consequence

    @lru_cache(maxsize=400)
    def outputs(self, S):
        return {self.columns[c] for c in self.patterns(S, self.Z)}

    def row_match(self, b, p, H):
        hmask = mask(H)
        sig = mask(z for z in H if self.C[z].bit_length() <= b
                   and self.edge(p, z))
        return next((y for y in self.Y if self.C[y] & hmask == sig), None)

    def ceiling(self, c):
        # The column [bottom,bottom]_c^Z.
        return self.columns[mask(z for z in self.Z if self.C[z].bit_length() <= c)]

    def run(self):
        X = self.X
        live = {b for b in X[-1] if b > self.h}
        for i in reversed(range(len(X)-1)):
            up = live
            live = set()
            for b in X[i] & up:
                threshold = self.ceiling(max(t for t in X[i] if t < b))
                for p in up:
                    if not threshold < p < b:
                        continue
                    first = self.row_match(b, p, {b})
                    if not first or first not in X[i+1]:
                        continue
                    H = self.outputs(frozenset(X[i] | {x for x in X[-2] if x < p}))
                    if first == self.row_match(b, p, H):
                        live.add(b)
                        break
        return live


def construct():
    C = [0, 1, 3, 2] + list(range(4, 16)) + [initial(16), 1 << 16]
    h, p, b = 2, 16, 17
    X0 = {0, h, b}
    while True:
        need = Table(C).patterns(X0, range(len(C)))
        add = sorted(c for c in need - set(C) if c.bit_length() <= b)
        if not add:
            break
        C.extend(add)
    # At this point these are the supported vertices W_b. Put the exact
    # answer to row p ahead of all other columns containing b.
    answer = mask(z for z, c in enumerate(C) if c >> p & 1)
    idx = len(C)
    C.append(answer)
    C.extend(sorted(need - set(C)))
    X = [X0, set(range(len(C)))]
    good = Run(C, h, X)
    Q = good.outputs(frozenset(X0))
    assert good.run() == {b}
    print('Vertices:', len(C), 'supported:', idx, 'full outputs:', len(Q))
    print('Ceiling:', good.ceiling(h))
    print('Row matches:', good.row_match(b, p, {b}), good.row_match(b, p, Q))
    # Swap with a column which still contains b but disagrees on Q.
    j = next(j for j in range(idx+1, len(C)) if C[j] >> b & 1
             and ((answer ^ C[j]) & mask(Q)))
    C[idx], C[j] = C[j], C[idx]
    bad = Run(C, h, X)
    assert not bad.run()
    print('Swapped positions:', idx, j, 'first disagreement:',
          min(bits((answer ^ C[idx]) & mask(Q))))
    Q2 = bad.outputs(frozenset(X0))
    assert Q == Q2
    print('Row matches after swap:', bad.row_match(b, p, {b}), bad.row_match(b, p, Q2))
    print('Number of tested positions unchanged:', len(Q2))
    print('Height one: passed before swap, failed afterwards.')

if __name__ == "__main__":
    construct()
