# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/first_matches.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Check finite instances of First matches (Python 3.10+, standard library).

Columns are bitsets in increasing vertex order. Vertex 0 is an actual point.
The extra symbol -1 means a missing position. It only points to itself.
Run without -O so the assertions are active. The final two checks implement
the relaxed rule of Section 9, where missing full products are skipped.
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
        return tuple(v for seq in (p, d, r)
                     for v in (next(seq, -1), next(seq, -1)))

    def expand(self, S):
        return set(S) | {r for x, y in product(S, repeat=2)
                         for r in self.look(x, y) if r >= 0}

    def patterns(self, S, Z):
        """All full-product target columns (traces on Z), before matching."""
        pos = sorted(z for z in Z if self.C[z].bit_length() <= max(S))
        leaves = [tuple(pos)] + [(x,)*len(pos) for x in S]
        readings = set(leaves)
        for u, v in product(leaves, repeat=2):
            vals = [self.look(x, y) for x, y in zip(u, v)]
            for entry in zip(*vals):
                readings.add(entry)
        tests = set()
        for u, v in product(readings, repeat=2):
            tests.add(mask(z for z, x, y in zip(pos, u, v) if self.edge(x, y)))
        return {test & mask(z for z in pos if self.C[z].bit_length() <= a)
                for a in S for test in tests}


class Run(Table):
    def __init__(self, C, h, stages, relaxed=False):
        self.relaxed = relaxed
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
        # On the main rule missing products raise KeyError.
        return {self.columns[c] for c in self.patterns(S, self.Z)
                if not self.relaxed or c in self.columns}

    def row_match(self, b, p, H):
        hmask = mask(H)
        sig = mask(z for z in H if self.C[z].bit_length() <= b
                   and self.edge(p, z))
        return next((y for y in self.Y if self.C[y] & hmask == sig), None)

    def run(self):
        X = self.X
        live = {b for b in X[-1] if b > self.h}
        for i in reversed(range(len(X)-1)):
            up = live
            live = set()
            for b in X[i] & up:
                threshold = max(self.outputs(frozenset(t for t in X[i] if t < b)))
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
    print('Ordinary threshold:', max(good.outputs(frozenset({0, h}))))
    print('Row matches:', good.row_match(b, p, {b}), good.row_match(b, p, Q))
    # Swap with a column which still contains b but disagrees on Q.
    j = next(j for j in range(idx+1, len(C)) if C[j] >> b & 1
             and ((answer ^ C[j]) & mask(Q)))
    C[idx], C[j] = C[j], C[idx]
    bad = Run(C, h, X)
    assert not bad.run()
    print('Swapped positions:', idx, j, 'first disagreement:',
          min(bits((answer ^ C[idx]) & mask(Q))))
    print('Row matches after swap:', bad.row_match(b, p, {b}),
          bad.row_match(b, p, bad.outputs(frozenset(X0))))
    print('Height one: passed before swap, failed afterwards.')

def relaxed_example(n=2, gap=5):
    """An actual finite instance of the relaxed rule, using Section 9's blocks."""
    h = 16
    b = h + 2*gap*(2**n)
    C = [initial(v) if v%2 == 0 else 1 << (v-1) for v in range(b+10)]
    V = set(range(len(C)))
    table = Table(C)
    columns = {c:y for y,c in enumerate(C)}
    stages = [{0,h,b}]
    active = {b}
    for i in range(n-1):
        X = stages[-1]
        need = table.patterns(X, V)
        assert need - columns.keys()
        children = {x - 2*gap*(2**(n-i-1)) for x in active}
        new = X | children | {x+1 for x in active} | {columns[c] for c in need if c in columns}
        new |= set(range(1+max(max(z for z in new if z<h),1+max(z for z in X if z<h))))
        stages.append(new)
        active |= children
    stages.append(V)
    run = Run(C,h,stages,relaxed=True)
    print('Relaxed:', n,'stage sizes',list(map(len,stages)), 'root:', b, 'survivors:', run.run())
    assert b in run.run()


if __name__ == '__main__':
    construct()
    relaxed_example()
    relaxed_example(3,6)
