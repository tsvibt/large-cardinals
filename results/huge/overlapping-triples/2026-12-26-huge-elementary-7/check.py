# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-7/check.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Check a finite transport certificate by the reduction in generators.md.

Only the Python standard library is needed. Run python3 check.py p6.json.
The optional --diagram mode checks the algebra and reports the seed triples
without requiring the six specific marks. No exponent table is read here.
"""
from functools import cache
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("Run the checker with assertions enabled.")


def index(n, size):
    assert type(n) is int and 0 <= n < size, (n, size)
    return n


def freeze(x):
    return tuple(map(freeze, x)) if type(x) is list else x


class Layer:
    """A label is 0 or a nested tuple, except for raw labels 1,2,3 at stage 0."""
    def __init__(self, levels, records):
        self.i = i = len(levels)
        self.top = 1 << i
        self.levels = levels
        self.rows = [{k: freeze(v) for k, v in d.items()} for d in records]
        if i < 2:
            assert not self.rows
        if i == 0:
            self.j = 1
            self.gens = (0, 1, 2, 3)
        else:
            self.B = B = levels[i-1]
            self.j = self.I(B.K(B.top), B.j)
        for a in self.rows:
            for key in ('a', 't', 'j', 'q'):
                assert type(a[key]) is int
            assert 0 <= a['a'] < a['t'] < i
            assert a['t'] - 1 <= a['j'] < i
            assert type(a['top']) is bool
            q = self.rows[index(a['q'], len(self.rows))]
            assert not q['top']
            for key in ('a', 'b', 'q'):
                assert q[key] == a[key]
            assert len(a['images']) == len(levels[a['t']].rows)
        if i:
            self.gens = tuple(self.I(B.K(0), x) for x in B.gens) + (self.X(0),)
            self.gens += tuple(self.Y(f, 0) for f in range(len(self.rows)))

    @cache
    def d(self, x):
        if x == 0:
            return self.top + 1  # infinity
        if self.i == 0:
            return int(x == 2)
        if x[0] == 'J':
            return self.B.top + self.B.d(x[1])
        if x[0] == 'I':
            return self.B.d(x[2])
        if x[0] == 'X':
            return 0
        return 1 << self.rows[x[1]]['a']

    @cache
    def K(self, v):
        if v > self.top:
            return 0
        if self.i == 0:
            return (3, 2)[v]
        if v < self.B.top:
            return ('I', 0, self.B.K(v))
        return self.J(self.B.K(v-self.B.top))

    def J(self, p):
        return ('J', p) if p else 0

    @cache
    def I(self, c, x):
        if not x:
            return 0
        u = self.B.K(self.B.top)
        if x == u:
            return self.J(c)
        clipped = self.B.mul(u, x)
        return ('I', 0, clipped) if not c or clipped == x else ('I', c, x)

    def X(self, h):
        if h == self.B.j:
            return self.j
        if h == self.B.K(0):
            return self.K(0)
        return ('X', h)

    @cache
    def Y(self, f, p):
        # Every proper upper multiplier forgets the difference between
        # an actual row and its virtual row. Only the latter needs tags.
        B = self.B
        q = self.rows[f]['q']
        if p:
            f = q
        if p == B.K(B.top):
            p = 0
        if p in (B.j, B.K(0)):
            return self.I(B.K(B.top) if p == B.j else 0, B.decode(self.rows[f]['b']))
        return ('Y', f, p)

    def inc(self, k, x, stretch=False):
        for j in range(k, self.i):
            lower = self.levels[j]
            x = self.levels[j+1].I(lower.K(lower.top if stretch else 0), x)
        return x

    @cache
    def decode(self, spec):
        if type(spec) is int:
            return self.Y(index(spec, len(self.rows)), 0)
        if spec[0] == 'K':
            return self.K(1 << index(spec[1], self.i+1))
        if spec[0] == 'I':
            return self.I(self.B.K(0), self.B.decode(spec[1]))
        if spec[0] == 'E':
            k = index(spec[1], self.i)
            return self.inc(k, self.levels[k].decode(spec[2]), stretch=True)
        assert spec[0] == 'S'
        a = index(spec[1], self.i)
        return self.inc(a+1, self.levels[a+1].J(self.levels[a].j), stretch=True)

    @cache
    def rho(self, x):
        if not x:
            return 0
        B = self.B
        u = B.K(B.top)
        if x[0] == 'J':
            return 0 if B.d(x[1]) else u
        if x[0] == 'I':
            return x[2] if x[1] == B.K(0) else B.mul(u, x[2])
        if x[0] == 'X':
            return B.j if B.d(x[1]) else B.K(0)
        return B.mul(self.rho(self.J(x[2])), B.decode(self.rows[x[1]]['b']))

    @cache
    def project(self, k, x):
        return x if self.i == k else self.B.project(k, self.rho(x))

    @cache
    def prefix(self, f, x):
        a = self.rows[f]
        L = self.levels[a['j']]
        return L.mul(L.decode(a['m']), L.inc(a['t'] - 1, x))

    @cache
    def hom(self, f, x):
        if not x:
            return 0
        a = self.rows[f]
        j, t = a['j'], a['t']
        if x[0] == 'Y':
            z = self.hom(f, self.levels[t].J(x[2]))
            return self.mul(z, self.decode(a['images'][x[1]]))
        D = self.levels[j+1]
        def h(v):
            return self.prefix(f, v)
        if x[0] == 'J':
            w = D.J(h(x[1]))
        elif x[0] == 'I':
            w = D.I(h(x[1]), h(x[2]))
        else:
            assert x[0] == 'X'
            w = D.X(h(x[1]))
        if a['top']:
            return self.inc(j+1, w, stretch=True)
        return self.inc(j+1, D.mul(D.K(D.top), w))

    @cache
    def compose(self, a, b):
        while a and b:
            a, b = self.mul(a, b), a
        return a or b

    @cache
    def mul(self, x, y):
        if not x or not y:
            return y
        if self.i == 0:
            return ((0, 2, 0, 2), (0, 3, 0, 3), (0, 0, 0, 0))[x-1][y]
        B = self.B
        if x[0] == 'J':
            p = x[1]
            if y[0] == 'J':
                return self.J(B.mul(p, y[1]))
            if y[0] == 'I':
                return self.I(B.mul(p, y[1]), y[2])
            if y[0] == 'X':
                return self.X(B.compose(p, y[1]))
            return self.Y(y[1], B.compose(p, y[2]))
        if x[0] == 'I':
            return self.I(x[1], B.mul(x[2], self.rho(y)))
        if x[0] == 'X':
            return self.J(B.mul(x[1], self.rho(y)))
        f = x[1]
        return self.mul(self.J(x[2]), self.hom(f, self.project(self.rows[f]['t'], y)))

    def check_family(self, f):
        a = self.rows[f]
        t, j = a['t'], a['j']
        C, L = self.levels[t], self.levels[j]
        B = self.B
        b, m = B.decode(a['b']), L.decode(a['m'])
        r, q = self.Y(f, 0), self.Y(a['q'], 0)
        d = 1 << a['a']
        u = B.K(B.top)
        assert self.d(r) == self.d(q) == B.d(b) == L.d(m) == d < C.top
        assert self.rho(r) == self.rho(q) == b
        assert self.mul(self.J(u), r) == self.mul(self.J(u), q) == q
        assert self.mul(self.J(B.j), r) == self.I(u, b)
        assert self.mul(self.J(B.K(0)), r) == self.I(0, b)

        # A row of the earlier table preserves designated cuts. Its action
        # is strictly increasing through every visible point, so checking
        # the highest input suffices to guarantee the prefix is an embedding
        # on levels. Its critical level was checked above.
        assert self.prefix(f, C.B.K(C.B.top)) == L.K(L.top)
        assert self.prefix(f, C.B.j) == L.j
        assert self.prefix(f, C.B.K(0)) == L.K(0)
        assert self.hom(f, C.K(C.top)) == (self.K(self.top) if a['top'] else 0)
        assert self.hom(f, C.j) == (self.j if a['top'] else self.K(0))
        first = self.d(self.mul(r, r))
        assert C.top <= first <= self.top
        assert self.hom(f, C.K(d)) == self.K(first)

        for g, code in enumerate(a['images']):
            y = self.decode(code)
            w = C.Y(g, 0)
            assert self.d(y) < L.top
            assert self.d(y) == L.d(self.prefix(f, C.B.K(C.d(w))))
            assert self.project(j, y) == self.prefix(f, C.B.decode(C.rows[g]['b']))
            for p in (C.B.K(C.B.top), C.B.j, C.B.K(0)):
                left = self.hom(f, C.mul(C.J(p), w))
                right = self.mul(self.hom(f, C.J(p)), y)
                assert left == right, ('tag', self.i, f, g, p)
            for x in C.gens:
                left = self.mul(y, self.hom(f, x))
                right = self.hom(f, C.mul(w, x))
                assert left == right, ('transport', self.i, f, g, x)

        for x in B.gens:
            z = self.hom(f, B.project(t, x))
            assert self.rho(z) == B.mul(b, x), ('projection', self.i, f, x)
            assert self.mul(self.K(self.top), z) == self.mul(q, self.inc(B.i, x)), (
                'clipping', self.i, f, x)

    def triple(self, x):
        a = self.mul(x, x)
        return self.d(x), self.d(a), self.d(self.mul(x, a))


def count_labels(levels):
    """Total labels and labels fixed by the last cut, before taking closure."""
    n, w = 4, 2
    for D in levels[1:]:
        v = sum(f == a['q'] for f, a in enumerate(D.rows))
        g = len(D.rows) - v
        s = D.B.top
        n, w = (n + (w-1) + (n-1-w)*(s+1) + (n-2) + v*(n-3) + g,
                w + (w-1) + (n-1-w)*s + (w-1) + v*(w-1))
    return n, w


def verify(data, require_six=True):
    levels = []
    for i, records in enumerate(data['stages']):
        D = Layer(levels, records)
        levels.append(D)
        for f in range(len(records)):
            D.check_family(f)
        print('stage', i, 'families', len(records), 'test set', len(D.gens))
    T = levels[-1]
    seeds = [T.inc(1, levels[1].X(0))]
    for i, spec in data['seeds']:
        seeds.append(T.inc(i, levels[i].decode(freeze(spec))))
    triples = [T.triple(x) for x in seeds]
    print('Seeds', triples)
    print('Raw labels and last-cut fixed labels', count_labels(levels))
    if require_six:
        marks = (0, 1, 2, 4, 16, 65536)
        assert T.top == marks[-1]
        assert triples == list(zip(marks, marks[1:], marks[2:]))
        # Independently read all marked triples. For a span longer than two,
        # transport a shorter triple through the next crossing or its square.
        rows = {(x, y, z): w for (x, y, z), w in zip(triples, seeds)}
        for s in range(3, len(marks)):
            for i in range(len(marks)-s):
                a, d = marks[i], marks[i+s]
                for b in marks[i+1:i+s]:
                    if b == marks[i+s-1]:
                        p = marks[i+s-2]
                        c = rows[a, p, b]
                        x = rows[p, b, d]
                        w = T.mul(x, c)
                    else:
                        p = marks[i+s-1]
                        c = rows[a, b, p]
                        x = rows[b, p, d]
                        w = T.mul(T.mul(x, x), c)
                    assert T.triple(w) == (a, b, d)
                    rows[a, b, d] = w
        assert len(rows) == 20
        print('Verified all 20 triples on', marks)
        print('Last seed through input 17',
              [T.d(T.mul(seeds[-1], T.K(v))) for v in range(18)])
    return levels, seeds


if __name__ == '__main__':
    args = [x for x in sys.argv[1:] if x != '--diagram']
    path = Path(args[0]) if args else Path(__file__).with_name('p6.json')
    verify(json.loads(path.read_text()), require_six='--diagram' not in sys.argv)
