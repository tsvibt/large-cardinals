#!/usr/bin/env python3
"""Checks for four-first-moved.md (tables T_n<Phi> built from codes).

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the
direction of Tsvi Benson-Tilsen, on 2027-01-01. Not peer reviewed.

The program carries out the recursion of sections 3 and 5 of the note exactly
as it is written there, for random lists of steps.  For every table T_n<0>
it then tests, without using the construction:
  * the row law  y(xz) = (yx)(yz)  for all y and all x, z < d_y;
  * that the last row after each step answers its request;
  * that the old table is an initial part of the new one.
For random frames Phi it tests the row law in T_n<Phi> too, and that the
unit map is the identity below the constant that is to be moved.
These are checks of examples and not a proof.  Standard library only.
"""
import random
import sys
import time

sys.setrecursionlimit(60000)
LIMIT = 420          # a run stops before a table gets longer than this
DEPTH = 3000         # ... or when more calls than this are nested


class TooLong(Exception):
    pass


# A code is None (the empty code) or a Node holding
#     (k, (delta_a, ..., delta_last)).
# A morphism is a Node holding
#     ('z',) | ('k', k, (g_a, ...)) | ('j', g).
# Equal nodes are the same object, so that they can be compared at once.

class Node:
    __slots__ = ('val', 'ident')


NODES = {}


def node(*val):
    if val not in NODES:
        x = Node()
        x.val, x.ident = val, None
        NODES[val] = x
    return NODES[val]


ZERO = node('z')


def identity(code):
    if code is None:
        return ZERO
    if code.ident is None:
        k, delta = code.val
        code.ident = node('k', k, tuple(identity(d) for d in delta))
    return code.ident


class Build:
    def __init__(self):
        self.steps = []       # ('C',) | ('I', b) | ('M', a, b)
        self.K = [0]          # K[n] = number of constants before step n
        self.cstep = []       # cstep[a] = the step that adds constant a
        self.memo_t = {}
        self.depth = 0
        self.memo_m = {}

    def add(self, step):
        self.steps.append(step)
        if step[0] == 'C':
            self.cstep.append(len(self.steps) - 1)
            self.K.append(self.K[-1] + 1)
        else:
            self.K.append(self.K[-1])

    # Phi . n  and its unit, and the lift of a morphism
    def wrap(self, n, phi):
        a = self.steps[n][1]
        return phi[:a] + (node(n, phi[a:]),) + phi[a + 1:]

    def unit(self, n, phi):
        a = self.steps[n][1]
        ids = tuple(identity(c) for c in phi)
        return ids[:a] + (node('j', ids[a]),) + ids[a + 1:]

    def lift(self, n, mor):
        a = self.steps[n][1]
        return mor[:a] + (node('k', n, mor[a:]),) + mor[a + 1:]

    # the table: a tuple of rows, each row the tuple of its proper entries
    def table(self, n, phi):
        assert len(phi) == self.K[n]
        key = (n, phi)
        if key in self.memo_t:
            return self.memo_t[key]
        # nested tables: after DEPTH calls inside each other we give up
        self.depth += 1
        if self.depth > DEPTH:
            raise TooLong
        if n == 0:
            res = ()
        else:
            st = self.steps[n - 1]
            if st[0] == 'C':
                d = self.below_constant(n - 1, phi[:-1], phi[-1])
                res = d + (tuple(range(len(d))),)
            elif st[0] == 'I':
                t = self.table(n - 1, phi)
                res = t + (tuple(range(self.beta(n - 1, phi))),)
            else:
                w = self.wrap(n - 1, phi)
                t = self.table(n - 1, w)
                end = self.beta(n - 1, w)
                m = self.mu(n - 1, phi, w, self.unit(n - 1, phi))
                res = t[:end] + (tuple(m[:self.beta(n - 1, phi)]),)
        if len(res) > LIMIT:
            raise TooLong
        self.depth -= 1
        self.memo_t[key] = res
        return res

    def below_constant(self, n, phi, code):
        if code is None:
            return self.table(n, phi)
        k, delta = code.val
        return self.table(k, phi + delta)

    def beta(self, n, phi):
        zero = (None,) * self.K[n]
        m = self.mu(n, zero, phi, (ZERO,) * len(phi))
        return m[self.steps[n][-1]]

    # the map induced by a morphism of frames, as a tuple of values
    def mu(self, n, phi, psi, mor):
        key = (n, phi, psi, mor)
        if key in self.memo_m:
            return self.memo_m[key]
        if n == 0:
            res = ()
        else:
            st = self.steps[n - 1]
            if st[0] == 'C':
                d = self.kappa(n - 1, phi[:-1], psi[:-1], mor[:-1],
                               phi[-1], psi[-1], mor[-1])
                res = d + (len(self.table(n, psi)) - 1,)
            elif st[0] == 'I':
                res = (self.mu(n - 1, phi, psi, mor)
                       + (len(self.table(n, psi)) - 1,))
            else:
                w, v = self.wrap(n - 1, phi), self.wrap(n - 1, psi)
                m = self.mu(n - 1, w, v, self.lift(n - 1, mor))
                res = (m[:self.beta(n - 1, w)]
                       + (len(self.table(n, psi)) - 1,))
        self.memo_m[key] = res
        return res

    def kappa(self, n, phi, psi, mor, c, c2, f):
        if f.val[0] == 'z':
            return self.mu(n, phi, psi, mor)
        if f.val[0] == 'k':
            return self.mu(f.val[1], phi + c.val[1], psi + c2.val[1],
                           mor + f.val[2])
        return self.kappa(n, phi, psi, mor, c, c2.val[1][0], f.val[1])


def first_out(row):
    c = 0
    for v in row:
        if v != c:
            break
        c += 1
    return c


def law_holds(t):
    cs = [first_out(r) for r in t]

    def mul(y, x):
        r = t[y]
        return r[x] if x < len(r) else (y if x == len(r) else cs[y])
    for y, r in enumerate(t):
        d = len(r)
        if d == y:
            continue            # inactive: the law is trivial
        assert all(r[i] < r[i + 1] for i in range(d - 1)) and r[-1] < y
        for x in range(d):
            for z in range(d):
                if mul(y, mul(x, z)) != mul(r[x], r[z]):
                    return False
    return True


def random_code(b, rng, a, n, depth):
    ks = [k for k in range(n) if b.steps[k][0] == 'M' and b.steps[k][1] == a]
    if not ks or depth == 0 or rng.random() < 0.4:
        return None
    k = rng.choice(ks)
    return node(k, tuple(random_code(b, rng, j, n, depth - 1)
                         for j in range(a, b.K[k])))


def run(rng, constants, late, maxsteps, stats):
    b = Build()
    for _ in range(constants):
        b.add(('C',))
    old = b.table(len(b.steps), (None,) * b.K[-1])
    for _ in range(maxsteps):
        n = len(b.steps)
        zero = (None,) * b.K[n]
        pos = [len(b.table(s, (None,) * b.K[s])) for s in b.cstep]
        r = rng.random()
        if late and r < 0.25:
            b.add(('C',))
        elif r < 0.35:
            b.add(('I', rng.randrange(1, len(old))))
        else:
            a = rng.randrange(b.K[n])
            cand = range(pos[a] + 1, len(old))
            if not cand:
                continue
            b.add(('M', a, rng.choice(cand) if rng.random() < .5
                   else min(len(old) - 1, pos[a] + 1 + rng.randrange(4))))
        st = b.steps[-1]
        try:
            new = b.table(n + 1, (None,) * b.K[n + 1])
        except TooLong:
            stats['stopped'] += 1
            break
        assert new[:len(old)] == old, 'initial part'
        assert law_holds(new), 'row law'
        last = new[-1]
        if st[0] == 'M':
            p = pos[st[1]]
            assert len(last) == st[2] and last[:p] == tuple(range(p))
            assert last[p] == len(old) > st[2]
            stats['M'][st[1]] = stats['M'].get(st[1], 0) + 1
        elif st[0] == 'I':
            assert last == tuple(range(st[1]))
        stats['steps'] += 1
        stats['longest'] = max(stats['longest'], len(new))
        # a random frame
        phi = tuple(random_code(b, rng, a, n + 1, 2) for a in range(b.K[n + 1]))
        if st[0] == 'M':
            try:
                t = b.table(n + 1, phi)
                assert law_holds(t), 'row law in a frame'
                u = b.mu(n, phi, b.wrap(n, phi), b.unit(n, phi))
                e = len(b.below_constant(b.cstep[st[1]], phi[:st[1]],
                                         phi[st[1]]))
                assert u[:e] == tuple(range(e))
                assert u[e] == len(b.table(n, phi))
                stats['frames'] += any(c is not None for c in phi)
            except TooLong:
                b.depth = 0
        old = new


def main():
    start = time.time()
    rng = random.Random(20270101)
    for constants, late, runs in [(2, False, 40),
                                  (3, False, 60), (4, False, 120),
                                  (5, False, 80), (6, False, 50),
                                  (2, True, 120), (3, True, 60)]:
        stats = {'steps': 0, 'M': {}, 'longest': 0, 'frames': 0, 'stopped': 0}
        for _ in range(runs):
            run(rng, constants, late, 9, stats)
        print('constants', constants, '(more added later)' if late else '',
              stats, flush=True)
    # the first tables that answer every request (a,b), a < 4, in order
    b = Build()
    for _ in range(4):
        b.add(('C',))
    sizes = []
    try:
        for bb in range(1, 8):
            for a in range(0, min(4, bb)):
                b.add(('M', a, bb))
                sizes.append(((a, bb), len(b.table(len(b.steps), (None,) * 4))))
    except TooLong:
        pass
    print('four constants, requests in order, table lengths:', sizes)
    print('all checks passed; seconds:', round(time.time() - start))


if __name__ == '__main__':
    main()
