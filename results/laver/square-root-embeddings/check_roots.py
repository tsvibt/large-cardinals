#!/usr/bin/env python3
"""Small checks for README.md in this folder (root embeddings of Laver tables).

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the
direction of Tsvi Benson-Tilsen, 2027-01-01. Not peer reviewed.
Revised the same day after two readings: part 4 looks roots up instead of
searching for them, part 5 tries every order of the elements, part 6 is new.

Standard library only. It checks finite cases and proves nothing beyond them.
What it printed, and how long it ran, is recorded in README.md, section 8.
"""
import sys
import time
from itertools import permutations

TOP = int(sys.argv[1]) if len(sys.argv) > 1 else 10
T0 = time.time()


def table(n):
    """Rows of A_n on 1..2^n; row a is stored for one period only."""
    size = 2 ** n
    row = [None] * (size + 1)
    row[size] = list(range(1, size + 1))
    for a in range(size - 1, 0, -1):
        r = [a + 1]
        while r[-1] != size:
            s = row[r[-1]]
            r.append(s[a % len(s)])
        row[a] = r
    return row


class Table:
    def __init__(self, n):
        self.n, self.size, self.row = n, 2 ** n, table(n)

    def op(self, a, b):
        r = self.row[a]
        return r[(b - 1) % len(r)]

    def o(self, a):
        return len(self.row[a]).bit_length() - 1


def val(x):
    """2-adic valuation; on 1..2^n it is the level."""
    return (x & -x).bit_length() - 1


A = [Table(n) for n in range(TOP + 1)]

# 1. The law itself, for small tables.
for n in range(6):
    t, r = A[n], range(1, 2 ** n + 1)
    assert all(t.op(a, t.op(b, c)) == t.op(t.op(a, b), t.op(a, c))
               for a in r for b in r for c in r)
print("left distributivity: all triples, n <= 5")

# 2. Lemma 2: a homomorphism A_m -> A_n is determined by the image d+1 of 1.
#    Build the only candidate and test the law on all pairs.
for m in range(5):
    for n in range(7):
        s, t = A[m], A[n]
        for d in range(1, t.size + 1):
            f = [None, t.op(d, 1)]
            for x in range(2, s.size + 1):
                f.append(t.op(f[-1], f[1]))
            hom = all(f[s.op(x, y)] == t.op(f[x], f[y])
                      for x in range(1, s.size + 1) for y in range(1, s.size + 1))
            inj = len(set(f[1:])) == s.size
            assert hom == (t.o(d) <= m)
            assert (hom and inj) == (t.o(d) == m)
            if hom:
                assert all(f[x] == t.op(d, x) for x in range(1, s.size + 1))
print("homomorphisms and embeddings are exactly the rows: m <= 4, n <= 6")

# 3. Theorem A: least n for "image of 1 is a square" and "all images are squares".
print("log2 of the period of row 1, n = 0..%d:" % TOP, [t.o(1) for t in A])
for m in range(5):
    first = {}
    for t in A:
        squares = {t.op(r, r) for r in range(1, t.size + 1)}
        for d in range(1, t.size + 1):
            if t.o(d) == m:
                if t.row[d][0] in squares:
                    first.setdefault("one", t.n)
                if all(y in squares for y in t.row[d]):
                    first.setdefault("all", t.n)
        if t.o(1) == m:
            first.setdefault("row 1", t.n)
    print("m =", m, "least n (image of 1 a square / all squares / row 1 has period 2^m):",
          first.get("one"), first.get("all"), first.get("row 1"))


# 4. Theorem B: least n and d for the full statement (i) to (iv).
def good_root(t, e, m, x, r):
    size = 2 ** m
    return (t.op(r, r) == e[x]
            and set(e[1:]) <= set(t.row[r])
            and all(t.op(r, e[b]) == t.op(e[x], e[b]) for b in range(1, size + 1))
            and val(r) < val(e[x])
            and all(val(e[y]) < val(r) for y in range(1, size + 1) if val(y) < val(x)))


for m in range(4):
    found = None
    for t in A:
        if t.n < m:
            continue
        roots_of = {}
        for r in range(1, t.size + 1):
            roots_of.setdefault(t.op(r, r), []).append(r)
        for d in range(1, t.size + 1):
            if t.o(d) != m:
                continue
            e = [None] + t.row[d]
            roots = []
            for x in range(1, 2 ** m):
                r = next((r for r in roots_of.get(e[x], []) if good_root(t, e, m, x, r)), None)
                if r is None:
                    break
                roots.append(r)
            else:
                found = (t.n, d, e[1:], roots)
                break
        if found:
            break
    print("m =", m, "root embedding: least n, row d, images, roots of images:",
          found if found else "none with n <= %d" % TOP)

# 5. The construction in the proof of Theorem B, for every order of the elements
#    below 2^m, each time with the least possible N, for as long as tables last.
for m in range(1, 3):
    for order in permutations(range(1, 2 ** m)):
        e, k, done = list(range(1, 2 ** m + 1)), m, []
        for x in order:
            y = e[x - 1]
            n = next((n for n in range(k, TOP + 1) if A[n].o(y) == k), None)
            if n is None:
                break
            e, k = [A[n].op(y, z) for z in e], n
            done.append(n)
        print("m =", m, "order", order, "tables used after m:", done,
              "finished" if len(done) == len(order) else "stopped: needs n > %d" % TOP)


# 6. Theorem E: u_0 = 1, u_{i+1} = 1 * u_i, and a * u_i = u_{i+1} for words a of
#    depth at most i; then the bound on the period of row 2 from its proof.
def words(depth):
    """Values in t of all words in 1 of depth at most `depth`."""
    vals = {1 % t.size or t.size}
    for _ in range(depth):
        vals |= {t.op(a, b) for a in vals for b in vals}
    return vals


for t in A:
    u = [1 % t.size or t.size]
    for i in range(4):
        u.append(t.op(1, u[-1]))
    for i in range(4):
        assert all(t.op(a, u[i]) == u[i + 1] for a in words(i))
    if t.n == 5:
        print("u_0, ..., u_4 in A_5:", u)
        assert u[3] != t.size
print("a * u_i = u_(i+1) for words a of depth <= i, i <= 3, n <= %d" % TOP)
equal = []
for t in A[2:]:
    k = max(k for k in range(t.n) if A[k].o(1) == t.o(1) - 1)
    assert t.o(1) <= k and t.o(2) <= k
    if t.o(2) == k:
        equal.append(t.n)
print("o_n(2) <= k for 2 <= n <= %d, with equality for n =" % TOP, equal)
print("seconds: %.1f" % (time.time() - T0))
