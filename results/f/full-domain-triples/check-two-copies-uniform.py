"""Small checks for two-copies-uniform-proof.md.

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the
direction of Tsvi Benson-Tilsen, 2027-01-01. Not peer reviewed. Standard library only.

What it tests:
  1. Lemmas 1.1, 1.2 and 2.1(a),(b) on small tables with exponent 3.
  2. The rank bound 6+2*depth and the cost bound 3*depth+1 of section 7 against
     a direct recursion on random formulas, and the ranks used in sections 8, 9.
  3. The arithmetic of (9.8) and (11.1). The cost written rho in the note is g here.
  4. The recursion clauses of (A4) with bounded witnesses, on small numbers.
It does not test labels, records or frames.
"""
import itertools
import random
import time

random.seed(1)
T0 = time.time()


def laver(n):
    """Classical Laver table on residues mod 2^n, with 0 as the identity."""
    N = 2 ** n
    t = [[0] * (N + 1) for _ in range(N + 1)]
    for y in range(1, N + 1):
        t[N][y] = y
    for x in range(N - 1, 0, -1):
        t[x][1] = x + 1
        for y in range(2, N + 1):
            t[x][y] = t[t[x][y - 1]][x + 1]
    return {(x % N, y % N): t[x][y] % N
            for x in range(1, N + 1) for y in range(1, N + 1)}


def levels(elems, op, exp=3):
    """Level of each element, or None if the comparison is not a total preorder."""
    def le(x, y):
        for _ in range(exp):
            y = op[x, y]
        return y == 0
    L = {(x, y): le(x, y) for x in elems for y in elems}
    for x in elems:
        for y in elems:
            if not (L[x, y] or L[y, x]):
                return None
            for z in elems:
                if L[x, y] and L[y, z] and not L[x, z]:
                    return None
    below = {x: sum(1 for y in elems if L[y, x] and not L[x, y]) for x in elems}
    ranks = sorted(set(below.values()))
    return {x: ranks.index(below[x]) for x in elems}


def all_tables(n):
    """All left distributive tables on 0..n-1 with 0*x=x, x*0=0 (n <= 4)."""
    cells = [(x, y) for x in range(1, n) for y in range(1, n)]
    for vals in itertools.product(range(n), repeat=len(cells)):
        op = {(0, y): y for y in range(n)}
        op.update({(x, 0): 0 for x in range(n)})
        op.update(dict(zip(cells, vals)))
        if all(op[x, op[y, z]] == op[op[x, y], op[x, z]]
               for x in range(1, n) for y in range(1, n) for z in range(1, n)):
            yield list(range(n)), op


def check_table(elems, op, samples=300):
    lev = levels(elems, op)
    if lev is None:
        return None
    s = max(lev.values())
    assert [x for x in elems if lev[x] == s] == [0]
    rep = {lev[x]: x for x in elems}

    def act(word, i):
        y = rep[i]
        for v in reversed(word):
            y = op[v, y]
        return lev[y]

    def lab(word, x):
        for v in reversed(word):
            x = op[v, x]
        return x
    for x in elems:
        for y in elems:                       # action on levels is well defined
            assert lev[op[x, y]] == act([x], lev[y])
        for i in range(s):                    # 1.1(d)
            assert (act([x], i) == i) == (i < lev[x])

    def fix(w, a):
        return all(act(w, i) == i for i in range(a))
    edges = 0
    for _ in range(samples):
        J = [random.choice(elems) for _ in range(random.randint(0, 3))]
        K = [random.choice(elems) for _ in range(random.randint(0, 3))]
        im = [act(J, i) for i in range(s + 1)]
        for i in range(s):                    # 1.1(b),(c)
            assert im[i] >= i and (im[i] == s or im[i] < im[i + 1])
            if im[i] == i:
                assert fix(J, i)
        JK = [lab(J, v) for v in K]           # 1.2
        for i in range(s + 1):
            assert act(JK, act(J, i)) == act(J, act(K, i))
        for a in range(s + 1):
            if fix(K, a):
                assert fix(JK, act(J, a))
    # edges of height 1: (S0,S1)->(T0,T1), one witness row; transport and composition
    if s >= 4:
        E = {}
        for S0, S1, T0_, T1 in itertools.combinations(range(s), 4):
            for v in elems:
                if fix([v], S0) and act([v], S0) == T0_ and act([v], T0_) <= T1:
                    E.setdefault(((S0, S1), (T0_, T1)), [v])
        for (S, T), Q in E.items():
            for j in elems:
                if act([j], T[1]) < s:
                    N = [op[j, v] for v in Q]
                    JS = [act([j], i) for i in S]
                    JT = [act([j], i) for i in T]
                    assert fix(N, JS[0]) and act(N, JS[0]) == JT[0] and act(N, JT[0]) <= JT[1]
                    edges += 1
            for (T2, V), D in E.items():
                if T2 == T:
                    N = [lab(D, v) for v in Q]
                    assert fix(N, S[0]) and act(N, S[0]) == V[0] and act(N, V[0]) <= V[1]
                    edges += 1
    return edges


count = tot = edges = 0
for n in (2, 3, 4):
    for elems, op in all_tables(n):
        count += 1
        r = check_table(elems, op, 40)
        if r is not None:
            tot += 1
            edges += r
print("all tables on 2..4 elements:", count, "tables,", tot, "with a total preorder; all pass")
for n in range(2, 7):
    op = laver(n)
    for name, elems in (("full", list(range(2 ** n))),
                        ("without 1", [x for x in range(2 ** n) if x != 1])):
        if any(op[x, y] not in elems for x in elems for y in elems):
            continue
        r = check_table(elems, op)
        print("Laver table 2^%d %s:" % (n, name),
              "not a total preorder" if r is None else "pass, %d edge checks" % r)


def rand_formula(d):
    if d == 0 or random.random() < 0.15:
        return ("atom", random.choice([0, 2]))
    k = random.choice(["not", "and", "ex"])
    if k == "and":
        return (k, rand_formula(d - 1), rand_formula(d - 1))
    return (k, rand_formula(d - 1 if k == "ex" else d - 1))


def data(f):
    """(depth, rank D+, rank D-, cost both signs, cost both rejections)"""
    if f[0] == "atom":
        return 0, f[1], f[1], 1, 1
    if f[0] == "not":
        d, p, q, a, b = data(f[1])
        return d, q, p, a, b
    parts = [data(x) for x in f[1:]]
    d = 1 + max(x[0] for x in parts)
    g = 6 if f[0] == "ex" else 0
    plus = 2 + max([g] + [x[1] for x in parts])
    minus = 1 + max([g] + [1 + x[2] for x in parts])
    m = max(max(x[3], x[4]) for x in parts)
    return d, plus, minus, m + 2, m + 3


worst = 0
for _ in range(20000):
    d, p, q, a, b = data(rand_formula(random.randint(0, 9)))
    assert max(p, q) <= 6 + 2 * d and max(a, b) <= 3 * d + 1
    worst = max(worst, d)
print("20000 random formulas, depth up to", worst, ": rank and cost bounds hold")

for e in range(0, 300):
    rk = 6 + 2 * e
    B = max(2 + max(6, rk), 1 + max(6, rk + 1))
    b, H, g, N = 2 * e + 10, 2 * e + 12, 3 * e + 4, 6 * e + 10
    assert B + 1 == b - 1 and b + 1 <= H and N == 2 * g + 2
    assert 2 + (N + g + 3) + 1 == 3 * g + 8
    assert (rk + 2) + 1 <= H - 1 and rk + 2 <= H
for n in range(1, 2000):
    g, H = 3 * n + 4, 2 * n + 12
    m = (n + 4) * (g + 3)
    assert n * (g + 1) + 4 * g + 10 + 2 * n == m - 2        # Remark 8.7 needs one more
    assert H + 1 + (m + 3) * (2 * H + 4) == 2 * n + 13 + ((n + 4) * (3 * n + 7) + 3) * (4 * n + 28)
print("arithmetic of sections 7 to 9, (9.8) and (11.1): ok")
R = range(13)
for x in R:
    for z in R:
        for w1 in range(200):
            add = any(x + z == w and w + 1 == w1 for w in range(w1))
            mul = any(x * z == w and w + x == w1 for w in range(w1 + 1))
            assert add == (x + (z + 1) == w1) and mul == (x * (z + 1) == w1)
print("bounded recursion clauses of (A4): ok for x, z below 13")
print("seconds: %.1f" % (time.time() - T0))
