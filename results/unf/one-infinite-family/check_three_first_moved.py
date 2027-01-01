#!/usr/bin/env python3
# Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the
# direction of Tsvi Benson-Tilsen, on 2027-01-01, for three-first-moved.md in the
# same folder. Not peer reviewed. Standard library only. Run: python3 check_three_first_moved.py
"""Carries out the construction of three-first-moved.md on examples and tests it.

A table is a list `rows`; rows[y] is the list of members of S_y in increasing order.
Marks: E0 is a set, E1 is a dict place -> pi(place).
Every step builds the new rows from the written definition and then tests
  * the row law for every row (all pairs of arguments below |S_y|), in full,
  * the conditions M1 to M4 of a marked table,
  * that the last row answers its request and that no old row changed.
These are checks of examples, not a proof.
"""
import random
import sys
import time


# how often the cases of the proof occur among the rows that were built
SEEN = {"R2 active, c=0": 0, "R2 active, c=k": 0, "R2 active, c>=l": 0,
        "R3 inactive": 0, "R3 active": 0, "R3 active, copy of a copy": 0}


def params(rows, y):
    """(c_y, d_y) of row y."""
    s = rows[y]
    c = 0
    while c < len(s) and s[c] == c:
        c += 1
    return c, len(s)


def check_law(rows, start=0):
    n = len(rows)
    par = [params(rows, y) for y in range(n)]

    def mul(y, x):
        c, d = par[y]
        if x < d:
            return rows[y][x]
        return y if x == d else c

    for y in range(start, n):
        s, d = rows[y], par[y][1]
        assert all(s[i] < s[i + 1] for i in range(d - 1)) and (d == 0 or s[-1] < y)
        if d == y:
            # inactive: every product of arguments below y is below y and fixed
            assert s == list(range(y))
            continue
        for x in range(d):
            h = s[x]
            rh, (ch, dh) = rows[h], par[h]
            rx, (cx, dx) = rows[x], par[x]
            for z in range(d):
                xz = rx[z] if z < dx else (x if z == dx else cx)
                w = s[z]
                hw = rh[w] if w < dh else (h if w == dh else ch)
                lhs = s[xz] if xz < d else (y if xz == d else par[y][0])
                assert lhs == hw, ("law fails", y, x, z)


def check_marks(rows, E0, E1, k, l):
    n, L = len(rows), l - k
    par = [params(rows, y) for y in range(n)]
    owner = {}
    assert 0 in E0 and E1[k] == 0
    for places, size in ((E0, k), (E1, L)):
        for e in places:
            for i in range(size):
                assert e + i < n and e + i not in owner          # M1
                owner[e + i] = e
                assert par[e + i][1] == e + i                     # M1, inactive
    for f, e in E1.items():
        assert e in E0 and e < f                                  # M1
        for t in range(e, f):
            assert par[t][0] >= e                                 # M3
            if t > e and t in E1:
                assert E1[t] >= e                                 # M4
    for z in range(n):
        d = par[z][1]
        if d == z:
            continue
        s = rows[z]
        for e in E0:
            if e + k <= d:
                assert s[e] in E0                                 # M2
                assert all(s[e + i] == s[e] + i for i in range(k))
        for f in E1:
            if f + L <= d:
                assert s[f] in E1 and E1[s[f]] == s[E1[f]]        # M2
                assert all(s[f + i] == s[f] + i for i in range(L))


def start(k, l):
    return [list(range(y)) for y in range(l + 1)], {0}, {k: 0}


def step_bb(rows, E0, E1, k, l, b):
    return rows + [list(range(b))], set(E0), dict(E1)


def step_0(rows, E0, E1, k, l, b):
    M = len(rows)
    new = rows + [list(range(M)) + [M + u for u in rows[x]] for x in range(b)]
    new.append([M + x for x in range(b)])
    F0 = set(E0) | {M + e for e in E0 if e + k <= b}
    F1 = dict(E1)
    F1.update({M + f: M + e for f, e in E1.items() if f + l - k <= b})
    return new, F0, F1


def step_k(rows, E0, E1, k, l, b):
    """Theorem 3 of the source note, with the places of the second kind added."""
    M, L = len(rows), l - k
    Z = [e for e in E0 if e + k <= b]
    last = {e + k - 1: e for e in Z}
    keys = []
    for x in range(b):
        keys.append(("p", x))
        if x in last:
            keys += [("s", last[x], u) for u in range(k, M)]
    num = {q: i for i, q in enumerate(keys)}

    def i_(e, v):
        return num[("p", e + v)] if v < k else num[("s", e, v)]

    new = []
    for me, q in enumerate(keys):
        if q[0] == "p":
            x = q[1]
            d = len(rows[x])
            if d == x:
                new.append(list(range(me)))
                continue
            out = []
            for r in range(num[("p", d)]):
                a = keys[r]
                out.append(num[("p", rows[x][a[1]])] if a[0] == "p"
                           else num[("s", rows[x][a[1]], a[2])])
            new.append(out)
        else:
            _, e, u = q
            d = len(rows[u])
            if d == u:
                new.append(list(range(me)))
            else:
                new.append(list(range(num[("p", e)])) + [i_(e, v) for v in rows[u]])
    new.append([num[("p", x)] for x in range(b)])
    F0 = {i_(e, f) for e in Z for f in E0}
    F1 = {num[("p", f)]: num[("p", e)] for f, e in E1.items() if f + L <= b}
    F1.update({i_(e, g): i_(e, E1[g]) for e in Z for g in E1})
    return new, F0, F1


def step_l(rows, E0, E1, k, l, b, cap=10 ** 9):
    """The new step: request (l, b) with b > l."""
    M, L = len(rows), l - k
    F = [f for f in E1 if f + L <= b]
    last = {f + L - 1: f for f in F}
    lastE0 = {v + k - 1: v for v in E0 if v >= l}
    keys, num = [], {}

    def add(q):
        num[q] = len(keys)
        keys.append(q)

    for x in range(b):
        add(("p", x))
        if x in last:
            f = last[x]
            gap = range(num[("p", E1[f] + k - 1)] + 1, num[("p", f)])
            for v in range(l, M):
                add(("s", f, v))
                if v in lastE0:
                    for t in gap:
                        add(("c", f, lastE0[v], t))
            if len(keys) > cap:
                return None

    def i_(f, v):
        if v < k:
            return num[("p", E1[f] + v)]
        if v < l:
            return num[("p", f + v - k)]
        return num[("s", f, v)]

    def sigma(f, v, q):
        pe = num[("p", E1[f])]
        return num[("s", f, v + q - pe)] if q < pe + k else num[("c", f, v, q)]

    new = []
    for me, q in enumerate(keys):
        if q[0] == "p":                                   # rows R1
            x = q[1]
            d = len(rows[x])
            if d == x:
                new.append(list(range(me)))
                continue
            out = []
            for r in range(num[("p", d)]):
                a = keys[r]
                if a[0] == "p":
                    out.append(num[("p", rows[x][a[1]])])
                elif a[0] == "s":
                    out.append(num[("s", rows[x][a[1]], a[2])])
                else:
                    out.append(num[("c", rows[x][a[1]], a[2], out[a[3]])])
            new.append(out)
        elif q[0] == "s":                                 # rows R2
            _, f, u = q
            d = len(rows[u])
            if d == u:
                new.append(list(range(me)))
                continue
            c = params(rows, u)[0]
            if f != k:
                SEEN["R2 active, c=0" if c == 0 and d >= k else
                     "R2 active, c=k" if c == k else "R2 active, c>=l"] += (d >= k)
            pe, pf = num[("p", E1[f])], num[("p", f)]
            back = {i_(f, v): v for v in range(d)}
            out = []
            for r in range(i_(f, d)):
                if r < pe:
                    out.append(r)
                elif r in back:
                    out.append(i_(f, rows[u][back[r]]))
                elif r < pf:
                    out.append(r if c >= k else num[("c", f, rows[u][0], r)])
                else:
                    a = keys[r]
                    assert a[0] == "c" and a[1] == f
                    out.append(num[("c", f, rows[u][a[2]], a[3])])
            new.append(out)
        else:                                             # rows R3
            _, f, v, t = q
            s = new[t]
            if len(s) == t:
                SEEN["R3 inactive"] += 1
                new.append(list(range(me)))
                continue
            SEEN["R3 active"] += 1
            SEEN["R3 active, copy of a copy"] += keys[t][0] == "c"
            pe = num[("p", E1[f])]
            assert params(new, t)[0] >= pe
            new.append(list(range(num[("s", f, v)])) +
                       [sigma(f, v, s[r]) for r in range(pe, len(s))])
    new.append([num[("p", x)] for x in range(b)])

    F0 = {num[("p", e)] for e in E0 if e + k <= b}
    F0 |= {num[("s", f, v)] for f in F for v in E0 if v >= l}
    F1 = {num[("p", f)]: num[("p", E1[f])] for f in F}
    F1.update({num[("s", f, v)]: i_(f, E1[v]) for f in F for v in E1 if v >= l})
    for i, q in enumerate(keys):
        if q[0] == "c":
            _, f, v, t = q
            if t in F0:
                F0.add(i)
            if t in F1:
                F1[i] = sigma(f, v, F1[t])
    return new, F0, F1


def answers(rows, a, b):
    s = rows[-1]
    return len(s) == b and [x for x in s if x <= b] == list(range(a))


def run(k, l, rng, cap, steps):
    rows, E0, E1 = start(k, l)
    done = {"b": 0, "0": 0, "k": 0, "l": 0}
    for _ in range(steps):
        N = len(rows) - 1
        kind = rng.choice("b0kllll")
        low = {"b": 1, "0": 1, "k": k + 1, "l": l + 1}[kind]
        if low > N:
            continue
        b = rng.randint(low, N)
        if kind == "b":
            res, a = step_bb(rows, E0, E1, k, l, b), b
        elif kind == "0":
            res, a = step_0(rows, E0, E1, k, l, b), 0
        elif kind == "k":
            if (N + 2) * b > 40 * cap:
                continue
            res, a = step_k(rows, E0, E1, k, l, b), k
        else:
            res, a = step_l(rows, E0, E1, k, l, b, cap), l
        if res is None or len(res[0]) > cap:
            continue
        new, F0, F1 = res
        assert new[:len(rows)] == rows and answers(new, a, b)
        assert {e for e in F0 if e <= N} == E0
        assert {f: e for f, e in F1.items() if f <= N} == E1
        if kind == "l":
            assert len(new) - 1 <= (len(rows) + 2) ** b
        check_law(new, len(rows))
        check_marks(new, F0, F1, k, l)
        rows, E0, E1 = new, F0, F1
        done[kind] += 1
    return len(rows) - 1, done


def main():
    t0 = time.time()
    rng = random.Random(20270101)
    for k, l in ((1, 2), (1, 3), (2, 3), (2, 4), (3, 5)):
        total, biggest = {"b": 0, "0": 0, "k": 0, "l": 0}, 0
        for i in range(300):
            n, done = run(k, l, rng, 60 if i % 5 else 600, 18)
            biggest = max(biggest, n)
            for key in done:
                total[key] += done[key]
        print("k=%d l=%d: steps (b,b) %d, (0,b) %d, (k,b) %d, (l,b) %d; largest table through %d; all checks passed"
              % (k, l, total["b"], total["0"], total["k"], total["l"], biggest))
    print("rows built at places f other than k:", SEEN)
    # the first requests of the family itself, in the order of the note
    rows, E0, E1 = start(1, 2)
    sizes = []
    for b in range(1, 4):
        for a, fn in ((b, step_bb), (0, step_0), (1, step_k), (2, step_l)):
            if a > b or (a == b and fn is not step_bb):
                continue
            rows, E0, E1 = fn(rows, E0, E1, 1, 2, b)
            assert answers(rows, a, b)
            check_law(rows)
            check_marks(rows, E0, E1, 1, 2)
            sizes.append(((a, b), len(rows) - 1))
    print("family for 0,1,2, last index after each request:", sizes)
    print("seconds: %.0f" % (time.time() - t0))


if __name__ == "__main__":
    sys.exit(main())
