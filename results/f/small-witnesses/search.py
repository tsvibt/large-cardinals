#!/usr/bin/env python3
"""Smallest subalgebras of the Laver tables A_3, ..., A_9 that satisfy F(4).

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01,
under the direction of Tsvi Benson-Tilsen. Not peer reviewed. Status: draft.
Explained in README.md beside this file. Python 3 standard library only.

Usage:  python3 search.py [largest n, default 9]
"""
import resource
import sys
import time
from itertools import combinations, product
from operator import itemgetter


def laver(n):
    """A_n on the residues 0..2^n-1, with 0 as the identity and x*1 = x+1."""
    N = 1 << n
    T = [None] * N
    T[0] = list(range(N))
    for x in range(N - 1, 0, -1):
        s = (x + 1) % N
        row = [0, s]
        for _ in range(2, N):
            row.append(T[row[-1]][s])
        T[x] = row
    return T


def val(x, n):
    """Exponent of 2 in x; n for the identity 0."""
    return n if x == 0 else (x & -x).bit_length() - 1


def closure(T, gens, limit=None):
    """Least subset containing 0 and gens and closed under *."""
    S, todo = {0}, [g for g in gens]
    while todo:
        x = todo.pop()
        if x in S:
            continue
        S.add(x)
        if limit and len(S) > limit:
            return None
        for y in list(S):
            for z in (T[x][y], T[y][x]):
                if z not in S:
                    todo.append(z)
    return frozenset(S)


def subtable(T, S):
    """Operation table on 0..|S|-1 and the list of residues; index 0 is e."""
    L = sorted(S)
    num = {x: i for i, x in enumerate(L)}
    return [[num[T[x][y]] for y in L] for x in L], L


def check_scratch(M):
    """Check the laws and the preorder of a bare table M; return its levels.

    Uses nothing about Laver tables. Levels are 0,1,...; the last is {e}."""
    R = range(len(M))
    ids = [e for e in R if all(M[e][x] == x and M[x][e] == e for x in R)]
    assert len(ids) == 1
    e = ids[0]
    for x in R:
        for y in R:
            a, Mx = M[x][y], M[x]
            for z in R:
                assert Mx[M[y][z]] == M[a][Mx[z]]          # left distributivity
    le = [[M[x][M[x][M[x][y]]] == e for y in R] for x in R]
    for x in R:
        for y in R:
            assert le[x][y] or le[y][x]                     # total
            for z in R:
                assert not (le[x][y] and le[y][z]) or le[x][z]   # transitive
    ranks = sorted({sum(le[y][x] for y in R) for x in R})
    lev = [ranks.index(sum(le[y][x] for y in R)) for x in R]
    assert [x for x in R if lev[x] == ranks.index(len(M))] == [e]
    return lev, e


def rules(M, lev, marks):
    """Rule 1 and rule 2 on the given marks (levels); returns the rows found."""
    R, rep = range(len(M)), {}
    for x in R:
        rep.setdefault(lev[x], x)
    found1, found2 = {}, {}
    for t in combinations(marks, 3):
        found1[t] = [x for x in R
                     if (lev[x], lev[M[x][x]], lev[M[x][M[x][x]]]) == t]
    for q in combinations(marks, 4):
        found2[q] = [x for x in found1[q[:3]]
                     if all(lev[M[x][y]] < q[3] for y in R if lev[y] < q[2])]
    return found1, found2


def coarsest(M, lev):
    """Classes of the largest congruence that only joins labels of one level."""
    R, col = range(len(M)), list(lev)
    while True:
        seen, new = {}, []
        for x in R:
            key = (col[x], tuple(col[y] for y in M[x]),
                   tuple(col[M[y][x]] for y in R))
            new.append(seen.setdefault(key, len(seen)))
        if len(seen) == len(set(col)):
            return new, len(seen)
        col = new


def quotient(M, col, k):
    rep = {}
    for x, c in enumerate(col):
        rep.setdefault(c, x)
    Q = [[col[M[rep[i]][rep[j]]] for j in range(k)] for i in range(k)]
    for x in range(len(M)):
        for y in range(len(M)):
            assert Q[col[x]][col[y]] == col[M[x][y]]
    return Q


def canon(M, gens):
    """Table renumbered in an order fixed by the ordered generators alone."""
    order, pos = [], {}

    def put(x):
        if x not in pos:
            pos[x] = len(order)
            order.append(x)
    for g in gens:
        put(g)
    i = 0
    while i < len(order):
        for j in range(i + 1):
            put(M[order[i]][order[j]])
            put(M[order[j]][order[i]])
        i += 1
    assert len(order) == len(M)
    return tuple(tuple(pos[M[x][y]] for y in order) for x in order)


def admissible(T, n):
    return [x for x in range(1, 1 << n) if T[x][T[x][T[x][x]]] == 0]


def path(T, x, n):
    a = T[x][x]
    return val(x, n), val(a, n), val(T[x][a], n)


def has_f4(T, S, marks, n):
    """Quick test of F(4) inside A_n for a subalgebra S of admissible labels."""
    rep = {val(x, n): x for x in S}
    a, b, c, d = marks
    paths = {}
    for x in S:
        paths.setdefault(path(T, x, n), []).append(x)
    if any(t not in paths for t in combinations(marks, 3)):
        return False, False
    low = [rep[i] for i in rep if i < c]
    return True, any(all(val(T[x][y], n) < d for y in low)
                     for x in paths[a, b, c])


def recipe28(T, S, r1, r4, marks, n):
    """The 28 elements of the counting proof (Theorem 1 of the note), in S."""
    def m(x, y):
        return T[x][y]
    lv = {val(x, n): x for x in S if x}
    p, q, r, s = marks

    def U(v, y):                     # clip at the level v; None means no clip
        if v is None:
            return y
        k = lv[v]
        return m(k, m(k, m(k, y)))

    def after(v):
        return min((i for i in lv if i > v), default=None)
    c, b = U(after(s), r1), U(after(s), r4)
    z = m(b, c)
    f = m(z, c)
    g = m(f, f)
    t = val(m(f, f), n)
    assert p < q < r < t < s
    moves = [c, z, m(f, z), m(g, m(f, z)), b, m(f, b), m(g, m(f, b)),
             f, m(g, f), g]
    ends = [(p, q), (p, r), (p, t), (p, s), (q, r), (q, t), (q, s), (r, t),
            (r, s), (t, s)]
    assert [(val(x, n), val(m(x, x), n)) for x in moves] == ends
    cuts = [0] + [U(after(i), lv[i]) for i in (p, q, r, t, s)]
    first = [U(after(j), x) for x, (i, j) in zip(moves, ends)
             if (i, j) not in ((q, r), (q, t))]
    nine = [c, m(f, c), m(g, m(f, c)), z, U(s, z), m(g, U(s, z)), m(f, z), b, f]
    y = m(f, b)
    five = [U(t, b), U(s, b), m(g, U(s, b)), y, U(s, y)]
    out = cuts + first + nine + five
    assert len(out) == len(set(out)) == 28 and set(out) <= S
    return out


def all_subalgebras(T):
    """Every subset that contains 0 and is closed under *."""
    seen = {frozenset([0])}
    todo = list(seen)
    while todo:
        A = todo.pop()
        for x in range(1, len(T)):
            if x not in A:
                B = closure(T, A | {x})
                if B not in seen:
                    seen.add(B)
                    todo.append(B)
    return seen


def width_control(T, n, by):
    """Look for the three rows used in Theorem 2 inside A_n (there is none:
    they need at least 65 levels, and A_n has n). The note says 66 because it
    also counts the mark p. This function does not ask for p, and then the
    proof gives only the 65 levels from a to u."""
    hits = 0
    for a, b, c, d in combinations(range(n), 4):
        for x2 in by.get((a, c, d), []):
            w = val(T[x2][1 << b], n)
            for x in by.get((a, b, d), []):
                hits += T[x][1 << w] != 0
    return hits


def distributive(T):
    """Left distributivity on all triples: L_x L_y = L_{x*y} L_x for all x, y."""
    R = range(len(T))
    rows = [tuple(row) for row in T]
    after = [itemgetter(*row) for row in T]       # after[y](r) is r composed with L_y
    return all(after[y](rows[x]) == after[x](rows[T[x][y]]) for x in R for y in R)


def facts(T, n):
    """Lemma 1 of the note on all of A_n, and transport on levels."""
    G = admissible(T, n)
    act = {x: [val(T[x][1 << i], n) for i in range(n)] + [n] for x in G}
    for x in G:
        for y in range(1 << n):
            assert val(T[x][y], n) == act[x][val(y, n)]
        for i in range(n):
            assert act[x][i] == i if i < val(x, n) else act[x][i] > i
            assert act[x][i] == n or act[x][i] < act[x][i + 1]
    for x in G:
        for y in G:
            z = T[x][y]
            if z:
                assert all(act[z][act[x][i]] == act[x][act[y][i]]
                           for i in range(n + 1))


def main(top):
    start = time.time()
    for n in range(3, top + 1):
        t0 = time.time()
        T = laver(n)
        assert distributive(T)
        G = admissible(T, n)
        assert closure(T, G) == frozenset(G) | {0}
        by = {}
        for x in G:
            by.setdefault(path(T, x, n), []).append(x)
        pairs, wit = 0, {}
        for m in combinations(range(n), 4):
            a, b, c, d = m
            for r1, r4 in product(by.get((a, b, c), []), by.get((b, c, d), [])):
                pairs += 1
                S = closure(T, (r1, r4))
                p4, f4 = has_f4(T, S, m, n)
                assert p4                                   # Lemma 3 of the note
                recipe28(T, S, r1, r4, m, n)                # Theorem 1
                if f4:
                    wit.setdefault((S, m), (r1, r4))
        print(f"A_{n}: {len(G)} labels x with L_x^3(x)=e; {pairs} pairs of rows; "
              f"{len(wit)} generated (subalgebra, marks) with F(4)")
        assert width_control(T, n, by) == 0
        facts(T, n)
        if not wit:
            print(f"   none with F(4).   [{time.time()-t0:.1f} s]")
            continue
        sizes = {}
        for (S, m) in wit:
            sizes[len(S)] = sizes.get(len(S), 0) + 1
        least = min(sizes)
        print("   sizes, e counted (ten smallest):", ", ".join(
              f"{s} ({k} times)" for s, k in sorted(sizes.items())[:10]),
              f"; largest {max(sizes)}")
        forms, marksets = set(), {}
        done = {}
        for (S, m), g in sorted(wit.items(), key=lambda w: (len(w[0][0]), w[1])):
            M, L = subtable(T, S)
            ordv = sorted({val(x, n) for x in L})
            mk = tuple(ordv.index(v) for v in m)
            if S not in done:
                lev = [ordv.index(val(x, n)) for x in L]
                col, k = coarsest(M, lev)
                done[S] = (k, lev, col)
            k, lev, col = done[S]
            if len(S) == least:
                lev2, e = check_scratch(M)
                assert lev2 == lev
                f1, f2 = rules(M, lev2, mk)
                assert all(f1.values()) and all(f2.values())
                gi = (L.index(g[0]), L.index(g[1]))
                forms.add(canon(M, gi))
                marksets[m] = marksets.get(m, 0) + 1
                if len(forms) == 1 and sum(marksets.values()) == 1:
                    print(f"   first least table: generated by {g[0]}, {g[1]}, e "
                          f"on exponents {m}; residues {L}")
                    print("   levels renumbered 0,1,...; rule 1 rows:", {t: [L[x] for x in v]
                                              for t, v in f1.items()})
                    print("   rule 2 rows:", {t: [L[x] for x in v]
                                              for t, v in f2.items()})
        print(f"   least size {least}: {sum(marksets.values())} tables, all "
              f"checked from scratch; by marked exponents: {marksets}; "
              f"{len(forms)} isomorphism type(s)")
        red = {}
        for S, (k, lev, col) in done.items():
            red[len(S), k] = red.get((len(S), k), 0) + 1
        same = sum(v for (s, k), v in red.items() if s == k)
        print(f"   {same} of these {len(done)} subalgebras have no proper image "
              "with e isolated; the others, size > size of least image:",
              ", ".join(f"{s}>{k}" for s, k in sorted(red) if s != k)[:200]
              or "none")
        kmin = min(k for _, k in red)
        S = min((S for S in done if done[S][0] == kmin), key=lambda S: -len(S))
        M, L = subtable(T, S)
        k, lev, col = done[S]
        Q = quotient(M, col, k)
        qlev, e = check_scratch(Q)
        mk = next(tuple(sorted({val(x, n) for x in L}).index(v) for v in m)
                  for (S2, m) in wit if S2 == S)
        f1, f2 = rules(Q, qlev, mk)
        assert all(f1.values()) and all(f2.values())
        print(f"   least image found has {kmin} elements (from {len(S)}); "
              f"checked from scratch   [{time.time()-t0:.1f} s]")
    print(f"left distributivity checked on all triples of A_3 to A_{top}")
    # calibration: A_5 without the label 1
    T = laver(5)
    S = [x for x in range(32) if x != 1]
    M, L = subtable(T, S)
    lev, e = check_scratch(M)
    f1, f2 = rules(M, lev, (0, 1, 2, 4))
    assert all(f1.values()) and all(f2.values())
    print("calibration: A_5 without 1 has", len(M), "elements and F(4) on 0,1,2,4;"
          " rule 2 rows", [L[x] for x in f2[0, 1, 2, 4]],
          "; least image", coarsest(M, lev)[1])
    # the whole class in A_3, A_4, A_5, without Lemma 3
    for n in (3, 4, 5):
        T = laver(n)
        G, subs, p4, f4 = set(admissible(T, n)) | {0}, all_subalgebras(T), [], []
        for S in subs:
            if S <= G:
                marks = combinations(sorted({val(x, n) for x in S if x}), 4)
                found = [has_f4(T, S, m, n) for m in marks]
                p4 += [len(S)] * any(p for p, _ in found)
                f4 += [len(S)] * any(f for _, f in found)
        print(f"all {len(subs)} subalgebras of A_{n} with 0: sizes with F(4) "
              f"{sorted(f4)}, with P(4) {sorted(p4)}")
    # calibration of Lemma 3: all quadruples of rows, n = 5, 6, 7
    for n in range(5, min(top, 7) + 1):
        T = laver(n)
        best, count, by = None, 0, {}
        for x in admissible(T, n):
            by.setdefault(path(T, x, n), []).append(x)
        for m in combinations(range(n), 4):
            for rows in product(*(by.get(t, []) for t in combinations(m, 3))):
                S = closure(T, rows)
                count += 1
                if has_f4(T, S, m, n)[1]:
                    best = min(best or 999, len(S))
        print(f"calibration: all {count} quadruples of rows in A_{n} "
              f"give least size {best}")
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    mb = peak / (1 << 20) if sys.platform == "darwin" else peak / 1024
    print(f"total {time.time()-start:.1f} s, peak memory {mb:.0f} MB")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9)
