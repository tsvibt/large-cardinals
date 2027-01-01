#!/usr/bin/env python3
"""Two small controls for f-last-levels-lower.md.

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01,
under the direction of Tsvi Benson-Tilsen. Not peer reviewed.

Tables: the classical (Laver) tables on 1..2^n, levels = exponent of 2,
ordinary levels 0..n-1, top n.

Part 1 (Proposition 1, one step).  For all levels a < p < b < c and a row
x: a -> b -> c, if some row is a -> p -> b, then 2(c - x(p)) >= b - a.
For all a < b < t < c, if some row is a -> t -> c, then c - t > b - a.

Part 2 (Lemma 2, height 1).  Looks for rows A: S0 -> b -> c, Z: S1 -> b -> t with
S0 < S1 < b < t < c < n and A(t) < n.  The proof of Lemma 2 needs such a pair.
"""
import sys

def laver(n):
    N = 1 << n
    T = [None] * (N + 1)
    T[N] = list(range(N + 1))
    for x in range(N - 1, 0, -1):
        row = [0] * (N + 1)
        row[1] = x + 1
        for y in range(1, N):
            row[y + 1] = T[row[y]][x + 1]
        T[x] = row
    return N, T

for n in range(4, 13):
    N, T = laver(n)
    lev = [0] + [(x & -x).bit_length() - 1 for x in range(1, N + 1)]
    acts = {(lev[x],) + tuple(lev[T[x][1 << i]] for i in range(n)) + (n,)
            for x in range(1, N)}
    rows = []                       # (a, b, c, action) with c ordinary
    for f in acts:
        a, x = f[0], f[1:]
        b = x[a]
        if b < n and x[b] < n:
            rows.append((a, b, x[b], x))
    trip = {r[:3] for r in rows}
    n1 = n2 = pairs = good = bad = 0
    for a, b, c, x in rows:
        for p in range(a + 1, b):
            if (a, p, b) in trip:
                n1 += 1
                bad += 2 * (c - x[p]) < b - a
        for t in range(b + 1, c):
            if (a, t, c) in trip:
                n2 += 1
                bad += c - t <= b - a
    for a, b, c, x in rows:
        for a1, b1, t, z in rows:
            if b1 == b and a < a1 and t < c:
                pairs += 1
                good += x[t] < n
    print(f"size 2^{n}: {len(rows)} triple rows; part 1: {n1} inputs p, {n2} inputs t, "
          f"{bad} failures; part 2: {pairs} pairs A, Z, {good} with A(t) ordinary")
