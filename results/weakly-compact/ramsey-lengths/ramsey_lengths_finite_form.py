#!/usr/bin/env python3
"""Checks for ramsey-lengths-finite-form.md, section 2.

Written by Anthropic Claude (claude-opus-5-6), an AI system, 2027-01-01,
under the direction of Tsvi Benson-Tilsen. Not peer reviewed.

It checks ONE list of two rules (d = 3, m = 1, N = 2) for n = 1, 2, 3 stages,
by testing every clause of the finite statement on every word. It also checks
that seven damaged structures are rejected. It proves nothing about other rules.
Standard library only. Runs in well under a few minutes.
"""
from itertools import product, combinations

# A letter is (0,k) for "k" or (1,k) for "c+k"; tuples compare as intended.
C = (1, 0)


def check(stages, cuts, d, rules, K, F):
    """Return None if all clauses hold, else a short reason.
    stages: increasing list of sets X_0..X_n, and the alphabet is X_n.
    K[j]: set of words. F[j][r]: dict (q + (x,)) -> value, r = 0..m."""
    n, A = len(stages) - 1, stages[-1]
    for a, b in zip(stages, stages[1:]):
        if not a <= b:
            return "stages not nested"
    if not set(cuts) <= stages[0] or sorted(set(cuts)) != list(cuts):
        return "cuts"
    if sum(x < cuts[0] for x in stages[0]) < 3:
        return "fewer than three letters below the first cut"
    segs = [{x for x in A if x < c} for c in cuts] + [set(A)]
    for j, rule in enumerate(rules):
        for i in range(n):
            later = sorted(v for v in product(sorted(stages[i + 1]), repeat=d)
                           if v in K[j])
            for w in product(sorted(stages[i]), repeat=d):
                blocked = any(v < w and rule(w, v, K, F) for v in later)
                if blocked == (w in K[j]):
                    return f"clause 1, round {j+1}, stage {i}"
        for r, I in enumerate(segs):
            f = F[j][r]
            for i in range(n):
                for q in product(stages[i], repeat=d - 2):
                    for x in stages[i] & I:
                        if f.get(q + (x,)) not in (stages[i + 1] & I):
                            return f"clause 2 (stage), round {j+1}"
            rows = {}
            for key, y in f.items():
                if key[-1] not in I or y not in I:
                    return "clause 2 (segment)"
                rows.setdefault(key[:-1], []).append((key[-1], y))
            for q, pairs in rows.items():
                pairs.sort()
                colors = set()
                for (x, fx), (y, fy) in combinations(pairs, 2):
                    if not fx < fy:
                        return f"clause 2 (increasing), round {j+1}"
                    colors.add(q + (fx, fy) in K[j])
                if len(colors) > 1:
                    return f"clause 2 (one color), round {j+1}"
    return None


def rule1(w, v, K, F):       # same first and last letter
    return v[0] == w[0] and v[2] == w[2]


def rule2(w, v, K, F):       # v_2 is the letter that round 1 shifts to w_2
    return v[0] == w[0] and v[2] == w[2] and F[0][1].get((v[0], v[1])) == w[1]


def build(n):
    a, b, stages = 3, 1, []
    for _ in range(n + 1):
        stages.append({(0, k) for k in range(a)} | {(1, k) for k in range(b)})
        a, b = max(a + 1, 2 * a - 1), max(b + 1, 2 * b - 1)
    A = stages[-1]
    words = list(product(A, repeat=3))
    K = [{w for w in words if w[1] == (0, 0)},
         {w for w in words if w[1][1] % 2 == 0}]
    shift, double = (lambda x: (x[0], x[1] + 1)), (lambda x: (x[0], 2 * x[1]))
    F = []
    for g in (shift, double):
        F.append([{(q, x): g(x) for q in A for x in A if g(x) in A and x < top}
                  for top in (C, (2, 0))])
    return stages, K, F


if __name__ == "__main__":
    for n in (1, 2, 3):
        st, K, F = build(n)
        print(f"n={n}: stage sizes {[len(x) for x in st]}, result:",
              check(st, [C], 3, [rule1, rule2], K, F) or "all clauses hold")
    print("damaged structures (n=2):")
    z, one, two = (0, 0), (0, 1), (0, 2)

    def bad(name, change):
        st, K, F = build(2)
        change(st, K, F)
        print(f"  {name}:", check(st, [C], 3, [rule1, rule2], K, F) or "NOT REJECTED")
    bad("drop a kept word in round 1", lambda s, K, F: K[0].discard((z, z, z)))
    bad("keep a blocked word in round 1", lambda s, K, F: K[0].add((z, one, z)))
    bad("keep a blocked word in round 2", lambda s, K, F: K[1].add((z, one, z)))
    bad("round 1 uses the identity", lambda s, K, F: F[0].__setitem__(
        1, {(q, x): x for q in s[-1] for x in s[-1]}))
    bad("round 2 uses the shift", lambda s, K, F: F[1].__setitem__(1, dict(F[0][1])))
    bad("a value is missing", lambda s, K, F: F[1][0].pop((z, two)))
    bad("a value leaves the segment", lambda s, K, F: F[1][0].__setitem__((z, two), C))
