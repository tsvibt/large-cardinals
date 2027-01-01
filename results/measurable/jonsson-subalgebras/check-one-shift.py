#!/usr/bin/env python3
"""Two small finite checks for README.md in this folder.

Written by Anthropic Claude (model claude-opus-5-6), an AI system, 2027-01-01.
Changed the same day after two reports: the map of Full Shift is searched too,
and the rules in part 2 may accept patterns with any number of values.
Not peer reviewed. Plain standard library, fixed random seed.

Part 1. One-coordinate boards with one lower witness: all 256 rules, least
        number of points for which Closed Shift holds, and the same for
        Full Shift.
Part 2. The reduction of Theorem 3 (one shift gives regressive regularity),
        on random finite closed boards: whenever the shift condition holds for
        the combined rule, the points b_1 < ... < b_m must be regularly placed.
        This tests the bookkeeping of the proof. It is not evidence about
        strength.
"""
import itertools, random, sys, time


def pattern(seq):
    ranks = {v: i for i, v in enumerate(sorted(set(seq)))}
    return tuple(ranks[v] for v in seq)


# ---------------------------------------------------------------- part 1
def part1():
    # x is above everything, so a rule is a set of patterns of (z, y, s(y))
    pats = sorted({pattern(q) for q in itertools.product(range(3), repeat=3)
                   if q[2] <= q[1]})
    assert len(pats) == 8

    def scores(rule, n):
        s = []
        for x in range(n):
            s.append(next((z for z in range(x)
                           if any(pattern((z, y, s[y])) in rule
                                  for y in range(x))), x))
        return s

    def shift(s, e):
        """The forced map on the closure of [0,e0) and e0..e_{p-1}, or None."""
        j = {z: z for z in range(e[0])}
        todo = list(zip(e, e[1:]))
        while todo:
            a, b = todo.pop()
            if a in j:
                if j[a] != b:
                    return None
                continue
            j[a] = b
            todo.append((s[a], s[b]))
        keys = sorted(j)
        if any(j[a] >= j[b] for a, b in zip(keys, keys[1:])):
            return None
        return j

    def full_shift(s, e):
        """Is there a map as in Full Shift, defined on every point below e_p?"""
        nxt, inv = dict(zip(e, e[1:])), set(e[1:])

        def extend(z, j):
            if z == e[-1]:
                return True
            if z < e[0]:
                choices = [z]
            elif z in nxt:
                choices = [nxt[z]]
            else:
                choices = [v for v in range(j[z - 1] + 1, len(s))
                           if v not in inv]
            for v in choices:
                if (z == 0 or v > j[z - 1]):
                    j[z] = v
                    if s[v] == j[s[z]] and extend(z + 1, j):
                        return True
                    del j[z]
            return False
        return extend(0, {})

    tests = (("Closed Shift", shift), ("Full Shift", full_shift))
    for (name, test), p in itertools.product(tests, (1, 2, 3)):
        hist = {}
        for mask in range(256):
            rule = {q for i, q in enumerate(pats) if mask >> i & 1}
            for n in range(p + 1, 14):
                s = scores(rule, n)
                if any(test(s, e) for e in
                       itertools.combinations(range(n), p + 1)):
                    break
            else:
                n = None
            hist[n] = hist.get(n, 0) + 1
        print("part 1: %s, p=%d, least number of points -> number of rules: %s"
              % (name, p, sorted(hist.items(), key=str)))


# ---------------------------------------------------------------- part 2
def types(k):
    """Order types of k-tuples, as (q, map from positions to 1..q)."""
    return [(max(t) + 1, t) for t in itertools.product(range(k), repeat=k)
            if set(t) == set(range(max(t) + 1))]


def combined_scores(A, points, k, m, rule):
    """Scores of the rule D' of section 5 on a closed board A of (k+m)-tuples."""
    K, s, TY = k + m, {}, types(k)
    code = lambda x: x + (max(x),) * (K - k)
    f = lambda x: s[code(x)]
    basecodes = [x for x in itertools.product(points, repeat=k) if code(x) in A]

    def good(w, z, i):
        b = []
        for l in range(1, i):
            head = z[:k + l]
            b.append(s[head + (head[-1],) * (K - k - l)])
        if any(u >= v for u, v in zip(b, b[1:])) or (b and b[-1] >= w):
            return False
        for q, t in TY:
            c = f(tuple(z[a] for a in t))
            if c < z[0] and not c < w:
                return False
            for h in range(0, min(i - 1, q - 1) + 1):
                for I in itertools.combinations(b, h):
                    u = I + (w,) + z[:q - h - 1]
                    x = tuple(u[a] for a in t)
                    if code(x) not in A:
                        return False
                    v = f(x)
                    if (v != c) if c < z[0] else (v < u[0]):
                        return False
        return True

    for x in sorted(A, key=max):
        top, val = max(x), max(x)
        if all(a == max(x[:k]) for a in x[k:]):
            y0 = x[:k]
            low = [y for y in basecodes if max(y) < top]
            for z in points:
                if z >= top:
                    break
                if any(pattern(y0 + (z,) + y + (f(y),)) in rule for y in low):
                    val = z
                    break
        else:
            n = len(set(x))
            if n > k and all(a < b for a, b in zip(x[:n], x[1:n])) \
                    and all(a == x[n - 1] for a in x[n:]):
                for w in points:
                    if w >= x[0]:
                        break
                    if good(w, x[:n], n - k):
                        val = w
                        break
        s[x] = val
    return s, code


def part2(k, m, npts, trials, rng):
    K = k + m
    TY = types(k)
    allp = sorted({pattern(q) for q in itertools.product(range(2*k+2), repeat=2*k+2)
                   if max(q[k:2*k+1]) < max(q[:k]) and q[-1] <= max(q[k+1:2*k+1])})
    held = nontrivial = moved = 0
    for _ in range(trials):
        points = list(range(npts))
        e = sorted(rng.sample(range(1, npts), K + 1))
        facets = [frozenset(c) for c in itertools.combinations(e, K)]
        dens = rng.random()
        facets += [frozenset(c) for c in itertools.combinations(points, K)
                   if rng.random() < dens]
        facets += [frozenset([a]) for a in points]
        A = set()
        for F in facets:
            A.update(itertools.product(sorted(F), repeat=K))
        r = rng.random()
        rule = {q for q in allp if rng.random() < r * r}
        s, code = combined_scores(A, points, k, m, rule)
        nxt = dict(zip(e, e[1:]))
        ok = True
        for x in itertools.product(e[:-1], repeat=K):
            a, b = s[x], s[tuple(nxt[c] for c in x)]
            if not ((a < e[0] and a == b) or (a >= e[0] and b >= e[1])):
                ok = False
                break
        if not ok:
            continue
        held += 1
        b = [s[tuple(e[:k + i]) + (e[k + i - 1],) * (m - i)]
             for i in range(1, m + 1)]
        assert all(u < v for u, v in zip(b, b[1:])) and b[-1] < e[0]
        for q, t in TY:
            vals = []
            for u in itertools.combinations(b, q):
                x = code(tuple(u[a] for a in t))
                assert x in A
                vals.append((s[x], u[0]))
            c = s[code(tuple(e[a] for a in t))]
            if c < e[0]:
                assert all(v == c and c < b[0] for v, _ in vals)
                nontrivial += bool(vals)
            else:
                assert all(v >= mn for v, mn in vals)
        moved += b != list(range(m))
    print("part 2: k=%d m=%d points=%d: %d boards, shift condition held on %d, "
          "b_1..b_m regular on all of them; regressive types met %d times, "
          "b differs from 0..m-1 on %d" % (k, m, npts, trials, held,
                                           nontrivial, moved))


if __name__ == "__main__":
    t0 = time.time()
    part1()
    rng = random.Random(20270101)
    part2(1, 1, 7, 20000, rng)
    part2(1, 2, 7, 6000, rng)
    part2(1, 3, 8, 300, rng)
    part2(2, 1, 7, 3000, rng)
    part2(2, 2, 8, 200, rng)
    print("seconds: %.0f" % (time.time() - t0), file=sys.stderr)
