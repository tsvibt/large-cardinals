# Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the
# direction of Tsvi Benson-Tilsen, on 2027-01-01. Status: draft. Not peer reviewed.
"""Checks for README.md in this folder. Standard library only.
Run: python3 check_small_traces.py

1. Runs the construction of Theorem 1 (traces of length 0, 1 and b) for some
   stages and tests the row law and the promised witnesses.
   Later rows are only sampled, and rows with more than 400 members are skipped.
2. Runs the construction of Theorem 3 (traces of length 0, k and b) in random
   orders for k = 1 to 4 and tests every row and every property of the places.
3. Tests Lemma 3 (deleting the first m indices) on random finite tables.
4. Finds the least table in which both 1 and 2 survive one round.

Changed on 2027-01-01 after two readings of README.md: item 2 is new, and the
number of Lemma 3 was wrong.
"""
import random
from itertools import combinations

if not __debug__:
    raise RuntimeError("Enable assertions")


def entry(S, y, x):
    s = S[y]
    if x < len(s):
        return s[x]
    if x == len(s):
        return y
    return least_missing(s)


def least_missing(s):
    for i, v in enumerate(s):
        if v != i:
            return i
    return len(s)


def row_ok(S, y):
    """The row law for outer row y. It uses rows 0..y only."""
    s = S[y]
    assert list(s) == sorted(set(s)) and all(0 <= v < y for v in s)
    return all(entry(S, y, entry(S, x, z)) == entry(S, s[x], s[z])
               for x in range(len(s)) for z in range(len(s)))


def has_trace(S, y, a, b):
    s = S[y]
    return len(s) == b and [i for i in s if i <= b] == list(range(a))


def add_full(S, b):
    """New last row with trace [0,b) at size b."""
    return S + [tuple(range(b))]


def add_empty(S, b):
    """Shift a copy of the table on [0,b) past the end, then add the row."""
    M = len(S)
    new = [tuple(range(M)) + tuple(M + i for i in S[x]) for x in range(b)]
    return S + new + [tuple(range(M, M + b))]


def add_one(S, b):
    """New row with trace [0,1) at size b >= 2, by filling the gaps after Z."""
    assert 2 <= b < len(S)
    M = len(S)
    Z, todo = {0}, [0]
    while todo:
        i = todo.pop()
        for z in range(b):
            if i < len(S[z]) < z and S[z][i] not in Z:
                Z.add(S[z][i])
                todo.append(S[z][i])
    assert all(len(S[i]) == i for i in Z)          # all of Z is inactive
    points = []
    for i in range(b):
        points.append((i, 0))
        if i in Z:
            points += [(i, u) for u in range(1, M)]
    num = {q: k for k, q in enumerate(points)}
    T = []
    for (i, u) in points:
        here = num[i, u]
        if u == 0:
            if len(S[i]) == i:
                T.append(tuple(range(here)))
            else:
                d = num[len(S[i]), 0]
                T.append(tuple(num[S[i][j], v] for (j, v) in points[:d]))
        else:
            base = num[i, 0]
            if len(S[u]) == u:
                T.append(tuple(range(here)))
            else:
                T.append(tuple(range(base)) + tuple(num[i, v] for v in S[u]))
    assert T[:M] == S
    return T + [tuple(num[i, 0] for i in range(b))]


def add_block(S, E, k, b):
    """New row with trace [0,k) at size b > k. E is the set of places."""
    assert k < b < len(S)
    M = len(S)
    Z = {e for e in E if e + k <= b}
    points = []
    for x in range(b):
        points.append(("bar", x))
        if x - k + 1 in Z:
            points += [(x - k + 1, u) for u in range(k, M)]
    num = {q: i for i, q in enumerate(points)}
    assert len(num) == len(points) == b + len(Z) * (M - k)

    def at(e, u):
        return num["bar", e + u] if u < k else num[e, u]
    T = []
    for (e, u) in points:
        here = len(T)
        if e == "bar":
            x = u
            if len(S[x]) == x:
                T.append(tuple(range(here)))
            else:
                row = []
                for (f, v) in points[:num["bar", len(S[x])]]:
                    row.append(num["bar", S[x][v]] if f == "bar"
                               else num[S[x][f], v])
                T.append(tuple(row))
        elif len(S[u]) == u:
            T.append(tuple(range(here)))
        else:
            T.append(tuple(range(at(e, 0))) + tuple(at(e, v) for v in S[u]))
    assert T[:M] == S
    return T + [tuple(num["bar", x] for x in range(b))], \
        {at(e, f) for e in Z for f in E}


def places_ok(S, E, k):
    """Conditions (i) and (ii) on the set of places in Theorem 3."""
    es = sorted(E)
    assert es[0] == 0 and es[-1] + k <= len(S)
    assert all(f - e >= k for e, f in zip(es, es[1:]))
    assert all(len(S[e + i]) == e + i for e in es for i in range(k))
    for z, s in enumerate(S):
        if len(s) < z:
            for e in es:
                if e + k <= len(s):
                    assert s[e] in E
                    assert all(s[e + i] == s[e] + i for i in range(k))
    return True


def part_blocks():
    """Theorem 3 in random orders, every row and every place checked."""
    random.seed(4)
    for k in range(1, 5):
        total = blocks = 0
        for _ in range(250):
            S, E = [tuple(range(i)) for i in range(k + 1)], {0}
            for _ in range(8):
                b = random.randrange(1, min(len(S) - 1, k + 6) + 1)
                a = random.choice([0, b] + [k] * 2 * (b > k))
                if a == b:
                    T, F = add_full(S, b), E
                elif a == 0:
                    T = add_empty(S, b)
                    F = E | {len(S) + e for e in E if e + k <= b}
                else:
                    T, F = add_block(S, E, k, b)
                if len(T) > 140:
                    continue
                assert T[:len(S)] == S and has_trace(T, len(T) - 1, a, b)
                assert all(row_ok(T, y) for y in range(len(S), len(T)))
                assert places_ok(T, F, k)
                S, E = T, F
                total += 1
                blocks += a == k < b
        print("  k =", k, "- steps:", total, "- with trace length k:", blocks)


def part1():
    S = [(), (0,)]
    checked = 0
    jobs = [(a, b) for b in range(1, 5) for a in sorted({0, 1, b})]
    random.seed(1)
    jobs += [None] * 6
    for job in jobs:
        if job is None:
            b = random.randrange(5, 12)
            job = (random.choice([0, 1, b]), b)
        a, b = job
        if a == b:
            S = add_full(S, b)
        elif a == 0:
            S = add_empty(S, b)
        else:
            S = add_one(S, b)
        assert has_trace(S, len(S) - 1, a, b)
        top = min(len(S), 260)
        for y in range(checked, top):
            assert row_ok(S, y), y
        checked = max(checked, top)
        for y in random.sample(range(len(S)), min(len(S), 12)) + [len(S) - 1]:
            if len(S[y]) <= 400:
                assert row_ok(S, y)
        print("  trace length", a, "at size", b, "-> table through", len(S) - 1)
        if len(S) > 30000:
            break
    print("  rows checked completely: 0 to", checked - 1)


def part1_random():
    """Random orders of short constructions, every row checked."""
    random.seed(2)
    total = 0
    for _ in range(300):
        S = [(), random.choice([(), (0,)])]
        for _ in range(7):
            b = random.randrange(1, min(len(S) - 1, 7) + 1)
            a = random.choice(sorted({0, 1, b}))
            T = (add_full if a == b else add_empty if a == 0 else add_one)(S, b)
            if len(T) > 130:
                continue
            assert T[:len(S)] == S and has_trace(T, len(T) - 1, a, b)
            assert all(row_ok(T, y) for y in range(len(S), len(T)))
            S = T
            total += 1
    print("  random steps with every row checked:", total)


def random_table(n):
    S = [()]
    while len(S) < n:
        y = len(S)
        for _ in range(200):
            s = tuple(i for i in range(y) if random.random() < .5)
            if row_ok(S + [s], y):
                break
        else:
            s = tuple(range(y))
        S.append(s)
    return S


def part2():
    random.seed(3)
    for _ in range(3000):
        S = random_table(random.randrange(4, 11))
        for m in range(1, len(S)):
            T = []
            for y in range(m, len(S)):
                s = S[y]
                if least_missing(s) < m or len(s) == y:
                    T.append(tuple(range(y - m)))
                else:
                    T.append(tuple(s[x] - m for x in range(m, len(s))))
            assert all(row_ok(T, y) for y in range(len(T)))
            for y in range(m, len(S)):
                b = len(S[y])
                for a in range(m, b + 1):
                    if b > m and b < y and has_trace(S, y, a, b):
                        assert has_trace(T, y - m, a - m, b - m)
    print("  random tables tested: 3000, all m")


def part3():
    want = {(0, 1), (1, 1), (0, 2), (1, 2), (2, 2)}
    example = [(), (0,), (0,), (0, 1, 2), (0, 1, 2, 3), (3,), (0, 1), (0, 3), (3, 4)]
    assert all(row_ok(example, y) for y in range(9))
    assert all(any(has_trace(example, y, a, b) for y in range(9)) for a, b in want)

    def search(S, N, missing):
        y = len(S)
        if not missing:
            return S
        if y > N or len(missing) > N + 1 - y:
            return None
        sets = [s for k in (1, 2) for s in combinations(range(y), k)]
        sets += [s for k in range(y + 1) if k not in (1, 2)
                 for s in combinations(range(y), k)]
        for s in sets:
            if row_ok(S + [s], y):
                left = {q for q in missing if not has_trace(S + [s], y, *q)}
                r = search(S + [s], N, left)
                if r:
                    return r
        return None
    for N in range(4, 9):
        r = search([()], N, want)
        print("  through", N, ":", "none" if r is None else r)
        if r:
            break


if __name__ == "__main__":
    print("Theorem 1, one long run")
    part1()
    print("Theorem 1, random short runs")
    part1_random()
    print("Theorem 3, random short runs, every row and place checked")
    part_blocks()
    print("Lemma 3")
    part2()
    print("Least table for sizes 1 and 2")
    part3()
