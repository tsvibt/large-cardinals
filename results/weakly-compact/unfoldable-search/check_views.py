"""Small checks for README.md in this folder (views and reflections).

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the
direction of Tsvi Benson-Tilsen, on 2027-01-01. Not peer reviewed.
Python 3 standard library only. Run: python3 check_views.py
A view is (i, m, c): i < m, c(x, y) a colour for 0 <= x < y < m.
"""
import random
from itertools import combinations, product


def reflects(v, w, P):
    """Search for f: P u [i,m) -> P u [j,m'), increasing, f = id on P, f(i) = j,
    colours kept."""
    (i, m, c), (j, n, d) = v, w
    f = [(p, p) for p in sorted(P)]
    for a in range(len(f)):
        for b in range(a + 1, len(f)):
            if c(f[a][0], f[b][0]) != d(f[a][1], f[b][1]):
                return False

    def extend(x, low):
        if x == m:
            return True
        for y in ([j] if x == i else range(low, n)):
            if all(c(p, x) == d(q, y) for p, q in f):
                f.append((x, y))
                if extend(x + 1, y + 1):
                    return True
                f.pop()
        return False
    return extend(i, j)


# 1. Theorem 3(a): colour 1 exactly for neighbours, views (i, i+1).
near = lambda x, y: int(y == x + 1)
bad = [(i, j) for j in range(2, 40) for i in range(1, j)
       if reflects((i, i + 1, near), (j, j + 1, near), range(i))]
print("3(a): full reflections between cuts 1..39:", bad)


# 2. Theorem 3(b): the tail of cut i is a cycle with i+3 points.
def cyc(i):
    s = i + 3
    return (i, i + s, lambda x, y: int(x >= i and (y - x == 1 or y - x == s - 1)))


bad = [(i, j) for j in range(1, 8) for i in range(j)
       if reflects(cyc(i), cyc(j), [])]
print("3(b): reflections over the empty set between cuts 0..7:", bad)


# 3. Theorem 4: the greedy construction on random families with n = 2^r * M.
def rand_view(i, k, t, rng):
    memo = {}

    def c(x, y):
        if (x, y) not in memo:
            memo[x, y] = rng.randrange(k)
        return memo[x, y]
    return (i, i + rng.randint(1, t), c)


def code(v, P):
    i, m, c = v
    pts = list(P) + list(range(i, m))
    return (m - i, tuple(c(x, y) for x, y in combinations(pts, 2)))


def largest(views, R, P):
    cl = {}
    for i in R:
        cl.setdefault(code(views[i], P), []).append(i)
    return max(cl.values(), key=len)


rng = random.Random(1)
for k, t, r, runs in [(2, 2, 2, 200), (2, 1, 3, 200), (3, 1, 2, 200), (2, 2, 3, 20), (2, 1, 4, 50)]:
    M = t * k ** ((r + t - 1) * (r + t - 2) // 2)
    n = 2 ** r * M
    good = 0
    for _ in range(runs):
        views = [rand_view(i, k, t, rng) for i in range(n)]
        R, H = largest(views, range(n), []), []
        while len(H) < r:
            H.append(R[0])
            if len(H) < r:
                R = largest(views, R[1:], H)
        good += all(reflects(views[H[a]], views[H[b]], H[:a])
                    for a in range(r) for b in range(a + 1, r))
    print(f"Theorem 4: k={k} t={t} r={r} M={M} n={n}: {good} of {runs} random families")


# 4. The exact threshold for k=2, t=1, r=3: all families, all colours.
def always(n):
    pairs = [(i, x, y) for i in range(n) for x, y in combinations(range(i + 1), 2)]
    for cols in product((0, 1), repeat=len(pairs)):
        tab = dict(zip(pairs, cols))
        vs = [(i, i + 1, lambda x, y, i=i: tab[i, x, y]) for i in range(n)]
        if not any(all(reflects(vs[H[a]], vs[H[b]], H[:a])
                       for a in range(3) for b in range(a + 1, 3))
                   for H in combinations(range(n), 3)):
            return False
    return True


print("k=2 t=1 r=3: n=3 suffices:", always(3), "; n=4 suffices:", always(4))
