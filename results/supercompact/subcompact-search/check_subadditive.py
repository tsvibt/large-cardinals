#!/usr/bin/env python3
"""Small checks for README.md in this folder.

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the
direction of Tsvi Benson-Tilsen, on 2027-01-01. Not peer reviewed.
Standard library only. Run: python3 check_subadditive.py
"""
import sys, time
sys.setrecursionlimit(10000)


def subadditive(x, y, z):
    """x = c(a,b), y = c(b,c), z = c(a,c) for a < b < c."""
    return z <= max(x, y) and x <= max(z, y)


# 1. Exhaustive search, one new top point b at a time.
# kind "hom": colours 0..r-1, no homogeneous k-set.
# kind "min": c(a,b) <= a on {1,...,N}, no min-homogeneous k-set.
def longest(kind, k, r=None, limit=60.0):
    """Largest N with a good colouring, and whether the search was complete."""
    best, t0, complete = 0, time.time(), True
    c = {}

    def bad_sets(b):
        """Is there a forbidden k-set with largest element b?"""
        def go(s, cand):
            if len(s) == k - 1:
                return True
            for i, a in enumerate(cand):          # a goes below min(s)
                v = c[a, b]
                if kind == "hom":
                    ok = (not s or v == c[s[0], b]) and all(c[a, x] == v for x in s)
                else:
                    ok = all(c[a, x] == v for x in s)
                if ok and go([a] + s, cand[:i]):
                    return True
            return False
        return go([], list(range(1, b)))

    def extend(b):
        nonlocal best, complete
        best = max(best, b - 1)
        def fill(a):                               # choose c(a,b), a = b-1,...,1
            nonlocal complete
            if time.time() - t0 > limit:
                complete = False
                return
            if a == 0:
                if not bad_sets(b):
                    extend(b + 1)
                return
            for v in range(r if kind == "hom" else a + 1):
                if all(subadditive(c[a, m], c[m, b], v) for m in range(a + 1, b)):
                    c[a, b] = v
                    fill(a - 1)
                    del c[a, b]
        fill(b - 1)
    extend(1)
    return best, complete


# 2. The block colouring of section 4.
def build(K, m, cap):
    """Colour on [m, min(E_K(m), cap)); returns (colour dict, points, end).
    The block is complete if end < cap; otherwise it was cut off at cap."""
    c = {}
    q = lambda a: a // K

    def block(j, s):
        """List of the points of I_j(s) below cap, and E_j(s)."""
        if j == 0:
            return [s], s + 1
        pts, start = [], s
        for i in range(q(s)):
            if start >= cap:
                break
            new, end = block(j - 1, start)
            for a in pts:
                for b in new:
                    c[a, b] = (j - 1) * q(a) + i
            pts, start = pts + new, end
        return pts, start
    pts, end = block(K, m)
    return c, pts, end


def max_minhom(c, pts):
    best = 0
    def go(size, cand):
        nonlocal best
        best = max(best, size)
        if size + len(cand) <= best:
            return
        for i, a in enumerate(cand):
            if size + len(cand) - i <= best:
                return
            rest = cand[i + 1:]
            for v in {c[a, b] for b in rest}:
                go(size + 1, [b for b in rest if c[a, b] == v])
            best = max(best, size + 1)
    go(0, pts)
    return best


if __name__ == "__main__":
    for r, k in [(1, 3), (1, 4), (2, 3), (2, 4), (3, 3)]:
        b, done = longest("hom", k, r)
        print(f"r={r} colours, no homogeneous {k}-set: longest N = {b}, "
              f"(k-1)^r = {(k-1)**r}, search complete: {done}", flush=True)
    for k in (2, 3, 4):
        b, done = longest("min", k)
        print(f"c(a,b) <= a, no min-homogeneous {k}-set: longest N found = {b}, "
              f"search complete: {done}", flush=True)
    for K, m, cap in [(2, 4, 200), (2, 10, 90), (2, 40, 110), (3, 6, 200),
                      (3, 9, 120), (4, 8, 200), (4, 12, 90)]:
        c, pts, end = build(K, m, cap)
        n = len(pts)
        reg = all(c[a, b] <= a for a, b in c)
        sub = all(subadditive(c[a, b], c[b, d], c[a, d])
                  for i, a in enumerate(pts) for u, b in enumerate(pts[i+1:], i+1)
                  for d in pts[u+1:])
        print(f"K={K} start={m}: {n} points, block {'finished' if end < cap else 'cut off'}"
              f", c(a,b)<=a: {reg}, subadditive: {sub}, "
              f"largest min-homogeneous set {max_minhom(c, pts)} (bound {K+1})", flush=True)
