# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/precursors/check-woodin-diagonal.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for woodin-diagonal.md. Run with Python 3.10+ and assertions.

The D boards only read the first digit of a word. Their trees have height
at most two, so we can solve the whole set test without enumerating large
public tables or arbitrary unused coordinates. Other checks are local.
"""
from itertools import combinations, product
from functools import lru_cache


def height(tree):
    return max(map(len, tree))


def path(*edges):
    return frozenset(edges[:j] for j in range(len(edges) + 1))


def inspect(tree, m):
    return frozenset(s for s in tree if max((len(s), *s)) <= m)


def arrow(source, target, m, final):
    """Is there an edge map, respecting the cap on the image at (0,)?"""
    src = inspect(source, m)

    def visit(s, t):
        for child in src:
            if child[:-1] != s or not child:
                continue
            if not any(visit(child, z) for z in target
                       if z and z[:-1] == t and
                       (not final or child != (0,) or z[-1] < m)):
                return False
        return True

    ok = visit((), ())
    if not final:
        assert ok == (height(src) <= height(target))
    return ok


def tree(position, side, digit):
    # A tuple (owner, n, delay, other_label) describes D or H.
    owner, n, delay, other = position
    if side != owner:
        return path(other)
    return path() if digit == n else path(delay, 0)


@lru_cache(None)
def passes(pos, side, own, opposing, m, final):
    return ((not final or own < m) and
            arrow(tree(pos, side, own), tree(pos, 1-side, opposing), m, final))


def set_test(K, side, k, N):
    """Exact for these positions when all edge labels are at most k.

    The inspected source and target are then independent of m >= k.
    Only the terminal caps change, and both are weakest at m=N.
    Any unused initial positions can be repetitions. Conversely each
    possible initial position must admit a valid answer since the challenger
    can put it first. A first answer safe in slot zero can fill any slot.
    """
    assert all(max(p[2:]) <= k for p in K)
    if not K:
        return True
    digits = range(N+1)

    @lru_cache(None)
    def finish(y, middle):
        return any(passes(y, side, v, middle, N, True) for v in digits)

    @lru_cache(None)
    def second(x, w):
        return any(passes(x, side, a, w, N, False)
                   and all(finish(y, a) for y in K) for a in digits)

    for first, x in product(K, repeat=2):
        if not any(passes(first, side, u, 0, N, False) and
                   all(second(x, w) for w in range(u+2)) for u in range(N)):
            return False
    return True


def chain(k, N):
    Z = [(n % 2, n, k, k) for n in range(N+1)]
    bad = [[], []]
    bad[1].append((0,))
    for n in range(1, N+1):
        bad[(n-1) % 2].append((n-1, n))
    bad[N % 2].append((N,))
    for side in range(2):
        for indices in bad[side]:
            assert not set_test(tuple(Z[j] for j in indices), side, k, N)
    # The first player's options are the blue forbidden sets.
    assert len(bad[0]) <= 2**(4*k*k)
    count = 0
    for choices in product(*bad[0]):
        assert any(set(B) <= set(choices) for B in bad[1])
        count += 1
    return sum(map(len, bad)), count


def full_check(K, side, k, N):
    # Independently enumerate all lists and the actual cut on tiny boards.
    def middle(x, w, proposals):
        for a in range(N+1):
            if all(any(all(passes(p, side, b, 0, m, False)
                           for p, b in proposals[:m]) and
                       passes(x, side, a, w, m, False) and
                       any(passes(y, side, v, a, m, True) for v in range(N+1))
                       for m in range(k, N+1)) for y in K):
                return True
        return False
    for plays in product(K, repeat=N):
        for x in K:
            if not any(all(middle(x, w, list(zip(plays, answers)))
                           for w in range(answers[0]+2))
                       for answers in product(range(N), repeat=N)):
                return False
    return True


def prefixes():
    # The correct color has a 0 edge. Its image must witness an error <m.
    total = 0
    for h in range(5):
        for s in product(range(2), repeat=h):
            for a in product(range(2), repeat=5):
                failure = next(l for l in range(1, 6) if a[:l] != s[:l])
                target = frozenset().union(*(path(l, 0) for l in range(1, 6)
                                               if a[:l] != s[:l]))
                for m in range(2, 7):
                    assert arrow(path(0), target, m, True) == (failure < m)
                    if m > h+1:
                        assert not arrow(target, path(0), m, False)
                    total += 1
    return total


def clipping():
    total = 0
    for w in product(range(4), repeat=4):
        for m in (2, 3, 4):
            for side in (0, 1):
                for j, z in enumerate(w):
                    n = max(0, z-1)
                    pos = (side, n, j+1, 0)
                    for digit in range(4):
                        ok = passes(pos, side, digit, 0, m, False)
                        if j < m and ok:
                            assert digit == n and min(z, digit+1) == z
                        total += 1
    return total


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    example = ((0, 2, 0, 0),)
    wins = [set_test(example, side, 2, 4) for side in range(2)]
    assert wins == [True, True]
    print("Constant example, Blue and Red:", wins)
    tiny = [(i, n, 2, 2) for i in (0, 1) for n in range(4)]
    count = 0
    for size in (1, 2):
        for K in combinations(tiny, size):
            for i in (0, 1):
                assert full_check(K, i, 2, 3) == set_test(K, i, 2, 3)
                count += 1
    print("Independent set-test comparisons:", count)
    trials = [chain(k, N) for k in range(2, 6) for N in range(k+1, 13)]
    print("Boards, forbidden sets, Red transversals:", len(trials),
          sum(t[0] for t in trials), sum(t[1] for t in trials))
    print("Prefix tests:", prefixes())
    print("Clipping checks:", clipping())
