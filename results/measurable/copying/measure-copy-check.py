# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/measure-copy-check.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Reference checker for the ordered-graph copying principle.

A graph is specified by a list of left-neighbour sets. Vertex numbers start
at zero. stages[t] lists all vertices available by stage t. A formal top is
assigned number len(left). No search for large witnesses is attempted.
"""
from functools import lru_cache
from itertools import combinations
from collections import defaultdict


def nonempty_subsets(vertices):
    values = sorted(vertices)
    for size in range(1, len(values) + 1):
        yield from combinations(values, size)


def check(left, stages, h, *, mode="moving", report=False):
    """mode is moving, fixed, or none. It only affects ordinary pairs."""
    if mode not in ("moving", "fixed", "none"):
        raise ValueError(mode)
    L = tuple(frozenset(v) for v in left)
    X = tuple(frozenset(v) for v in stages)
    top = len(L)
    n = len(X) - 3
    if n < 1 or not 0 < h < top or X[0] != {0, h}:
        return False
    if X[-1] != frozenset(range(top)) or not all(a <= b for a, b in zip(X, X[1:])):
        return False
    if any(any(y < 0 or y >= x for y in L[x]) for x in range(top)):
        return False
    for i in range(n + 1):
        initial = X[i] & set(range(h))
        if initial != set(range(len(initial))) or (i and initial <= X[i-1]):
            return False

    @lru_cache(None)
    def col(t, x):
        return L[x] & X[t]

    @lru_cache(None)
    def signature(t, depth, points):
        base = tuple(((a > b) - (a < b), min(a, b) in L[max(a, b)])
                     for a, b in combinations(points, 2))
        if depth == 0:
            return base
        return base, frozenset(signature(t+1, depth-1, points+(z,)) for z in X[t+1])

    # Indexing by trace also verifies the distinctness requirement.
    codes = []
    for t in range(n):
        table = {col(t+2, v): v for v in X[t+1]}
        if len(table) != len(X[t+1]):
            return False
        codes.append(table)

    @lru_cache(None)
    def blocks(t, S):
        result = []
        for d in range(1, n-t+1):
            classes = defaultdict(set)
            for x in X[t+2]:
                classes[signature(t+2, d, S+(x,))].add(x)
            for group in classes.values():
                low = all(y <= S[-1] for x in group for y in col(t+3, x))
                result.append((frozenset(group), low))
        return result

    @lru_cache(None)
    def F(t, A):
        out = set()
        for S in nonempty_subsets(A):
            for group, low in blocks(t, S):
                out.add(min(group))
                if low:
                    for a in A:
                        out.add(codes[t][col(t+2, a) | group])  # must exist
        return frozenset(out)

    try:
        for t in range(n):
            for i in range(t+1):
                if not F(t, X[i]) <= X[i+1]:
                    return False
    except KeyError:
        return False

    @lru_cache(None)
    def questions(i, t, cutoff):
        out = set(F(t, X[i]))
        for x in X[t]:
            if x < cutoff:
                out.update(F(t, X[i] | {x}))
        return frozenset(out)

    def copies(i, b, u, p):
        if p >= b:
            return False
        cutoff = p if b == top or mode == 'moving' else (h if mode == 'fixed' else 0)
        for t in range(i, n):
            for z in questions(i, t, cutoff):
                if (z in L[p]) != (z < b):
                    return False
                if (z in L[u]) != (p in L[z] and all(x < b for x in col(t+2, z))):
                    return False
        return True

    def pairs(i):
        return {(x, y) for x in X[i] for y in X[i]} | {(top, 0)}

    R = pairs(n)
    for i in reversed(range(n)):
        positions = {p for p, v in R if p < top}
        R = {(b, u) for b, u in pairs(i) & R
             if any(copies(i, b, u, p) for p in positions)}
        if report:
            print('stage', i, 'live pairs', sorted(R))
            print('top copies', sorted(p for p in positions if copies(i, top, 0, p)))
    return (top, 0) in R


def small_example():
    # Twelve vertices. 3 and 11 are reserved for the last stage.
    left = [set(), {0}, {0, 1}, {0, 1, 2}, {1, 3}, {2, 3},
            {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}]
    left.extend(set(range(j)) for j in (9, 10, 11))
    earlier = set(range(11)) - {3}
    return left, [{0, 2}, earlier, earlier, set(range(12))], 2


if __name__ == "__main__":
    graph, stages, marker = small_example()
    print('vertices', len(graph), 'stage sizes', list(map(len, stages)))
    for mode in ('moving', 'fixed', 'none'):
        assert check(graph, stages, marker, mode=mode, report=(mode == 'moving'))
    assert not check(graph, [stages[0], stages[0], *stages[2:]], marker)
    broken = [set(c) for c in graph]
    broken[4] = broken[5]
    assert not check(broken, stages, marker)
    # The copy test alone now fails if its sole possible answer loses an edge.
    missing = [set(c) for c in graph]
    missing[10].remove(4)
    assert not check(missing, stages, marker)
    print("Example accepted. Three perturbed examples rejected.")
