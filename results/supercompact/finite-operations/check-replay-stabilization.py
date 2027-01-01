# Provenance. Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/check-replay-stabilization.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for replay-after-stabilization.md. Run with Python 3.10+.

No packages are needed. The universal first-step check uses the exact finite
basis of order types described in the note, not a sample of operators.
"""
from itertools import combinations, product


def height(x):
    return max(x)


def top(D):
    return {x: height(x) for x in D}


def square(X):
    return set(product(X, repeat=2))


def transport(x, shift):
    return tuple(shift[j] for j in x)


def failures(f, shift):
    """Graph-inclusion failures for a shift with domain [0,len(shift))."""
    assert all(a < b for a, b in zip(shift, shift[1:]))
    miss = []
    for x, value in sorted(f.items()):
        if height(x) < len(shift):
            y = transport(x, shift)
            if f.get(y) != shift[value]:
                miss.append((x, y, shift[value], f.get(y)))
    return miss


def check_operator(operator, N):
    """Exhaust all binary partial maps and elementary graph extensions."""
    keys = sorted(square(range(N)))
    by_lower = {}
    graph = {}
    by_type = {}
    for row in product(*(range(-1, height(x)+1) for x in keys)):
        f = {x: v for x, v in zip(keys, row) if v >= 0}
        result = operator(f)
        assert f.keys() == result.keys()
        graph[tuple(f.items())] = result
        letters = sorted(set(f.values()) | {i for x in f for i in x})
        rename = {v: i for i, v in enumerate(letters)}
        for x, v in result.items():
            assert 0 <= v <= height(x) and v in rename
            low = tuple((y, u) for y, u in f.items() if height(y) < height(x))
            assert by_lower.setdefault((x, low), v) == v
        def compress(m):
            return tuple((transport(x, rename), rename[y]) for x, y in m.items())
        assert by_type.setdefault(compress(f), compress(result)) == compress(result)
    for edges, values in graph.items():
        for pos in range(len(edges)):
            sub = graph[edges[:pos]+edges[pos+1:]]
            assert all(values[x] <= v for x, v in sub.items())
        for x, v in values.items():
            assert any(graph[part][x] == v for b in (1, 2)
                       for part in combinations(edges, b) if x in dict(part))
        out = dict(edges)
        for _ in range(N):
            out = graph[tuple(out.items())]
        assert graph[tuple(out.items())] == out
    return len(graph)


def example(f, case):
    result = {}
    for u, v in f:
        y = max(u, v)
        if u == v:
            y = min([v] + [i for i, j in f if i == j and i < v])
        if u < v and case == 1:
            y = min([v] + [i for i, j in f if u < i == j < v and f[i, j] < i])
        if u < v and case == 2 and f.get((u, u)) == u:
            y = u
        result[u, v] = y
    return result


def two_steps(f):
    """Rising keys detect an interior edge, falling keys relay that bit."""
    out = {}
    for u, v in f:
        out[u, v] = max(u, v)
        if u < v and any(u < i < j < v for i, j in f):
            out[u, v] = u
        if u > v and any(i == v and v < j < u and value < j
                         for (i, j), value in f.items()):
            out[u, v] = v
    return out


def pattern(word):
    relabel = {v: i for i, v in enumerate(sorted(set(word)))}
    return tuple(relabel[v] for v in word)


def first_step_signature(D, x):
    """For each lower-key type, minima of all four coordinate projections.

    On the top input, a width-two operator at x is the minimum of the
    default (a coordinate of x) and all its two-entry restrictions.
    The latter each select a coordinate of (x,y) by order type.
    """
    out = {}
    for y in D:
        if height(y) < height(x):
            key = pattern(x + y)
            previous = out.setdefault(key, x + y)
            out[key] = tuple(map(min, previous, x+y))
    return out


def first_step_universal(D, shifts):
    signatures = {x: first_step_signature(D, x) for x in D}
    comparisons = 0
    for s in shifts:
        assert all(a < b for a, b in zip(s, s[1:]))
        for x in D:
            if height(x) >= len(s):
                continue
            translated = {key: transport(value, s)
                          for key, value in signatures[x].items()}
            assert translated == signatures[transport(x, s)]
            comparisons += 1
    return comparisons


def small_board():
    D = set()
    for start in (0, 3, 6, 9):
        D.update(square(range(start, start+3)))
    for u in range(12):
        D.update(square([0, u]))
    D.update(square([3, 6, 9]))
    return D, [tuple(j if j < a else j+3 for j in range(9)) for a in (3, 6)]


def lower_bound(width):
    """Enumerate integer consequences of the proven interval inequalities."""
    triples = []
    for a, b, c in combinations(range(4*width+1), 3):
        if a >= width and b-a >= width and c-b >= b-a:
            triples.append((2*c-b, (a, b, c)))
    return min(triples)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that the checks are enabled")
    first = lambda f: example(f, 1)
    second = lambda f: example(f, 2)
    for op in (first, second, two_steps):
        count = check_operator(op, 3)
        print("Fully verified an example on", count, "partial input maps")
    start = top(square(range(3)))
    assert not failures(first(start), (0, 2))
    fail = failures(first(first(start)), (0, 2))
    assert ((0, 1), (0, 2), 2, 1) in fail
    print("Failure on step two:", fail)
    f = top({(1, 1), (1, 2)})
    g = dict(f)
    g[0, 0] = 0
    assert (second(second(f))[1, 2], second(second(g))[1, 2]) == (1, 2)
    print("Order law fails under squaring as predicted")
    D, shifts = small_board()
    assert square([3, 6, 9]) <= D and all((i, i) in D for i in range(12))
    checks = first_step_universal(D, shifts)
    print("12-letter domain:", len(D), "keys,", checks, "universal first-step comparisons")
    f1 = two_steps(top(D))
    f2 = two_steps(f1)
    assert all(not failures(f1, s) for s in shifts)
    assert two_steps(f2) == f2
    assert ((6, 3), (9, 3), 9, 3) in failures(f2, shifts[1])
    print("The 12-letter example fails after two steps at (6,3) -> (9,3)")
    assert lower_bound(3) == (12, (3, 6, 9))
    assert lower_bound(4) == (16, (4, 8, 12))
