# Provenance. Imported 2026-12-31. Source: branch cardinals/full-domain-triples-program, commit 4407ff324c48, path jobs/2026-12-26-full-domain-triples/drafts/check-subtle-step.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Check the local list calculation of F-all-finite-subtleties.md.

A finite linear order tests restrictions, membership and homogeneity only.
There is no finite simulation here of stationarity, the column calculus,
the large cardinal axiom or arithmetic soundness. Python 3, no packages.
"""
from itertools import combinations, product


def subsets(n):
    return tuple(t for m in range(n + 1) for t in combinations(range(n), m))


def lists(n, arity):
    # A subset of the minimum is encoded by its binary characteristic vector.
    domain = tuple(combinations(range(n), arity))
    for values in product(*(range(1 << min(t)) for t in domain)):
        yield dict(zip(domain, values))


def mask(i):
    return (1 << i) - 1


def homogeneous(f, arity, h):
    if arity == 0:
        return True
    entries = [(t[0], f[t]) for t in combinations(h, arity)]
    return all((x ^ y) & mask(min(i, j)) == 0
               for (i, x), (j, y) in combinations(entries, 2))


def update(f, g, arity, y):
    return frozenset(
        b for b in y
        if all(f[t + (b,)] == g[t] & mask(min(t + (b,)))
               for t in combinations(range(b), arity - 1))
    )


def check(k):
    """The small ordinal is k, the large one k+1."""
    all_h = subsets(k)
    totals = []
    for m in range(1, k + 1):
        count = 0
        for big in lists(k + 1, m):
            f = {t: val for t, val in big.items() if k not in t}
            g = {t: big[t + (k,)] for t in combinations(range(k), m - 1)}
            # At m=1, g' at the empty tuple may have the extra bit k.
            # Otherwise, tuples containing k never enter Update up through
            # beta=k, and all queried values are bounded strictly below k.
            for extra in ([False, True] if m == 1 else [False]):
                upper_g = {t: 0 for t in combinations(range(k + 1), m - 1)}
                upper_g.update(g)
                if extra:
                    upper_g[()] |= 1 << k
                for reservoir in all_h:
                    z = update(f, g, m, reservoir)
                    upper_z = update(big, upper_g, m, reservoir + (k,))
                    assert k in upper_z
                    assert upper_z - {k} == z
                    for h in subsets_of(z):
                        if homogeneous(g, m - 1, h):
                            assert homogeneous(f, m, h)
                    count += 1
        totals.append(count)
    return totals


def subsets_of(z):
    carrier = sorted(z)
    for r in range(len(z) + 1):
        yield from combinations(carrier, r)


def negative_controls():
    # No intersection at m=1 would reject k even when old entries agree.
    k = 3
    f1 = {(i,): 0 for i in range(k + 1)}
    g0 = {(): 1 << k}
    assert f1[(k,)] != g0[()]
    assert k in update(f1, g0, 1, (k,))
    # Agreement on the old bit 0 cannot just be discarded.
    assert k not in update(f1, {(): 1}, 1, (k,))
    # Without shrinking the reservoir, homogeneity need not pull back.
    f1[(2,)] = 1
    section = {(): f1[(k,)]}
    assert homogeneous(section, 0, (1, 2))
    assert not homogeneous(f1, 1, (1, 2))
    assert update(f1, section, 1, (1, 2)) == {1}


if __name__ == "__main__":
    counts = check(4)
    print("Instances by arity", counts, "total", sum(counts))
    negative_controls()
    print("All checks passed, including three negative controls.")
