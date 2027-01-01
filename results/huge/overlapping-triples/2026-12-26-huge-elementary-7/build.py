# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-7/build.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Construct a candidate certificate from the action of an exponent table.

No claim is made that this algorithm succeeds on every input. The checker
does not import this file or use any assumption about the input table.
"""
from functools import cache


def certify(M, K, lev, G):
    """Return a JSON-compatible dict. Element 0 is e. K includes K_infinity."""
    n = len(K) - 2
    assert n >= 2 and K[-1] == 0 and lev[0] == n + 1
    cuts = set(K)

    def clip(i, x):
        return M[K[i + 1]][x]

    @cache
    def mask(x):
        return tuple(lev[M[x][c]] for c in K if M[x][c])

    @cache
    def first(x):
        return next(i for i in range(n + 1) if clip(i, x) == x)

    @cache
    def prefix(i):
        return sorted(set(M[K[i + 1]]))

    @cache
    def stretches(i):
        # Suppose z fixes all positions below k and sends k to i.
        # A proposed description for z*y stretches the final level of y.
        # Use the last match in lexicographic order on the original indices.
        ans = {}
        for z in prefix(i):
            k = lev[z]
            if k < i and mask(z) == tuple(range(k)) + (i,):
                for y in prefix(k):
                    w = M[z][y]
                    if clip(i - 1, w) != w:
                        ans[w] = (k, y)
        return ans

    pending = [set() for _ in range(n + 1)]

    @cache
    def describe(i, x):
        # Intermediate descriptors refer to the original exponent indices.
        if x in cuts:
            return ('K', lev[x])
        assert i > 0 and first(x) <= i
        v = mask(x)
        a = lev[x]
        if clip(i - 1, x) == x:
            # A newly clipped row can still have a nontrivial binary action
            # above the preceding endpoint. Reserve a virtual label for it.
            if not (first(x) == i - 1 and a < len(v) <= v[a]):
                return ('I', describe(i - 1, x))
        elif len(v) == a + 1 and v[-1] == i:
            return ('S', a)
        elif x in stretches(i):
            k, y = stretches(i)[x]
            return ('E', k, describe(k, y))
        pending[i].add(x)
        return ('Y', x)

    def params(i, x):
        v = mask(x)
        top = v[-1] == i
        t = len(v) - int(top)
        assert 0 < t < i
        return t, v[t - 1], top

    seeds = [(first(x), describe(first(x), x)) for x in G]
    # Closing an active label with source t can require labels that enlarge
    # the source list of an already processed label. Iterate to a fixed point.
    while True:
        old = sum(map(len, pending))
        for i, labels in enumerate(pending):
            for x in sorted(labels):
                t, j, _ = params(i, x)
                describe(i - 1, clip(i - 1, x))
                describe(i, clip(i - 1, x))
                describe(j, clip(j, x))
                for y in sorted(pending[t]):
                    describe(i, M[x][y])
        if old == sum(map(len, pending)):
            break

    ids = [{x: k for k, x in enumerate(sorted(xs))} for xs in pending]

    def encode(i, spec):
        tag = spec[0]
        if tag == 'Y':
            return ids[i][spec[1]]
        if tag == 'I':
            return ['I', encode(i - 1, spec[1])]
        if tag == 'E':
            return ['E', spec[1], encode(spec[1], spec[2])]
        return list(spec)

    def record(i, x):
        t, j, top = params(i, x)
        return dict(a=lev[x], t=t, j=j, top=top,
                    m=encode(j, describe(j, clip(j, x))),
                    b=encode(i - 1, describe(i - 1, clip(i - 1, x))),
                    q=encode(i, describe(i, clip(i - 1, x))),
                    images=[encode(i, describe(i, M[x][y])) for y in ids[t]])

    return dict(stages=[[record(i, x) for x in xs] for i, xs in enumerate(ids)],
                seeds=[[i, encode(i, spec)] for i, spec in seeds])
