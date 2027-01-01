# Provenance. Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/check-DD-least-landing.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Companion to DD-least-landing.md. Python 3.10+, no dependencies.

Exhaustively check the local inverse implications, including a possible
second preimage, and the prefix repair with those implications in force.
Based on check-DD-prefixes.py. No finite test verifies the ordinal proof.
"""
from functools import cache
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run without -O")


def all_masks(s):
    return [a for n in range(s+1) for a in combinations(range(s), n)]


def val(a, i, s):
    return a[i] if i < len(a) else s


@cache
def delta(a):
    return next((i for i, v in enumerate(a) if i != v), len(a))


@cache
def clip(a, t):
    return tuple(i for i in a if i < t)


def exception(a, b, s):
    return delta(b) < delta(a) and val(a, val(b, delta(a), s), s) == s


@cache
def strict_preimages(a,x):
    chain = [x]
    while x in a and a.index(x) < x:
        x = a.index(x)
        chain.append(x)
    return tuple(chain)


@cache
def inv(a, x):
    return next((i for i,y in enumerate(a) if y >= x), len(a))


@cache
def inverse_rules(a,b,d,s,x):
    if x >= len(a):
        return True
    i = inv(b,x)
    # (3) uses existence of a visible output at least x.
    if i < len(b) and val(a,delta(a),s) <= x < a[i] and val(d,x,s) >= a[x]:
        return False
    # (4) and (5)
    t = inv(a,x)
    shared = a[t] == val(b,t,s) == x
    if (val(d,x,s) == a[x]) != shared:
        return False
    if shared and x in d:
        y = d.index(x)
        return any(u == y and v == t for u,v in zip(a,b))
    return True


def permitted(a, b, d, s, X):
    def f(a, i):
        return val(a, i, s)
    if delta(d) != f(a, delta(b)):
        return False
    last = max((i for i in X if f(a, f(b, i)) < s), default=-1)
    for x in X:
        ab, da = f(a, f(b, x)), f(d, f(a, x))
        if da != ab and (x != last or da > ab):
            return False
        # Treat all tested x as eligible for the new rules,
        # to test the local calculation even at finite widths.
        if not inverse_rules(a,b,d,s,x):
            return False
        if f(a, f(a, x)) < s:
            for z in strict_preimages(a,x):
                if f(d, z) == f(a, z) and not any(u == v == z for u,v in zip(a,b)):
                    return False
    return True


def prefix_check(s):
    masks = all_masks(s)
    one = tuple(range(s))
    tested = repaired = 0
    for a, b in product(masks[:-1], masks):
        if exception(a, b, s):
            d = tuple(a[i] for i in b if i < len(a))
            assert permitted(a, b, d, s, one), (s,a,b,d, [x for x in one if not inverse_rules(a,b,d,s,x)])
            for v, w in product(range(delta(a), s+1), range(delta(b), s+1)):
                assert exception(clip(a, v), clip(b, w), s)
            continue
        children = [d for d in masks if delta(d) == val(a, delta(b), s)]
        for X, d in product(masks, children):
            if not permitted(a, b, d, s, X):
                continue
            for v, w in product(range(delta(a), s+1), range(delta(b), s+1)):
                aa, bb = clip(a, v), clip(b, w)
                if val(aa, delta(bb), s) == s:
                    dd = one
                else:
                    u = min(v, val(a, w, s))
                    for x in X:
                        da, ab = val(d, val(a,x,s), s), val(a, val(b,x,s), s)
                        if da < u <= ab:
                            assert da < ab < s
                            repaired += 1
                            u = da
                    assert u >= delta(d)
                    dd = clip(d, u)
                assert permitted(aa, bb, dd, s, X), (s, a,b,d,X,v,w,aa,bb,dd)
                tested += 1
    return tested, repaired


def inverse_check(s):
    """Only require the observations actually used at x and t."""
    masks = all_masks(s)
    tests = common = hits = 0
    for a, b in product(masks[:-1], masks):
        for x, ax in enumerate(a):
            i = inv(b,x)
            ai = a[i]
            abi = val(a, val(b, i, s), s)
            t = inv(a,x)
            shared = a[t] == val(b,t,s) == x
            for d in masks:
                if inv(d, ax) != ai or val(d, ai, s) != abi:
                    continue
                if shared:
                    z = inv(b,t)
                    if inv(d,x) != a[z] or val(d,a[z],s) != val(a,val(b,z,s),s):
                        continue
                    common += 1
                    hits += x in d
                assert inverse_rules(a,b,d,s,x), (s,a,b,d,x)
                tests += 1
    return tests, common, hits


def hidden_witness():
    # Restriction loses the inverse equality even on a genuine full square.
    a = b = (0,2,4)
    d = (0,1,4)
    s, x = 5, 2
    assert delta(d) == val(a, delta(b), s)
    assert all(val(d,val(a,i,s),s) == val(a,val(b,i,s),s) for i in range(s+1))
    def inv(f,y,C):
        return next(i for i in C if val(f,i,s) >= y)
    for C, expected in [(tuple(range(s+1)),True), ((0,2,4,s),False)]:
        assert all(val(f,i,s) in C for f in (a,b,d) for i in C)
        lhs, rhs = inv(d,a[x],C), val(a,inv(b,x,C),s)
        assert (lhs == rhs) == expected


if __name__ == "__main__":
    hidden_witness()
    for s in range(1, 6):
        tested, repaired = prefix_check(s)
        print(f"width {s}: {tested:,} shortened requests, {repaired:,} repairs", flush=True)
    for s in range(1, 8):
        tests, common, hits = inverse_check(s)
        print(f"width {s}: {tests:,} local observations, {common:,} shared, {hits:,} hits for (5)", flush=True)
