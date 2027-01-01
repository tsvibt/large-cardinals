# Provenance. Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/check-DD-prefixes.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite audits for DD-prefixes.md. Python 3.10+, no external packages.

These check the prefix formulas, diagonal tests along preimage chains and the inverse deduction.
The arguments with the first omega positions are mathematical proofs.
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
            assert permitted(a, b, d, s, one)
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
    masks = all_masks(s)
    tests = common = 0
    for a, b in product(masks[:-1], masks):
        for x, ax in enumerate(a):
            i = next((k for k, z in enumerate(b) if z >= x), len(b))
            ai = val(a, i, s)
            abi = val(a, val(b, i, s), s)
            for d in masks:
                if val(d,x,s) != ax:
                    continue
                t = next((k for k,z in enumerate(d) if z >= ax), len(d))
                if t != ai or val(d, ai, s) != abi:
                    continue
                assert ai == val(b, i, s) == x
                tests += 1
                if val(a,ax,s) < s:
                    common += 1
    return tests, common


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
        tests, common = inverse_check(s)
        print(f"width {s}: {tests:,} diagonal hits, {common:,} visible double images", flush=True)
