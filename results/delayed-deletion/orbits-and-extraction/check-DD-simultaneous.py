# Provenance. Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/check-DD-simultaneous.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Verify DD-simultaneous.md with exact forward and inverse equations.

Python 3.10 or later. No external packages. This checks the finite separation
and local steps in the path bound, not the large cardinal argument.
"""
from bisect import bisect_left
from functools import cache
from itertools import product, combinations

if not __debug__:
    raise RuntimeError("run with assertions enabled")

S = 17
I = tuple(range(S))
A = (5,7,10,13,16)
B = (2,3)
C = (2,4)
D = I[:5] + (10,11,13,14,15)
E = I[:5] + (10,12,16)
core = (I, (), I[:2], C, B, I[:5], (5,7), I[:10], (10,13), (10,16), E, D, A)
assert len(set(core)) == 13


def at(f, x):
    return f[x] if x < len(f) else S


@cache
def first(f):
    return next((x for x,y in enumerate(f) if x != y),len(f))


def compose(f,g):
    return tuple(f[y] for y in g if y < len(f))


def diff(f,g):
    return min(set(f) ^ set(g), default=S)


def legal(f,g,h, inverse=True):
    if first(h) != at(f,first(g)) or compose(h,f) != compose(f,g):
        return False
    return not inverse or all(bisect_left(h,y) == at(f,bisect_left(g,x))
                              for x,y in enumerate(f))


def audit(family):
    for f in family:
        assert f == tuple(sorted(set(f))) and all(0 <= y < S for y in f)
    levels = {I:0}
    for step in range(1,len(family)+1):
        available = set(levels)
        for f in family - available:
            if all(any(legal(f,g,h) for h in available) for g in family):
                levels[f] = step
        if len(levels) == len(available):
            break
    assert set(levels) == family, family - set(levels)
    for f,g in product(family,repeat=2):
        assert compose(f,g) in family
        assert any((f == I or levels[h] < levels[f]) and legal(f,g,h) for h in family)
    assert {h for h in family if legal(A,B,h)} == {D}
    assert {h for h in family if legal(A,C,h)} == {E}
    # Even dropping the rank and inverse requirements cannot give the desired comparison.
    bs = [h for h in family if legal(A,B,h,False)]
    cs = [h for h in family if legal(A,C,h,False)]
    assert all(diff(f,g) == 11 < at(A,diff(B,C)) == 13 for f,g in product(bs,cs))
    print(len(family),"masks,",len(family)**2,"pairs, maximum rank",max(levels.values()))
    return levels


def check_cut_formulas(n):
    """The algebraic identities used to add all cuts in Section 4."""
    masks = [p for size in range(n+1) for p in combinations(range(n),size)]
    one = tuple(range(n))
    def clip(f,u):
        return f[:bisect_left(f,u)]
    def val(f,i):
        return f[i] if i < len(f) else n
    def dist(f,g):
        return min(set(f)^set(g),default=n)
    def unital(f,u):
        p = clip(f,u)
        return one if len(p)==u else p
    for f,g in product(masks,repeat=2):
        for u in range(n+1):
            assert unital(compose(f,g),u) == compose(unital(f,u),unital(g,u))
            assert dist(unital(f,u),unital(g,u)) == (dist(f,g) if dist(f,g)<u else n)
            for v in range(n+1):
                assert compose(clip(f,u),clip(g,v)) == clip(compose(f,g),min(u,val(f,v)))
                assert bisect_left(clip(f,u),v) == bisect_left(f,min(u,v))
                if u<=v:
                    x = dist(f,g)
                    y = val(g,bisect_left(g,u))
                    assert dist(clip(f,u),clip(g,v)) == (x if x<u else y if y<v else n)
    print("cut identities, width",n,"checked on",len(masks)**2*(n+1)**2,"ordered choices")


def check_path(r):
    # Use w = r+1, one extra position d above it, and saturate at r+3.
    w, d, s = r+1, r+2, r+3
    masks = [p for n in range(s) for p in combinations(range(s),n)]
    def v(f,i):
        return f[i] if i < len(f) else s
    # Use only the two endpoint inequalities for the local step.
    def allowed(f):
        return first(f)<r and v(f,r)>=w and v(f,w)>=d
    masks = list(filter(allowed,masks))
    by_start = {a:[f for f in masks if first(f)==a] for a in range(r)}
    count = 0
    for f,g in product(masks,repeat=2):
        a,b = first(f),first(g)
        c = v(f,b)
        if c>=r or (b<a and v(f,v(g,a))==s):
            continue
        for h in by_start[c]:
            if any(v(h,v(f,i)) != v(f,v(g,i)) for i in range(s)):
                continue
            count += 1
            m = max((y for y in f if y<r),default=-1)
            assert sum(1 for y in h if y<r)<=m
            if c==b:
                assert b<a
                assert all(v(h,j)>=v(g,j) for j in range(a))
                assert a <= v(g,a-1) < v(h,a-1) and v(g,a-1)<w
    print("local path inequalities at r =",r,":",count,"triples")


if __name__=="__main__":
    base = set(core)
    ranks = audit(base)
    assert all(any(legal(f,g,h) for h in core[:i]) for i,f in enumerate(core)
               if i for g in base)
    prefixes = {f[:i] for f in core for i in range(len(f)+1)}
    assert {first(f) for f in prefixes} == set(range(S+1))
    audit(prefixes)
    check_cut_formulas(6)
    for r in range(2,5):
        check_path(r)
