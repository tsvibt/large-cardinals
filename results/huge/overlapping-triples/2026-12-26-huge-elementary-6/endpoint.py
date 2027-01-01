# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-6/endpoint.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Run alongside check.py. Uses the lazy representation of the four stages."""
from functools import cache
from check import build, Layer

assert __debug__
arrows, star = build(4)
levels = []
for i in range(5):
    levels.append(Layer(i, levels, arrows, star))
_, B, C, M, D = levels


@cache
def labels(i):
    if i == 0:
        return {0, 1, 2, 3}
    layer = levels[i]
    out = set()
    for p in labels(i-1):
        out.update([layer.J(p), layer.X(p)])
        out.update(layer.I(layer.B.K(j), p) for j in range(layer.B.top+2))
        out.update(layer.Y(f, p) for f in arrows[i])
    return out


def h(p):
    return C.hom((0,2),p)


@cache
def lift(x):
    if not x:
        return 0
    if x[0] == 'Y':
        assert x[1] == (1,2)
        return D.mul(lift(C.J(x[2])), D.Y((2,3,4),0))
    if x[0] == 'J':
        y = M.J(h(x[1]))
    elif x[0] == 'I':
        y = M.I(h(x[1]), h(x[2]))
    else:
        assert x[0] == 'X'
        y = M.X(h(x[1]))
    return D.I(M.K(M.top), y)


source, middle, target = labels(2), labels(3), labels(4)
assert list(map(len, [source, middle, target])) == [36,186,1490]
print("Distinct images", len({lift(x) for x in source}))
positions = (0,1,4,5,16,17)
for x in source:
    assert lift(x) in target and D.d(lift(x)) == positions[C.d(x)]
    assert lift(C.K(C.d(x))) == D.K(D.d(lift(x)))
    for y in source:
        assert lift(C.mul(x,y)) == D.mul(lift(x), lift(y))
assert lift(C.j) == D.j
for p in labels(1):
    assert lift(C.Y((1,2),p)) == D.mul(lift(C.J(p)), D.Y((2,3,4),0))
print("All", len(source)**2, "products preserved, levels", positions)


def projected(y):
    return D.rho(lift(M.rho(y)))


def mismatch(x):
    return sum(M.mul(x,y) != projected(y) for y in middle)


possible = [x for x in middle if M.d(x)==2 and M.d(M.mul(x,M.K(2)))==4]
print("Candidate rows in the middle stage and mismatches",len(possible),
      sorted(mismatch(x) for x in possible))
assert len(possible) == 1 and mismatch(possible[0]) == 54
assert min(mismatch(x) for x in middle) > 0
jump = C.J(B.j)
assert all(M.rho(D.rho(lift(x))) == C.mul(jump,x) for x in source)
print("Two projections of the map give the old jump row.")
