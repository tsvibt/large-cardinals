# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-lower, commit 941b85baaf60, path jobs/2026-12-26-huge-lower-6/overlap.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Use Python 3.9+ and the path to the five-mark folder with probes.py."""
from functools import cache
from itertools import combinations
from pathlib import Path
import sys

assert __debug__
sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
from probes import S, level, op

N = 17
marks = (0, 1, 2, 4, 16)
assert len(S) == 2932
edges = [set() for _ in range(N)]
for x in S:
    a, b, c = level(x), level(op(x, x)), level(op(x, op(x, x)))
    if c < N:
        edges[a].add((b, c))
assert all((b,c) in edges[a] for a,b,c in combinations(marks, 3))


@cache
def mu(a, b, c):
    return max([0] + [1 + mu(a, r, c) for u, r in edges[a] if b <= u < r <= c])


def lam(a, b, c):
    return max([0] + [1 + mu(a, r, c) for u, r in edges[a] if b == u and r <= c])


# Every actual step at 1 completes a marked quadruple at the bottom.
for u, v in edges[1]:
    assert (1, u) in edges[0]
    assert all((j,k) in edges[i] for i,j,k in combinations((0,1,u,v), 3))

# Greedy versus independent dynamic programming, at every base and threshold.
def greedy(a, s):
    pairs = []
    while True:
        witnesses = [(v, u) for u, v in edges[a] if u >= s]
        if not witnesses:
            return pairs
        v, u = min(witnesses)
        pairs.append((u, v))
        s = v


for a, s in combinations(range(N), 2):
    pairs = greedy(a, s)
    assert len(pairs) == mu(a, s, N-1)
    for i, (u, _) in enumerate(pairs):
        for j in range(i, len(pairs)):
            v = pairs[j][1]
            assert mu(a, u, v) == j-i+1
assert greedy(1, 2) == [(2,4),(4,16)]
print("Greedy steps at 1:", greedy(1, 2))

# The small table has just one earlier step at this last crossing.
assert lam(1, 2, 4) == 1 and lam(0, 1, 4) == 2 and mu(1, 4, 16) == 1

copies = 0
for p, rows in enumerate(edges):
    for c, d in rows:
        for b in range(p):
            old = lam(b, p, c)
            if old:
                assert lam(b, c, d) >= old
                copies += 1
print("Nonempty earlier chains copied by an exact row:", copies)

tests = []
for a,b,p,t in combinations(marks, 4):
    for q,r in edges[p]:
        if t != q:
            continue
        for c,d in edges[p]:
            if r <= c:
                tests.append((a,b,p,t,r,c,d))
                assert mu(b,c,d) >= (lam(a,b,c).bit_length()-1)**2
assert not tests
print("Linked tests triggered on the five marks:", len(tests))


@cache
def G(j, n):
    if j == 0:
        return 1 << n
    v = 1
    for _ in range(n):
        v += (G(j-1, v).bit_length()-1)**2
    return v


assert [G(1, n) for n in range(5)] == [1,2,6,42,1806]
assert G(2, 2) == 6 and G(2, 3) == 6 + (G(1, 6).bit_length()-1)**2
assert G(1, 2) == 6 and 2**(2**G(1, 2)) == 1 << 64
assert 1 + 2**(2**(2+1)) == 257
print("G_1(2) =", G(1, 2), "G_2(3) =", G(2, 3))


def check_larger(folder):
    """Check the other branch independently on nested labels, with fixed seed."""
    import importlib.util
    from random import Random
    dyadic = Path(folder) / 'check.py'
    spec = importlib.util.spec_from_file_location('dyadic', dyadic)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    arrows, star = module.build(16)
    rng = Random(7857)
    layers = []

    def label(C):
        if not C.i:
            return rng.randrange(4)
        kind = rng.randrange(8)
        if not kind:
            return C.K(rng.randrange(C.top+2))
        if kind == 1:
            return C.X(label(C.B))
        if kind == 2:
            return C.J(label(C.B))
        if kind == 3:
            return C.j
        if kind >= 5 and arrows[C.i]:
            return C.Y(rng.choice(sorted(arrows[C.i])), label(C.B))
        return C.I(C.B.K(rng.randrange(C.B.top+2)), label(C.B))

    generators = []
    for i in range(17):
        C = module.Layer(i, layers, arrows, star)
        layers.append(C)
        if not i:
            continue
        generators = [C.I(C.B.K(0), x) for x in generators]
        if i == 1:
            generators.append(C.X(0))
        elif not (i & (i-1)):
            generators.append(C.Y(module.low(i//2, module.ident(i//2)), 0))
        if i not in (4,8,12,16):
            continue
        mult = C.mul

        def triple(x):
            return C.d(x), C.d(mult(x,x)), C.d(mult(x, mult(x,x)))

        c,b = generators[:2]
        assert triple(c) == (0,1,2)
        # Test the mixed probes in the companion note, including the
        # actual threshold-16 step in the width-257 construction.
        v = mult(mult(c,c),c)
        z = mult(C.K(3), mult(b,c))
        for j,x in enumerate(generators[1:]):
            q = 1 << (1 << j)
            assert triple(x) == (1,q,q*q)
            if j:
                V, Z = mult(x,v), mult(x,z)
                for r in range(q):
                    assert C.d(mult(V,C.K(r))) == (2*q if not r else C.top+1)
                    assert C.d(mult(Z,C.K(r))) == 2*q+r

        sample = [label(C) for _ in range(120)] + [C.Y(f,0) for f in sorted(arrows[i])]
        for _ in range(4000):
            x,y,z = rng.choices(sample, k=3)
            assert mult(x,mult(y,z)) == mult(mult(x,y),mult(x,z))
            assert (not mult(x,mult(x,mult(x,y)))) == (C.d(x)<=C.d(y))
            assert C.rho(mult(x,y)) == C.B.mul(C.rho(x),C.rho(y))
            assert C.K(C.d(mult(x,y))) == mult(x,C.K(C.d(y)))
        for f in sorted(arrows[i]):
            T = layers[len(f)-1]
            for _ in range(40):
                x,y = label(T), label(T)
                assert C.hom(f,T.mul(x,y)) == mult(C.hom(f,x),C.hom(f,y))
                assert mult(C.row(f),C.hom(f,x)) == C.hom(f,C.project(T.i,C.hom(f,x)))
            for g in sorted(arrows[T.i]):
                U, h = layers[len(g)-1], star[f,g]
                for _ in range(10):
                    x = label(U)
                    composite = C.hom(f,T.hom(g,x))
                    assert composite == C.hom(module.comp(f,g),x)
                    assert composite == C.hom(h,layers[f[U.i]].hom(f[:U.i+1],x))
        print('width', C.top+1, 'sample checks passed')


if len(sys.argv) > 2:
    check_larger(sys.argv[2])
