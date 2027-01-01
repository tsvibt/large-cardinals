# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-lower, commit 941b85baaf60, path jobs/2026-12-26-huge-lower-6/check.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Pass paths to huge-elementary-2 and, optionally, huge-elementary-6."""
import importlib.util
from pathlib import Path
import sys

assert __debug__


def test(name, S, op, d, c, b, x, strict, generators):
    rep = {d(y): y for y in S}
    assert set(rep) == set(range(18))
    top = 17

    def at(a, i):
        return d(op(a, rep[i]))

    def cut(i, y):
        for _ in range(3):
            y = op(rep[i], y)
        return y

    def triple(a):
        return d(a), at(a, d(a)), at(a, at(a, d(a)))

    # Generate in the prefix itself by the homomorphic image rule.
    prefix = {cut(3,y) for y in generators} | {0}
    while True:
        new = prefix | {op(a,b) for a in prefix for b in prefix}
        if new == prefix:
            break
        prefix = new
    assert len(prefix) == (10 if strict else 8)
    print(name, 'projected prefix:', len(prefix))
    c = cut(3, c)
    assert list(map(triple, (c, b, x))) == [(0,1,2), (1,2,4), (1,4,16)]
    t = at(op(b,c), 1)
    assert t == 3
    v = op(op(c,c), c)
    z = cut(t, op(b,c))
    assert all(at(a,0) == 2 and at(a,1) == top for a in [v,z])
    assert all(op(v,p) == op(z,p) for p in S)
    assert (v != z) == strict
    assert any(triple(p) == (2,4,16) for p in S) == (not strict)
    w = op(x,c)
    assert at(w,0) == 4
    V = [at(op(x,v), i) for i in range(4)]
    Z = [at(op(x,z), i) for i in range(4)]
    assert V == [at(w, at(w, i)) for i in range(4)]
    assert Z == [8,9,10,11]
    assert V == ([8,17,17,17] if strict else Z)
    assert [i for i in range(top) if at(w,i) < top] == list(range(5 if strict else 8))
    print(name, 'v, z:', v, z, 'readings:', V, Z)

    # The argument works for every x beginning a step sufficiently far up.
    count = 0
    for x in S:
        base, u, end = triple(x)
        if base != 1 or u < 4 or end == top:
            continue
        w = op(x,c)
        for i in range(u):
            assert at(op(x,v), i) == at(w, at(w,i))
            assert at(x,2) <= at(op(x,z), i) < at(x,t)
        count += 1
    print('later crossings checked:', count)
    assert count


def main():
    sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
    from probes import S, op, level, SEEDS
    c, b, r = SEEDS
    test('five marks', S, op, level, c, b, op(r,b), False, SEEDS)
    if len(sys.argv) == 2:
        return
    spec = importlib.util.spec_from_file_location(
        'dyadic', Path(sys.argv[2]).resolve() / 'check.py')
    dyadic = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(dyadic)
    D, (c, b, x) = dyadic.tower(4)
    test('dyadic', D.S, D, D.d.__getitem__, c, b, x, True, (c,b,x))


if __name__ == '__main__':
    main()
