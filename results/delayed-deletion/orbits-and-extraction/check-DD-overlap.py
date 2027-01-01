# Provenance. Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/check-DD-overlap.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for the overlapping-block construction in DD-overlap.md.

Python 3.10+, no dependencies. TOP represents omega and S the marker.
The verification handles the cut at TOP separately. The mathematical
induction, not the number of computed stages, proves the infinite claim.
"""
from functools import cache
from itertools import product, combinations
from sys import argv

if not __debug__:
    raise RuntimeError("Please run without -O")

TOP, S = 10**9, 10**9 + 1
ONE, TOPCUT = "identity", "cut_at_omega"


@cache
def cut(i):
    return tuple(range(i))


@cache
def first(a):
    return next((i for i, x in enumerate(a) if i != x), len(a))


def value(a, i):
    return a[i] if i < len(a) else S


def greedy(a, b):
    d = value(a, first(b))
    if d == S:
        return ONE
    if d == TOP:
        return TOPCUT
    out = list(cut(d))
    for i in range(first(b), len(b)):
        z = value(a, b[i])
        if z == S:
            break
        while len(out) < a[i]:
            out.append(out[-1] + 1)
        assert not out or out[-1] < z, (a, b, out, z)
        out.append(z)
    return tuple(out)


def check_square(a, b, d):
    # Compare the full visible lists of the two products independently.
    ab = tuple(a[i] for i in b if i < len(a))
    target = value(a, first(b))
    if d == ONE:
        assert target == S and a == ab
    elif d == TOPCUT:
        assert target == TOP and tuple(i for i in a if i < TOP) == ab
    else:
        assert first(d) == target
        assert tuple(d[i] for i in a if i < len(d)) == ab


def base():
    return {v for k in range(4) for v in combinations((0, 1, 2, TOP), k)
            if v != (1, 2, TOP) and v != (0, 2, TOP)}


def grow(F, m):
    L = {tuple(x for x in a if x <= m) for a in F}
    new = set(F)
    for a in L:
        shift = tuple(m + x if x < m else TOP for x in a)
        new.add(shift)
        if a != cut(m+1):
            new.add(cut(m) + shift)
            if a and a[-1] == m:
                new.update(a[:-1] + (z,) for z in range(m+1, 2*m))
    new.add((0, m, TOP))
    return new


def verify(F, m):
    assert (1, 2) in F and (0, m) in F
    assert all(cut(i) in F for i in range(m+2))
    for a in F:
        assert len(a) <= m+1 and tuple(sorted(set(a))) == a
        assert all(0 <= i <= m or i == TOP for i in a)
        assert all(a[:j] in F for j in range(len(a)))
        if a:
            assert a[:-1] + (TOP,) in F
            assert all(a[:-1] + (z,) in F for z in range(a[-1]+1, m+1))
        # A cut at omega on the right is invisible to any finite list.
        # On the left it removes the final TOP, if present.
        assert tuple(x for x in a if x != TOP) in F
    # Right lists with the same restriction at len(a) prescribe exactly
    # the same problem. Enumerate every such demand, counting multiplicity.
    total = distinct = 0
    outgoing = {a: set() for a in F}
    by_length = {}
    for r in {len(a) for a in F}:
        reps = {}
        for b in F:
            t = tuple(x for x in b if x < r)
            reps[t] = reps.get(t, 0) + 1
        by_length[r] = reps
    for a in F:
        for b, count in by_length[len(a)].items():
            d = greedy(a, b)
            check_square(a, b, d)
            if d not in (ONE, TOPCUT):
                assert d in F, (a, b, d)
                outgoing[a].add(d)
            elif d == TOPCUT:
                assert a and a[-1] == TOP
            total += count
            distinct += 1
    assert total == len(F)**2
    # The cut at omega leads only to ordinary lists without TOP.
    # No such list leads back to that cut or a list containing TOP.
    for a, edges in outgoing.items():
        if TOP not in a:
            assert all(TOP not in d for d in edges)
    done = set()
    while len(done) != len(F):
        leaves = {a for a in F - done if outgoing[a] <= done}
        assert leaves, F - done
        done.update(leaves)
    print(f"m={m:2}   finite lists={len(F):5}   pairs={total:9}   demands={distinct:8}")



def finite_lemmas():
    """Check the formulas for adjoining J against every finite mask."""
    tested = 0
    for s in range(1, 10):
        one = cut(s)
        def at(a, i):
            return a[i] if i < len(a) else s

        def J(p, z):
            return cut(p) if z == s else cut(p) + (z,)

        def comp(a, b):
            return tuple(a[i] for i in b if i < len(a))

        def verify_pair(a, b, d):
            assert first(d) == at(a, first(b))
            assert comp(d, a) == comp(a, b)

        masks = [v for k in range(s+1) for v in combinations(range(s), k)]
        for p, z in combinations(range(s+1), 2):
            a = J(p, z)
            for b in masks:
                if first(b) < p:
                    d = comp(a, b)
                elif first(b) == p:
                    d = cut(z)
                else:
                    d = one
                verify_pair(a, b, d)
                e = J(at(b, p), at(b, z)) if at(b, p) < s else one
                verify_pair(b, a, e)
                tested += 2
        if s == 5:
            # The complete board from DD-thinning.md §6.
            board = [one, (), (0,), (1,), (0,1), (2,), (0,2), (1,2),
                     (0,1,2), (3,), (0,3), (1,3), (0,1,3), (2,3),
                     (0,1,2,3), (4,), (0,4), (1,4), (0,1,4), (2,4),
                     (0,1,2,4), (3,4), (0,1,3,4), (2,3,4), (0,2,4), (1,2,4)]
            for a, b in product(board, repeat=2):
                assert any(first(d) == at(a, first(b))
                           and comp(d, a) == comp(a, b) for d in board)
            assert not any(comp(d, (0,3,4)) == comp((0,3,4), (1,2)) for d in masks)
    print(f"Checked {tested} J formulas and the five-point counterexample.")


def second_example():
    # Finite versions of §8, truncating T_omega to T_(N+1).
    # Keep N+2 low points so that each high input already saturates T_(N+1).
    for n in (1, 2, 3, 5, 9, 17, 33):
        w = n+2
        s = w+n+1
        board = []
        for v in range(s):
            board.append(cut(v))
            if v:
                board.append((v,))
            if v >= w:
                board.extend([(0, v), (1,) + tuple(range(w, v+1))])
        for i, a in enumerate(board):
            for b in board:
                d = greedy(a, b)
                check_square(a, b, d)
                assert d == ONE or d in board[:i]
    print(f"Checked finite truncations of the second example up to {len(board)} proper masks.")


def main(steps):
    finite_lemmas()
    second_example()
    m, F = 2, base()
    w = TOP
    order = [(), (0,), (1,), (0,1), (2,), (0,2), (1,2), (0,1,2),
             (w,), (0,w), (1,w), (0,1,w), (2,w)]
    assert set(order) == F
    for i, a in enumerate(order):
        for b in F:
            assert greedy(a, b) in order[:i] + [ONE, TOPCUT]
    reached = set()
    for k in range(steps+1):
        verify(F, m)
        if k == steps:
            break
        F = grow(F, m)
        a, b = (0, m, TOP), (1, 2)
        d = greedy(a, b)
        assert a in F and b in F and d in F
        assert d == tuple(range(m, 2*m)) + (TOP,)
        for n in range(m, 2*m-1):
            assert all(x <= n or x == TOP for x in a + b)
            assert n < d[m-1] < TOP
            assert n not in reached
            reached.add(n)
        m = 2*m-1
    assert reached == set(range(2, m))
    if reached:
        print(f"Mandatory overflow at every cutoff from 2 through {m-1}.")


if __name__ == "__main__":
    main(int(argv[1]) if len(argv) > 1 else 5)
