# Provenance. Imported 2026-12-31. Source: branch cardinals/woodin-replies, commit ec684dfba33f, path jobs/2026-12-26-cardinals-woodin/check-woodin-triples.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for TRIPLES.md. Run with Python 3.10+ and assertions enabled.

These checks exercise the logic of the proof, not the infinite DST theorems.
An ultimately periodic sequence is represented by a finite prefix and a
nonempty period. For the recursion we use periodic choices on free variables.
"""
from itertools import combinations_with_replacement, product
from random import Random


def combine(prefix, period):
    """Operation L applied coordinatewise to vectors of bits."""
    first = (prefix or period)[0]
    return tuple(col[0] if len(set(col)) == 1 else initial
                 for initial, col in zip(first, zip(*period), strict=True))


def check_sequences():
    vectors = list(product(range(2), repeat=2))
    total = 0
    for a in range(4):
        for b in range(1, 5):
            for seq in product(vectors, repeat=a+b):
                assert combine(seq[:a], seq[a:]) in seq
                total += 1
    pre = ((1, 1, 0),)
    period = ((0, 1, 1), (1, 0, 1))
    assert combine(pre, period) == (1, 1, 1)
    assert (1, 1, 1) not in pre + period
    print("Pair sequence checks:", total, "and one three-coordinate obstruction")


def satisfy(ref, clauses, pins, defaults):
    """Finite version of (4) with cyclic choices of unrestricted bits.

    A clause is (mark, literals) where the mark in {0,1,2} is the position
    of a true literal in the reference assignment. Membership in A_j means
    mark >= j. We use ref only to assert validity, never to pick a bit.
    """
    def holds(d, literal):
        v, bit = literal
        return d[v] == bit

    def solve(j, initial, phase):
        requirements = dict(initial)
        if j == 2:
            for mark, literals in clauses:
                if mark == 2:
                    v, bit = literals[2]
                    assert ref[v] == bit
                    requirements[v] = bit
            out = tuple(requirements.get(v, bit)
                        for v, bit in enumerate(defaults[phase]))
        else:
            seen, run = {}, []
            while True:
                key = (frozenset(requirements.items()), phase)
                if key in seen:
                    t = seen[key]
                    out = combine(run[:t], run[t:])
                    break
                seen[key] = len(run)
                stage = solve(j+1, requirements, phase)
                run.append(stage)
                for mark, literals in clauses:
                    if mark >= j and not any(holds(stage, lit)
                                             for lit in literals[j+1:]):
                        assert mark == j
                        v, bit = literals[j]
                        assert ref[v] == bit
                        requirements[v] = bit
                phase = (phase+1) % len(defaults)
        assert all(holds(out, lit) for lit in initial.items())
        assert all(any(holds(out, lit) for lit in literals[j:])
                   for mark, literals in clauses if mark >= j)
        return out

    assert all(holds(ref, lits[m]) for m, lits in clauses)
    assert all(holds(ref, lit) for lit in pins.items())
    return solve(0, pins, 0)


def check_signed_clauses():
    # Every pair of marked signed triples on two variables, repetitions
    # allowed, for every common reference assignment making both marks true.
    literals = tuple(product(range(2), repeat=2))
    count = 0
    for ref in product(range(2), repeat=2):
        candidates = [(j, lits) for lits in product(literals, repeat=3)
                      for j, (v, bit) in enumerate(lits) if ref[v] == bit]
        for cs in combinations_with_replacement(candidates, 2):
            satisfy(ref, cs, {}, ((0, 1), (1, 0)))
            count += 1
    print("Signed two-clause checks:", count)


def check_split():
    # All truth patterns and all choices for the interior bits through h=10.
    count = 0
    for h in range(1, 11):
        for values in product(range(2), repeat=h):
            possible = False
            for interior in product(range(2), repeat=h-1):
                b = (1,) + interior + (0,)
                ok = all(not b[r] or val or b[r+1]
                         for r, val in enumerate(values))
                possible |= ok
                count += 1
            assert possible == any(values)
    print("Auxiliary assignment checks:", count)


def check_linked_systems():
    # Nested prefix sets can have their first failure at any marked true
    # literal. Generate overlapping lists and check the split and iteration
    # together. Use both signs, repeated variables and shared public plays.
    rng = Random(73)
    changed = 0
    for _ in range(200):
        ref = [0, 1] + [rng.randrange(2) for _ in range(6)]
        pins, clauses, original = {}, [], []
        for _ in range(8):
            h = rng.randrange(1, 13)
            i = rng.randrange(2)
            stop = rng.randrange(h)
            xs = [rng.randrange(8) for _ in range(h)]
            xs[stop] = rng.choice([v for v in range(8) if ref[v] != i])
            original.append((i, xs))
            start = len(ref)
            ref.extend(int(t <= stop) for t in range(h+1))
            pins[start], pins[start+h] = 1, 0
            for r, x in enumerate(xs):
                mark = 2 if r < stop else 1 if r == stop else 0
                clauses.append((mark, ((start+r, 0), (x, 1-i), (start+r+1, 1))))
        defaults = [tuple(rng.randrange(2) for _ in ref) for _ in range(3)]
        d = satisfy(ref, clauses, pins, defaults)
        assert all(any(d[x] != i for x in xs) for i, xs in original)
        changed += d[:8] != tuple(ref[:8])
    assert changed > 0
    print("Overlapping list systems: 200, public coloring changed:", changed)


if __name__ == "__main__":
    check_sequences()
    check_signed_clauses()
    check_split()
    check_linked_systems()
