# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/check-window-games.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Exhaustive tests for finite binary window games. Python 3.10 or newer.
Run python3 check-window-games.py. No external packages required.
"""
from itertools import combinations, product
from functools import lru_cache


def masks(n, r):
    for inner in combinations(range(1, n), r - 1):
        yield tuple((1 << b) - (1 << a)
                    for a, b in zip((0,) + inner, inner + (n,)))


def minimal(family):
    # Subset dominance is preserved by both players' operations.
    out = set()
    for x in sorted(family, key=int.bit_count):
        if not any(y & x == y for y in out):
            out.add(x)
    return out


def exhaust(n, r, b, prune=False):
    """All possible pairs of winning-cut masks for all causal coloring rules.
    Low bits denote Red's partitions and high bits Blue's partitions.
    Zero means neither side has a winning partition.
    """
    red, blue = list(masks(n, r)), list(masks(n, b))
    red_bits = (1 << len(red)) - 1
    def winners(bits, partitions):
        return sum(1 << i for i, p in enumerate(partitions)
                   if all(bits & window for window in p))
    def branch(children, chooser):
        # A player can choose a child for their own cut, but must
        # survive either child when the opponent moves.
        result = {(x & y) | ((x | y) & chooser)
                  for x in children for y in children}
        return minimal(result) if prune else result
    @lru_cache(None)
    def go(length, prefix):
        if length == n:
            return {winners(prefix, red) | (winners(~prefix, blue) << len(red))}
        # Either output color may be assigned after both moves.
        possibilities = go(length + 1, prefix) | go(length + 1, prefix | (1 << length))
        return branch(branch(possibilities, ~red_bits), red_bits)
    answer = go(0, 0)
    go.cache_clear()
    return answer


def check_lower(d):
    n = 2*d+1
    def cuts(word, color):
        return {j for j in range(1,n) if color in word[:j] and color in word[j:]}
    available_blue = set(range(1,n))
    for i in range(d):
        x = 'R'*(2*i+2) + 'B'*(n-2*i-2)
        y = 'B'*(2*i+1) + 'R'*(n-2*i-1)
        assert not (cuts(x, 'R') & cuts(y, 'R'))
        available_blue &= cuts(x, 'B') | cuts(y, 'B')
    assert not available_blue


def switch(n):
    """Blue's first 1 switches the witness. A switch after time n is allowed."""
    for j in range(1, n):
        # Switching just after the cut spoils the shared red witness.
        w = (0,)*j + (1,)*(n-j)
        assert all(not (z in w[:j] and z in w[j:]) for z in (0, 1))
        # To make each witness see blue on both sides, both sides
        # would need to contain both labels. One switch cannot do so.
        for t in range(n+1):
            w = (0,)*t + (1,)*(n-t)
            assert any(len(set(side)) == 1 for side in (w[:j], w[j:]))


def projection_check():
    # With two witnesses and three atomic tests, exhaust all
    # two-by-three bit matrices for a single play. Witness must be shared.
    for a, b in product(range(8), repeat=2):
        for bag in range(1, 8):
            red = any(row & bag == bag for row in (a,b))
            blue = all((~row) & bag for row in (a,b))
            assert red != blue


def menu_checks(limit=10):
    # Check the two lower-bound strategies and the upper-bound alignment.
    # A time is numbered 0,...,n-1. A cut j starts the next window at j.
    for n in range(2, limit+1):
        for a in range(2,n+1):
            for b in range(2,n+1):
                if n < a*b:
                    # Red begins a run of length a-1 at a short blue window.
                    for part in masks(n,b):
                        short = min(part,key=int.bit_count)
                        start = (short & -short).bit_length()-1
                        red = (((1<<(a-1))-1)<<start) & ((1<<n)-1)
                        assert short & red == short and red.bit_count() < a
                else:
                    # Red's j-th partition cuts inside Blue's j-th block.
                    starts = list(range(0,a*b,a))
                    blue = list(zip(starts, starts[1:]+[n]))
                    for start,end in blue:
                        cuts = [0] + list(range(start+1, start+a)) + [n]
                        assert all(max(l,start)<min(r,end) for l,r in zip(cuts,cuts[1:]))
        for b in range(2,n+1):
            for h in range(b):
                for cuts in combinations(range(1,n),h):
                    boundaries = (0,)+cuts+(n,)
                    runs = [((1<<r)-(1<<l)) for l,r in zip(boundaries,boundaries[1:])]
                    # Each chosen cut splits the witness runs into separate sides.
                    for j in cuts:
                        assert all((run < (1<<j)) or not (run & ((1<<j)-1)) for run in runs)
                    # Any b-window partition has a monochromatic witness window.
                    for part in masks(n,b):
                        assert any((w & run)==w for w in part for run in runs)



def permutation_checks():
    # Positions are 0-based and values are the ranks of elements.
    from itertools import permutations
    for n in range(2, 8):
        for p in permutations(range(n)):
            # Greedily take the largest eligible value in each window.
            # Check against the set of all decreasing subsequences.
            chains = [0]
            for i in range(n):
                chains += [x | (1 << i) for x in chains
                           if x == 0 or p[x.bit_length()-1] > p[i]]
            for r in range(2, min(n, 4)+1):
                for part in masks(n,r):
                    top = n
                    for w in part:
                        top = max((v for i,v in enumerate(p)
                                   if w & (1 << i) and v < top),default=-1)
                    assert (top >= 0) == any(all(x & w for w in part) for x in chains)
            # For two windows check the switch construction directly.
        for j in range(1,n):
            p = list(range(j-1,-1,-1)) + list(range(n-1,j-1,-1))
            assert max(p[:j]) < min(p[j:])
            assert sum(x < y for x,y in zip(p,p[1:])) == 1


if __name__ == '__main__':
    for n in range(2,7):
        values = exhaust(n, 2, 2)
        assert (0 in values) == (n < 6)
        assert minimal(values) == exhaust(n,2,2,True)
        print(n, 'rounds,', len(values), 'possible profiles, guarantee:', 0 not in values)
    for d in range(1,101):
        check_lower(d)
    for n in range(2,101):
        switch(n)
    projection_check()
    menu_checks()
    permutation_checks()
    for r,b in ((2,3), (3,2), (3,3)):
        assert 0 in exhaust(12,r,b,True)
        print('12 rounds can fail for', r, 'red and', b, 'blue windows')
    print('All checks passed.')
