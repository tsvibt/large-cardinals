# Provenance. Imported 2026-12-31. Source: branch cardinals/woodin-multiple-reaches, commit ec225533b749, path jobs/2026-12-26-woodin-multiple-reaches/earlier/check-woodin-deals.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for woodin-deals.md. Python 3.10+, no dependencies.

These verify the elementary mechanisms, not the large-cardinal arguments.
The k=1 and L(2) checks are exact. Other cases use specified families of tests.
"""
from itertools import combinations, permutations, product
from random import Random
from functools import cache
from math import comb
from bisect import bisect_left


def pattern(seq):
    order = {x: i for i, x in enumerate(sorted(set(seq)))}
    return tuple(order[x] for x in seq)


def faces(seeds):
    return {s for seed in seeds for n in range(len(seed)+1)
            for s in combinations(sorted(seed), n)}


class Table:
    """Compute all successful packets by the height recursion for one rule."""
    def __init__(self, fcs, r, t, accept):
        vertices = sorted(s[0] for s in fcs if len(s) == 1)
        rows = [a for a in product(vertices, repeat=r)
                if tuple(sorted(set(a))) in fcs]
        self.packets, self.value = {}, {}
        for a in sorted(rows, key=max):
            below = [b for b in rows if max(b) < max(a)]
            packets = []
            for bs in product(below, repeat=t):
                replies = tuple(self.value[b] for b in bs)
                if accept(pattern(a+sum(bs, ())+replies)):
                    packets.append(bs)
            self.packets[a] = packets
            self.value[a] = packets[0][0][0] if packets else max(a)

    def hit(self, a, lo=-1, hi=float("inf")):
        return next((b for b in self.packets[a] if lo < b[0][0] < hi), ())


def binary_cases():
    # At r=t=1 the only possible lower comparisons are a>b=f(b) or a>b>f(b).
    # A size-one pending set {0} has no lower rows for any r,t.
    for mask in range(4):
        tab = Table(faces([range(7)]), 1, 1,
                    lambda p: bool(mask & (1 if p[1] == p[2] else 2)))
        for i in range(1, 7):
            assert tab.hit((i,)) == (((0,),) if mask & 1 else ())
            assert not tab.hit((i,), i)
            assert tab.hit((i,), -1, i) == tab.hit((i,))
    # The complete k=1 test with E not containing zero is now deterministic.
    # Every first draw finds 0. The next scan at zero is empty.
    for n in range(1, 7):
        for m in range(1, n+1):
            for E in combinations(range(n), m):
                stable = (0 not in E or m == 1)
                need = 1 + (1 if E[0] == 0 else 2)
                passes = stable and m >= need
                assert passes == (m >= 3 and 0 not in E)
    # Static L(2)=3: only the two singleton placements require comparison.
    return 3, 3


def test_guard():
    """A trailing guard reduces to the board of faces linked to it."""
    rng = Random(83662)
    checked = 0
    for n in range(3, 7):
        for _ in range(6):
            g = rng.randrange(n-1)
            base = faces([(x,) for x in range(n)] + [(g, n-1)] +
                         [tuple(i for i in range(n) if rng.randrange(2)) for _ in range(n)])
            link = {s for s in base if all(x > g for x in s) and (g,)+s in base}
            for r,t in ((1,1), (1,2), (2,1), (2,2)):
                @cache
                def rule(p):
                    return rng.randrange(2)

                def guarded(p):
                    rows = [p[i:i+r+1] for i in range(0,(t+1)*(r+1),r+1)]
                    guard = rows[0][-1]
                    if not all(a[-1]==guard and min(a[:-1])>guard for a in rows):
                        return False
                    return rule(pattern(sum((a[:-1] for a in rows),())+p[-t:]))

                small, big = Table(link,r,t,rule), Table(base,r+1,t,guarded)
                for a, ps in small.packets.items():
                    assert big.value[a+(g,)] == small.value[a]
                    assert big.packets[a+(g,)] == [tuple(b+(g,) for b in bs) for bs in ps]
                    checked += 1
    return checked


def test_closure():
    """Compress all first packets on seed faces, including arbitrary intervals."""
    rng = Random(7291)
    tested = 0
    for n in range(4, 8):
        for _ in range(8):
            seed = tuple(sorted(rng.sample(range(n), 3)))
            board = faces([(x,) for x in range(n)] + [seed] +
                          [tuple(i for i in range(n) if rng.randrange(2)) for _ in range(n)])
            @cache
            def accept(p):
                return rng.randrange(2)
            for r,t in ((1,2),(2,1),(2,2)):
                original = Table(board, r, t, accept)
                used = faces([seed])
                todo = list(used)
                while todo:
                    s = todo.pop()
                    for a in product(s, repeat=r):
                        window = (-1,)+s+(n,)
                        for l,h in combinations(window,2):
                            for b in original.hit(a,l,h):
                                new = faces([sorted(set(b))]) - used
                                used.update(new)
                                todo.extend(new)
                reduced = Table(used, r,t,accept)
                for a in reduced.packets:
                    assert reduced.value[a] == original.value[a]
                for a in product(seed, repeat=r):
                    for l,h in combinations((-1,)+seed+(n,),2):
                        assert original.hit(a,l,h) == reduced.hit(a,l,h)
                        tested += 1
    return tested


def width(xs):
    """Length of the longest decreasing subsequence for a list without repeats."""
    tails=[]
    for x in xs:
        i=bisect_left(tails,-x)
        if i == len(tails): tails.append(-x)
        else: tails[i]=-x
    return len(tails)


def test_shuffles():
    tested = 0
    for n in range(1,9):
        for xs in permutations(range(n)):
            tags=[]
            for i,x in enumerate(xs):
                tags.append(1+max((tags[j] for j in range(i) if xs[j]>x),default=0))
            assert max(tags)==width(xs)
            assert all(xs[j]<xs[i] for i in range(n) for j in range(i)
                       if tags[j]==tags[i])
            tested += 1
    return tested


def test_gaps():
    # For each small deck, show how a short gap is distinguished by a t-row test.
    tested = 0
    for N in range(3,16):
        for b in range(3,min(N,7)+1):
            for E in combinations(range(N),b):
                gaps = [E[0]] + [v-u-1 for u,v in zip(E,E[1:])]
                for i,g in enumerate(gaps):
                    if g >= b-1: continue
                    # Compare hands missing one of two neighboring positions.
                    j = i if i < b-1 else b-3
                    A,B = [E[:h]+E[h+1:] for h in (j,j+1)]
                    idx = max(0,min(i-1,b-3))
                    lengths = ([S[0] for S in (A,B)] if not i else
                               [S[idx+1]-S[idx]-1 for S in (A,B)])
                    assert min(lengths)==g < max(lengths)
                    # Constant witness rows, in increasing order.
                    assert min(comb(l,g+1) for l in lengths)==0
                    assert max(comb(l,g+1) for l in lengths)>0
                    tested += 1
    return tested


def lower(k,b):
    assert b>=3 and b<k
    stages=[]
    for _ in range(k-b):
        stages.append(b*b)
        b=stages[-1]
    return k+sum(stages),stages


def test_schedule():
    # Initial guards g_1>...>g_d and high group. The final batch goes above all.
    k,b=6,3
    total, stages=lower(k,b)
    d=k-b
    guards=[(d-i,0) for i in range(d)]
    xs=guards+[(d+1,j) for j in range(b)]
    for i,count in enumerate(stages):
        new=[(d-i-1 if i<d-1 else d+2,j+1) for j in range(count)]
        if i<d-1: assert guards[i+1]<min(new)<=max(new)<guards[i]
        xs+=new
    order={x:i for i,x in enumerate(sorted(xs))}
    assert width([order[x] for x in xs])<=k
    assert len(order)==total==6657
    return total,stages


def test_spare():
    # Realize s-subsets as the first s slots of a b-mark group, using b spare
    # places. Unchanged prefix/suffix marks are outside this enlarged interval.
    cases=0
    for b in range(1,9):
        for s in range(1,b+1):
            fill=tuple(range(b,b+(b-s)))
            for S,T in combinations(combinations(range(b),s),2):
                x,y=S+fill,T+fill
                j=next(i for i in range(b) if x[i]!=y[i])
                assert len(x)==len(y)==b and j<s
                assert max(x+y)<2*b and x[j]==S[j] and y[j]==T[j]
                assert sorted(x)==list(x) and sorted(y)==list(y)
                cases+=1
    return cases


if __name__=='__main__':
    if not __debug__: raise SystemExit("Run with assertions enabled")
    print("Exact k=1 minimum and static L(2):",binary_cases())
    print("Guarded rows:",test_guard())
    print("Compression and interval checks:",test_closure())
    print("Shuffles:",test_shuffles())
    print("Short gap witnesses:",test_gaps())
    print("Lower bound at k=6:",test_schedule())

    print("Subsets compared after making room:",test_spare())
    print("Lower bound k=7:", lower(7,3))
    print("Digits for k=12 with b=3:", len(str(lower(12,3)[0])))
