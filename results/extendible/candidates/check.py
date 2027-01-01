# Provenance. Imported 2026-12-31. Source: branch cardinals/extendible-actions, commit 3adeee4ab89a, path jobs/2026-12-26-extendible-candidates/check.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Python 3, standard library. Run python3 check.py, optionally with --show."""
from itertools import combinations
import sys


def table(n):
    N = 1 << n
    t = [None] * N
    t[0] = list(range(N))
    for x in range(N - 1, 0, -1):
        row = [0]
        y = (x + 1) % N
        while y:
            row.append(y)
            y = t[y][(x + 1) % len(t[y])]
        t[x] = row
    return t


def v(x):
    assert x > 0
    return (x & -x).bit_length() - 1


def copies(bound):
    first = {}
    for n in range(1, bound + 1):
        t = table(n)
        for a in range(1, len(t)-1, 2):
            c = v(a + 1)
            if len(t[a]) == 1 << c:
                first.setdefault(c, (n, a))
        if n == bound:
            assert max(len(t[a]) for a in range(7, len(t)-1, 16)) == 4
    print('c -> (first level, first row there):', sorted(first.items()))
    assert first == {1:(2,1), 2:(4,3), 4:(8,15), 8:(16,255)}


def masks(n):
    for length in range(n + 1):
        for points in combinations(range(n), length):
            yield points + (n,) * (n + 1 - length)


def solve(k):
    n = 2*k
    maps = list(masks(n))
    d = {a:next((i for i,x in enumerate(a) if i<x),n) for a in maps}
    starters = [[f for f in maps if d[f]==a and f[a]==b and f[k-1]<n]
                for a,b in combinations(range(k+1),2)]
    cache = {}

    def replies(f,g):
        if (f,g) not in cache:
            target = tuple(f[x] for x in g)
            cache[f,g] = [h for h in maps if d[h]==f[d[g]]
                          and tuple(h[x] for x in f)==target]
        return cache[f,g]

    def search(S):
        choices = [replies(f,g) for f in S for g in S] + starters
        need = [cs for cs in choices if S.isdisjoint(cs)]
        if not need:
            return S
        for h in min(need,key=len):
            ans = search(S | {h})
            if ans:
                return ans
        return None

    B = search(set())
    assert B and all(not B.isdisjoint(cs) for cs in starters)
    assert all(any(d[h]==f[d[g]] and all(h[f[x]]==f[g[x]] for x in range(n+1))
                   for h in B) for f in B for g in B)
    print('k, width, number of masks:',k,n,len(B))
    if '--show' in sys.argv:
        print(' '.join(''.join(str(int(i in f)) for i in range(n)) for f in sorted(B)))


if __name__ == '__main__':
    copies(17)
    for k in range(1,5):
        solve(k)
