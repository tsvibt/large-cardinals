# Provenance. Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-common-endpoint/column_check.py in the project's private working repository.
# Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Local checks of the common-endpoint calculations in classical Laver tables."""
from collections import Counter, defaultdict


def check(n):
    N = 1 << n

    def val(i):
        return (i & -i).bit_length() - 1 if i else n

    rows = [None] * N

    def mul(i, j):
        if not i:
            return j
        period = rows[i]
        return period[(j - 1) & (len(period) - 1)]

    for i in range(N - 1, 0, -1):
        j = (i + 1) % N
        r = [j]
        while r[-1]:
            assert r[-1] > i
            r.append(mul(r[-1], j))
        assert (len(r) & (len(r) - 1)) == 0
        rows[i] = r

    def root(i):
        return N - (1 << i)

    act = [[val(mul(x, root(i))) for i in range(n + 1)] for x in range(N)]
    triples = []
    incoming = defaultdict(list)
    outgoing = defaultdict(list)
    for x in range(1, N):
        a = val(x)
        b = act[x][a]
        f = act[x][b]
        if f < n and act[x][f] == n:
            triples.append((x, a, b, f))
            incoming[f].append((x, a, b))
            outgoing[b].append((x, a, f))
    cnt = Counter()

    # Check one shift and, when present, two. Use all lower inputs for
    # transport of a pair of letters at the common endpoint.
    for T, i, B, end in triples:
        for S, j, tail in [(0, B, B)] + outgoing[B]:
            if not i < j or act[T][tail] == n:
                continue
            D = mul(T, S)
            mid = act[T][B]
            last = act[T][tail]
            if S:
                assert B < val(D) == act[T][j] < mid < last
                assert act[D][mid] == last and act[D][val(D)] == mid

            def J(p):
                return act[T][act[S][p]]

            assert J(i) == B and J(j) == mid and J(B) == last
            assert all(act[D][act[T][p]] == J(p) for p in range(n + 1))
            cnt['two' if S else 'one'] += 1
            for g, a, b in incoming[B]:
                G = mul(T, mul(S, g))
                assert G == mul(D, mul(T, g))
                assert val(G) == J(a) and act[G][J(a)] == J(b)
                assert act[G][J(b)] == last
                for h, u, v in incoming[B]:
                    if v >= b:
                        continue
                    H = mul(T, mul(S, h))
                    V = mul(G, H)
                    z = mul(g, h)
                    assert V == mul(T, mul(S, z))
                    for p in range(B):
                        assert act[V][J(p)] == J(act[z][p])
                        assert (act[V][J(p)] < last) == (act[z][p] < B)
                    cnt['pairs'] += 1

    # Change the endpoint of the second letter by a shift D. Use every
    # distinct cut label U obtainable here, including cuts before the end.
    cuts = set()
    for G, a, b, f in triples:
        for c in range(b + 1, f + 1):
            cuts.add((mul(root(c), G), b))
    for D, t, m, last in triples:
        for U, b in cuts:
            if b > m:
                continue
            r = mul(U, D)
            if t >= b:
                assert r == 0
            for h, u, v in incoming[m]:
                if v >= t or act[U][v] == n:
                    continue
                H = mul(D, h)
                V = mul(U, H)
                assert V == mul(r, mul(U, h))
                if r == 0:
                    assert V == mul(U, h)
                    cnt['erase'] += 1
                else:
                    assert mul(r, r) == 0 and val(r) == act[U][t]
                    assert mul(r, V) == V
                    assert all(y < val(r) or y == n for y in act[V])
                    cnt['root'] += 1
    print(N, dict(cnt))


if __name__ == '__main__':
    for n in range(7, 11):
        check(n)
