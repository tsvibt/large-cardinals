# Provenance. Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-square-counterexample/interval-check.py in the project's private working repository.
# Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Local checks on classical tables. Run with Python 3, assertions enabled."""
from collections import Counter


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

    def cut(i, x):
        return mul(root(i), x)

    F = [[val(mul(x, root(i))) for i in range(n + 1)] for x in range(N)]
    count = Counter()
    pairs = set()
    for x in range(1, N):
        u = val(x)
        v = F[x][u]
        B = F[x][v]
        if B < n and F[x][B] == n:
            pairs.add((u, v, B, cut(B, x)))

    for B in sorted({t[2] for t in pairs}):
        letters = [(u, v, g) for u, v, k, g in pairs if k == B]
        As = {cut(B, x) for x in range(1, N) if val(x) < B}
        for A in As:
            f = F[A]
            a = val(A)
            M = f[a]
            if M >= B or f[M] != n:
                continue
            for u, v, g in letters:
                h = F[g]
                if f[v] >= B:
                    continue
                W = mul(A, g)
                y = F[W]
                assert val(W) == f[u] and y[f[u]] == f[v] and y[f[v]] == n
                # High case. R is the greatest raw point in a local test.
                # Use one spare p after u, with p < a if u < a.
                for R in range(v+1, B):
                    if a < v and f[v] <= R:
                        continue
                    for p in range(u+1, min(v, a)):
                        if h[p] > R:
                            assert val(W) == u and y[p] > R
                            count['high_spare'] += 1
                    if f[v] <= R:
                        assert u < v <= a
                        count['high_lower'] += 1
                # Low case. b is the group's main mark, l is the
                # pre-mark test point t_b, z is the extra first image.
                for b in range(v, M+1):
                    for J in range(M+1, B):
                        for l in range(b):
                            if (v < b and v >= l) or (a < b and a >= l):
                                continue
                            for z in range(b+1, J):
                                if (f[l] if M == b else f[b]) >= J:
                                    continue
                                if v < b and v < a:
                                    for t in range(u+1, v):
                                        if h[t] < min(a, b):
                                            assert val(W) == u and f[v] == v
                                            assert y[t] == h[t]
                                            count['reset'] += 1
                                    continue
                                assert f[v] < J
                                probe = l if f[v] == b else b
                                if v == a:
                                    name = 'equal'
                                elif v == b:
                                    if a < b and u >= a:
                                        assert y[b] <= f[v] < J
                                        if f[z] < B:
                                            assert y[z] <= f[v] < J
                                    name = 'same'
                                else:
                                    assert a < v < b
                                    if h[a] > l:
                                        continue
                                    assert y[b] <= y[M] == f[h[a]] < J
                                    if M > b:
                                        if f[z] < B:
                                            assert y[z] < J
                                        count['interior_II'] += 1
                                        continue
                                    # At least one spare between a and v
                                    # is required in the paper argument.
                                    spares = [r for r in range(a+1, v) if h[r] <= l]
                                    if not spares:
                                        continue
                                    for r in spares:
                                        assert y[f[r]] == f[h[r]] < J
                                        if y[z] >= J:
                                            assert f[r] < z
                                    name = 'interior_I'
                                    count['interior_I_guard_loss' if y[z] >= B else 'interior_I_guard_ok'] += 1
                                count[name + ('_exit' if y[probe] >= J else '_stay')] += 1
    return count


if __name__ == '__main__':
    for n in range(9, 17):
        print(2**n, dict(check(n)), flush=True)
