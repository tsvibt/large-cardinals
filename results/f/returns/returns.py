# Provenance. Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-returns/returns.py in the project's private working repository.
# Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Local tests of the two cuts and the surviving-root case in the return lemma."""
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

    def cut(i, x):
        return mul(root(i), x)

    F = [[val(mul(x, root(i))) for i in range(n + 1)] for x in range(N)]
    incoming = defaultdict(list)
    starting = defaultdict(list)
    urows = []
    tri = []
    for x in range(1, N):
        a = val(x)
        b = F[x][a]
        f = F[x][b]
        if b < n and f == n:
            urows.append(x)
        if f < n and F[x][f] == n:
            tri.append((x, a, b, f))
            incoming[f].append((x, a, b))
            starting[b].append((x, a, f))

    cnt = Counter()
    for Z, t, w, s in tri:
        if not incoming[t] or t + 1 >= w:
            continue
        # These U have two ordinary trajectory entries and see w but kill s.
        us = [U for U in urows if F[U][w] < n and F[U][s] == n]
        for l in range(t + 1, w):
            for U in us:
                M = F[U][F[Z][l]]
                r = mul(mul(U, Z), mul(U, root(l)))
                assert val(r) == M and mul(r, r) == 0
                for h, a, b in incoming[t]:
                    H = cut(s, mul(Z, cut(l, h)))
                    assert val(H) == a and F[H][a] == b and F[H][b] == w
                    assert cut(s, H) == H
                    Y = mul(U, H)
                    assert Y != 0
                    assert Y == mul(r, mul(mul(U, Z), mul(U, h)))
                    assert mul(r, Y) == Y
                    if M < n:
                        cnt["bound"] += 1
                        assert all(p < M or p == n for p in F[Y])
                        for z in [h, Z, U, H, root(a), root(b)]:
                            z1 = mul(Y, z)
                            if not z1:
                                continue
                            assert mul(r, z1) == z1
                            assert all(p < M or p == n for p in F[z1])
                            cnt["continuations"] += 1
                    else:
                        cnt["no_bound"] += 1

    # Check the final shift from s to a higher endpoint separately.
    # Its start must be strictly above the middle w of Z.
    for Z, t, w, s in tri:
        if t + 1 >= w:
            continue
        for D, p, high in starting[s]:
            if p <= w:
                continue
            Z1 = mul(D, Z)
            assert val(Z1) == t and F[Z1][t] == w and F[Z1][w] == high
            for U in urows:
                if F[U][w] == n or F[U][s] < n:
                    continue
                r = mul(U, D)
                assert mul(r, r) == 0 and val(r) == F[U][p]
                assert mul(U, Z1) == mul(r, mul(U, Z))
                for l in range(t + 1, w):
                    m = F[U][F[Z1][l]]
                    if m == n:
                        continue
                    assert m == F[U][F[Z][l]]
                    cnt["surviving_root" if r else "erased"] += 1
    print(N, dict(cnt), flush=True)


if __name__ == "__main__":
    for n in range(9, 13):
        check(n)
