# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/square_checks.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Checks for the finite-square extension arguments. Python 3.10+.

Run without arguments for the small certificate and quick comparisons.
For the longer computation run python square_checks.py 21 16.
The comparisons generate the needed portions of classical Laver tables on
request, storing only one period per row. Level 21 uses substantial memory.
"""
import sys
from itertools import product


def row(m, s):
    return tuple(i for i in range(s) if m >> i & 1) + (s,) * (s + 1 - m.bit_count())


def crit(f):
    return next((i for i, y in enumerate(f) if i != y), len(f) - 1)


def valuation(x, s):
    return (x & -x).bit_length() - 1 if x else s


def masks_from_table(s):
    # Rows in decreasing row-index order, written for a = 2^s - 1,...,1.
    # A[a][j mod len(A[a])] is the entry at column j.
    n = 1 << s
    A = [None] * n
    A[0] = range(n)
    M = [0] * n
    M[0] = n - 1
    for a in range(n - 1, 0, -1):
        word = [0]
        b = a + 1 if a + 1 < n else 0
        while b:
            word.append(b)
            r = A[b]
            b = r[(a + 1) % len(r)]
        A[a] = word
        M[a] = sum(word[1 << i] & -word[1 << i] for i in range(len(word).bit_length() - 1))
    return A, M


def one_step(F, s):
    # F contains integer masks on 0,...,s-1 and all prefixes.
    # k indexes a possible new output s. The right input g hits k at t.
    # It suffices to use the prefix of g ending at k.
    R = {m: row(m, s) for m in F}
    by_last = [[] for _ in range(s + 1)]
    pool = {}
    for g in F:
        if g:
            by_last[g.bit_length() - 1].append(g)
        pool.setdefault((g.bit_count(), crit(R[g])), []).append(g)
    requests = {}
    for a, f in R.items():
        options = []
        for g in by_last[a.bit_count()]:
            t = g.bit_count() - 1
            if t == a.bit_count():
                continue  # only forces inclusion of the new identity
            old = R[g]
            candidates = pool.get((f[t], f[crit(old)]), [])
            good = {h for h in candidates if all(
                R[h][f[q]] == f[old[q]] for q in range(t))}
            options.append(good)
            if not good:
                break
        requests[a] = options

    def fixed_point(start):
        S = start
        while True:
            D = {a for a in F if all(not S.isdisjoint(opts) for opts in requests[a])}
            if S == D:
                return S
            S = D
    return fixed_point(set()), fixed_point(F)


def check_P(n):
    # All lower levels are projections of the largest classical table.
    A, M = masks_from_table(n)
    classical = set(M)
    del A, M
    F = {0}
    for s in range(n):
        lo, hi = one_step(F, s)
        F = F | {a + (1 << s) for a in hi}
        projected = {a % (2 << s) for a in classical}
        print("P", s+1, len(F), "least=greatest", lo == hi,
              "classical", F == projected, flush=True)
        if F != projected or lo != hi:
            print("examples of differences", sorted(F ^ projected)[:8], sorted(hi-lo)[:8])
            break


def check_Q(n):
    # Compare new output s in the size 2^(s+1) table against the exact
    # one-step Q test on the labeled size 2^s table.
    A, M = masks_from_table(n)
    for s in range(1, n):
        N = 1 << s
        F = [row(m % N, s) for m in M[:N]]
        active = {0}
        classical = {a for a in range(N) if M[a] & N}
        for a in range(N - 1, 0, -1):
            f = F[a]
            k = f.index(s)
            # The first k+1 bits determine whether a right operand hits k.
            for b in range(1, 1 << (k+1)):
                g = F[b]
                if k not in g:
                    continue
                h = A[a][b % len(A[a])] % N
                if h not in active or F[h].index(s) != f[g.index(k)]:
                    break
            else:
                active.add(a)
        print("Q", s+1, len(active), "classical", active == classical, flush=True)
        if active != classical:
            print("examples of differences", sorted(active ^ classical)[:8])
            break


# Each line is a decimal label, a decimal mask, and a repeating row of
# output labels (two hex digits per entry), beginning at column zero.
certificate = """
1 38 00023c3e40427c7e
2 37 00233c3f40637c7f
35 44 0024383c4064787c
36 43 00657637383d3e3f40257677787d7e7f
37 10 0026787e
38 9 0027787f
39 56 0028303840687078
40 55 00693a6b2c2d2e2f30792a3b3c3d3e3f40293a2b2c2d2e6f70796a7b7c7d7e7f
41 6 003a7c7e
42 5 006b7c7f
43 20 002c707c
44 51 002d2e2f303d3e3f406d6e6f707d7e7f
45 18 002e707e
46 17 002f707f
47 48 00304070
48 47 007172737475363738797a3b3c3d3e3f407172737435767778393a7b7c7d7e7f
53 10 0036787e
54 9 0077787f
55 40 00384078
56 39 00397a3b3c3d3e3f40397a7b7c7d7e7f
57 6 003a7c7e
58 5 003b7c7f
59 36 003c407c
60 35 003d3e3f407d7e7f
61 34 003e407e
62 33 003f407f
63 32 0040
64 31 004142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f
65 6 00427c7e
66 5 00637c7f
99 12 0064787c
100 11 00657677787d7e7f
101 10 0066787e
102 9 0067787f
103 24 00687078
104 23 00697a6b6c6d6e6f70796a7b7c7d7e7f
105 6 007a7c7e
106 5 006b7c7f
107 20 006c707c
108 19 006d6e6f707d7e7f
109 18 006e707e
110 17 006f707f
111 16 0070
112 15 007172737475767778797a7b7c7d7e7f
113 6 00727c7e
114 5 00737c7f
115 12 0074787c
116 11 00757677787d7e7f
117 10 0076787e
118 9 0077787f
119 8 0078
120 7 00797a7b7c7d7e7f
121 6 007a7c7e
122 5 007b7c7f
123 4 007c
124 3 007d7e7f
125 2 007e
126 1 007f
127 0 00
"""


def check_example():
    D = (0, 1, 2, 3, 4, 6, 7)
    def d(a, b):
        return max(i for i, z in enumerate(D) if z <= valuation(a-b, 7))
    M = {0: 63}
    rows = {}
    for line in certificate.strip().splitlines():
        a, m, t = line.split()
        M[int(a)] = int(m)
        rows[int(a)] = bytes.fromhex(t)
    assert len(M) == 60
    G = {a: row(m, 6) for a, m in M.items()}
    def op(a, b):
        return rows[a][b % len(rows[a])] if a else b
    for a in M:
        assert 0 <= M[a] < 64
        assert d(a, 0) == crit(G[a])
        for b in M:
            c = op(a, b)
            assert c in M
            assert a == 0 or c == 0 or c > a
            assert crit(G[c]) == G[a][crit(G[b])]
            assert all(G[c][G[a][x]] == G[a][G[b][x]] for x in range(7))
            for t in M:
                # The two one-variable inequalities imply the full one.
                assert d(c, op(t, b)) >= d(a, t)
                assert d(c, op(a, t)) >= G[a][d(b, t)]
    U = {0, 1}
    while True:
        T = U | {op(a, b) for a, b in product(U, repeat=2)}
        if T == U:
            break
        U = T
    assert U == set(M)
    assert {crit(f) for f in G.values()} == set(range(7))
    cycle = [0]
    while (a := op(cycle[-1], 1)):
        assert a not in cycle
        cycle.append(a)
    assert cycle == [0, 1, 2, 35, 36, 101, 102, 103, 104, 105, 122, 123,
                     124, 125, 126, 127]
    assert [next(i for i in range(1, 17) if d(cycle[i % 16], 0) >= r)
            for r in range(7)] == [1, 2, 4, 8, 16, 16, 16]
    assert masks_from_table(4)[1][1] == 6
    original = set(masks_from_table(6)[1])
    assert len(original) == 42 and {6, 28} <= original
    K = set(M.values())
    assert M[40] == 55 and M[39] == 56
    assert len(K) == 39 and K - original == {55, 56}
    assert G[1][:3] == (1, 2, 5)
    assert op(36, op(2, 1)) == 55 and op(op(36, 2), op(36, 1)) == 119
    assert M[55] != M[119]
    assert K == {m % (1 << i) for m in K for i in range(7)}
    base = {m % 32 for m in K}
    old = set(masks_from_table(5)[1])
    assert old - base == {21, 22, 27, 28} and not base - old
    assert 23 in one_step(base, 5)[1] and 23 not in one_step(old, 5)[1]
    assert 24 in one_step(base, 5)[1] and 24 not in one_step(old, 5)[1]
    print("Certificate OK. 60 generated labels, 39 maps, extra masks 55 and 56.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions when checking the certificate.")
    check_example()
    check_Q(int(sys.argv[2]) if len(sys.argv) > 2 else 10)
    check_P(int(sys.argv[1]) if len(sys.argv) > 1 else 10)

