# Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of
# Tsvi Benson-Tilsen, on 2027-01-01, for the note Jumps-short-domains.md beside it. Not peer reviewed.
# It tests the note and proves nothing; for the status see the note. Plain standard library. Run: python3 check_short_domains.py
"""Test the short-domain lemma on finite jump systems.

A system is (N, row, prod). Points are 0..N. row[f] is the tuple f(0),...,f(A_f).
prod[f,g] is the label f*g and is defined exactly when B_g < A_f. Labels are names:
after `double`, two labels can have the same row and still be different.
"""
import random
import time
from itertools import product

if not __debug__:
    raise RuntimeError("enable assertions")


def A(r): return len(r) - 1
def B(r): return r[-1]
def c(r): return next(i for i, v in enumerate(r) if v != i)


def is_jump(r):
    return (len(r) > 1 and all(x < y for x, y in zip(r, r[1:]))
            and r[-1] != A(r) and c(r) < A(r) < r[c(r)])


def lawful(S):
    """All laws of JI for a finite system: data, square, injectivity, low fixation, distributivity."""
    N, row, prod = S
    if not all(is_jump(r) and B(r) <= N for r in row.values()):
        return False
    if set(prod) != {(f, g) for f, g in product(row, repeat=2) if B(row[g]) < A(row[f])}:
        return False
    for (f, g), h in prod.items():
        F, G, H = row[f], row[g], row[h]
        if (c(H), A(H), B(H)) != (F[c(G)], F[A(G)], F[B(G)]):
            return False
        if any(H[F[i]] != F[G[i]] for i in range(A(G) + 1)):
            return False
        if B(G) < c(F) and h != g:
            return False
    for f in row:
        im = [prod[f, g] for g in row if (f, g) in prod]
        if len(im) != len(set(im)):
            return False
    for (f, g) in prod:
        for r in row:
            if (g, r) in prod:
                if prod[f, prod[g, r]] != prod[prod[f, g], prod[f, r]]:
                    return False
    return True


def double(S):
    """Two copies (f,0),(f,1) of each label, with (f,i)*(g,j) = (f*g,j). The laws persist."""
    N, row, prod = S
    return (N, {(f, i): r for f, r in row.items() for i in (0, 1)},
            {((f, i), (g, j)): (h, j) for (f, g), h in prod.items() for i in (0, 1) for j in (0, 1)})


def table_system(rows):
    """A table of increasing lists obeying the row law, as a jump system on its good rows."""
    N = len(rows) - 1
    row = {y: s + (y,) for y, s in enumerate(rows) if is_jump(s + (y,))}
    prod = {(f, g): row[f][g] for f, g in product(row, repeat=2) if g < A(row[f])}
    return N, row, prod


def tables(top):
    """All tables on 0..top that satisfy y(xz) = (yx)(yz) for x,z < d_y."""
    def val(T, y, z):
        s = T[y]
        if z < len(s):
            return s[z]
        return y if z == len(s) else next(i for i in range(y + 1) if i not in s)
    level = [[()]]
    for y in range(1, top + 1):
        new = []
        for T in level:
            for bits in range(1 << y):
                U = T + [tuple(i for i in range(y) if bits >> i & 1)]
                d = len(U[y])
                if all(val(U, y, val(U, x, z)) == val(U, U[y][x], U[y][z])
                       for x in range(d) for z in range(d)):
                    new.append(U)
        level = new
    return level


def fill(N, f, g, rng):
    """A row for f*g: prescribed on f[0..A_g], other values least (rng None) or random."""
    want = {f[i]: g_i for i, g_i in enumerate([f[v] for v in g])}
    crit, out = f[c(g)], []
    top = f[A(g)]
    for x in range(top + 1):
        if x in want:
            v = want[x]
        elif x < crit:
            v = x
        else:
            lo = out[-1] + 1
            z = min(u for u in want if u > x)
            hi = want[z] - (z - x)
            if hi < lo:
                return None
            v = lo if rng is None else rng.randint(lo, hi)
        if out and v <= out[-1]:
            return None
        out.append(v)
    return tuple(out)


def generate(N, gens, rng=None, cap=40):
    """Close rows under products; labels are rows here. None if this fails."""
    labels, prod = list(dict.fromkeys(gens)), {}
    done = False
    while not done:
        done = True
        for f, g in product(list(labels), repeat=2):
            if B(g) < A(f) and (f, g) not in prod:
                h = g if B(g) < c(f) else fill(N, f, g, rng)
                if h is None or not is_jump(h):
                    return None
                prod[f, g] = h
                if h not in labels:
                    labels.append(h)
                    done = False
                if len(labels) > cap:
                    return None
    S = (N, {f: f for f in labels}, prod)
    return S if lawful(S) else None


def random_row(N, rng):
    a = rng.randint(1, max(1, N // 2))
    crit = rng.randint(0, a - 1)
    k = a + 1 - crit
    pool = range(a + 1, N + 1)
    if len(pool) < k:
        return None
    return tuple(range(crit)) + tuple(sorted(rng.sample(pool, k)))


def close(S, points, labels):
    _, row, prod = S
    P, L = set(points), set(labels)
    while True:
        new = {prod[f, g] for f in L for g in L if (f, g) in prod} - L
        L |= new
        pts = {row[f][x] for f in L for x in P if x < len(row[f])} - P
        P |= pts
        if not new and not pts:
            return P, L


stats = {"tests": 0, "generators used": 0, "false sentence fails, f new": 0,
         "false sentence fails, f and h new": 0, "new labels not high": 0,
         "old set with a gap, new point made": 0}
smallest = {}


def test_cut(S, M, rng, full):
    """One instance of the lemma: old closed part through M, high generators with old data."""
    N, row, prod = S
    cand = [f for f in row if B(row[f]) <= M]
    if full:
        L0, P0 = set(cand), set(range(M + 1))
    else:
        L0 = {f for f in cand if rng.random() < .5}
        P0 = {x for x in range(M + 1) if rng.random() < .5} | {M}
        for f in L0:
            P0 |= {c(row[f]), A(row[f])}
        P0, L0 = close(S, P0, L0)
    assert max(P0) <= M
    gens = [f for f in row if c(row[f]) in P0 and A(row[f]) in P0 and row[f][c(row[f])] > M]
    if not full:
        gens = [f for f in gens if rng.random() < .7]
    if not gens:
        return
    P, L = close(S, P0, L0 | set(gens))
    stats["tests"] += 1
    stats["generators used"] += len(gens)
    # the lemma
    assert {x for x in P if x <= M} == P0
    assert {f for f in L if B(row[f]) <= M} == L0
    # the representation: high, or an old label under high maps fixing its domain point
    high = {f for f in L if row[f][c(row[f])] > M}
    tame = set(L0)
    while True:
        new = {prod[p, x] for p in high for x in tame
               if (p, x) in prod and row[p][A(row[x])] == A(row[x])} - tame
        if not new:
            break
        tame |= new
    assert L == high | (tame & L)
    stats["new labels not high"] += len(L - high - L0)
    if {x for x in range(M + 1)} != P0 and P != P0:
        stats["old set with a gap, new point made"] += 1
    for (f, g), h in prod.items():
        if f in L and g in L and row[h][-1] and A(row[h]) <= M and row[f][A(row[g])] != A(row[g]):
            if f not in L0:
                stats["false sentence fails, f new"] += 1
                key = "f new"
                if h not in L0:
                    stats["false sentence fails, f and h new"] += 1
                    key = "f and h new"
                size = (N, len(row))
                if key not in smallest or size < smallest[key][0]:
                    smallest[key] = (size, M, row[f], row[g], row[h],
                                     sorted(set(row[x] for x in L0)),
                                     sorted(set(row[x] for x in gens)))


def run(S, rng, samples):
    for M in range(1, S[0]):
        test_cut(S, M, rng, True)
        for _ in range(samples):
            test_cut(S, M, rng, False)


if __name__ == "__main__":
    t0 = time.time()
    rng = random.Random(2027)

    # Counterexample (i): both maps old, 19-index table of check_lists.py
    exc = {3: (2,), 9: (*range(6), 8), 11: (6, 7, 8, 9, 10), 12: (0, 5, 6, 11), 13: (6, 7, 8, 9),
           14: (6,), 15: (0, 1, 6, 14), 16: (2,), 17: (0, 1, 2, 16)}
    T19 = table_system([exc.get(y, tuple(range(y))) for y in range(19)])
    assert lawful(T19)
    f, g = T19[1][13], T19[1][3]
    h = T19[1][T19[2][13, 3]]
    print("(i) f =", f, " g =", g, " h = f*g =", h,
          " A_g, B_g, A_f, f(A_g) =", A(g), B(g), A(f), f[A(g)])
    assert (A(g), B(g), A(f), f[A(g)]) == (1, 3, 4, 7)
    run(double(T19), rng, 300)
    print("19-index table, doubled:", dict(stats))

    # The two label systems of Normal-forms.md, section 3: different maps with equal ends occur.
    for N, gens in ((13, [(2, 3), (6, 7, 8, 9, 10), (0, 5, 6, 11, 12), (0, 1, 8, 9, 10), (0, 1, 2, 9, 10)]),
                    (17, [(2, 3), (0, 1, 2, 5, 6), (0, 7, 8, 15, 16), (8, 9, 10, 11, 12), (0, 1, 10, 11, 12)])):
        S = generate(N, gens)
        assert S
        run(double(S), rng, 300)
        print("system with", len(S[1]), "labels on 0 ..", N, "doubled:", dict(stats))

    # All tables on the indices 0..6.
    Ts = tables(6)
    print("tables on 0..6 with the row law:", len(Ts))
    for T in Ts:
        S = table_system(T)
        if S[1]:
            assert lawful(S)
            run(S, rng, 2)
    print("after all of them:", dict(stats))

    # Random label systems.
    made = mixed = 0
    for trial in range(60000):
        N = rng.randint(8, 22)
        gens = [random_row(N, rng) for _ in range(rng.randint(2, 5))]
        if None in gens:
            continue
        S = generate(N, gens, rng if trial % 2 else None)
        if S is None or not S[2]:
            continue
        made += 1
        ends = [(c(r), A(r), B(r)) for r in S[1]]
        mixed += len(ends) != len(set(ends))
        run(double(S), rng, 3)
    print("random lawful label systems:", made, " with two maps of equal (c,A,B):", mixed)
    print("after the random systems:", dict(stats))

    # Counterexample (ii): p is new, f0 and g old, f = p*f0. Old points 0..14, M = 14.
    g, f0 = (2, 3), (6, 7, 8, 9, 13)
    for name, p in (("c_p = B_f0", tuple(range(13)) + (15, 16)),
                    ("c_p = f0(B_g)", tuple(range(9)) + tuple(range(15, 21)))):
        S = generate(p[-1], [g, f0, p])
        assert S
        row, prod = S[1], S[2]
        f = prod[p, f0]
        h, old = prod[f, g], prod[f0, g]
        print("(ii)", name, ": p =", p, " f = p*f0 =", f, " f(A_g) =", f[A(g)],
              " f*g =", h, " f0*g =", old, " f*g old:", h == old)
        assert h == prod[p, old] and f[A(g)] == 7 and A(f) == 4 and B(f) > 14
        P, L = close(S, range(15), {g, f0, old, p})
        assert {x for x in P if x <= 14} == set(range(15))
        assert {r for r in L if B(r) <= 14} == {g, f0, old}
        run(double(S), rng, 300)

    # Random systems built for the lemma: old maps on 0..m, an extra old point M = m+1, and
    # one or two maps with old data whose moved values are all above M.
    built = 0
    for trial in range(60000):
        m = rng.randint(6, 13)
        M = m + 1
        N = M + rng.randint(4, 24)
        gens = [random_row(m, rng) for _ in range(rng.randint(1, 3))]
        for _ in range(rng.randint(1, 2)):
            a = M if rng.random() < .7 else rng.randint(1, M)
            crit = rng.randint(0, a - 1)
            if N - M < a + 1 - crit:
                gens.append(None)
            else:
                gens.append(tuple(range(crit)) + tuple(sorted(rng.sample(range(M + 1, N + 1), a + 1 - crit))))
        if None in gens:
            continue
        S = generate(N, gens, rng if trial % 2 else None)
        if S is None or not S[2]:
            continue
        built += 1
        D = double(S)
        test_cut(D, M, rng, True)
        for _ in range(3):
            test_cut(D, M, rng, False)
    print("systems built for the lemma:", built)
    print("total:", dict(stats))
    for k, (size, M, f, g, h, old, gens) in smallest.items():
        print("smallest found,", k, ": points 0 ..", size[0], " M =", M, " f =", f, " g =", g,
              " f*g =", h, "\n   old rows:", old, "\n   generators:", gens)
    print("seconds: %.0f" % (time.time() - t0))
