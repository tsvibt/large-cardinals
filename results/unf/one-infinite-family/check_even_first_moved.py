#!/usr/bin/env python3
"""Checks of examples for even-first-moved.md (not a proof).

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the
direction of Tsvi Benson-Tilsen, on 2027-01-01. Not peer reviewed.
Part 2 was added the same day after two reports, by a separate job of the same
model. Part 1 is the program that both readers ran, with the conditions renamed.

Part 1. All tables S_0,...,S_N with the row law are listed for N <= 5, and random ones
are made for N = 8. In each table the script runs through systems of disjoint
intervals [k,p] and keeps those that satisfy conditions 2 and 3 of
section 5 of the note, for the finite table. For each it builds the collapsed
table and tests the row law and the two parameters, as Proposition 3 says.
Intervals of length one are closed sets, so Proposition 2 is covered too.
It also tests the computation in Proposition 4 on all pairs w, u that it finds.
The small tables have no such pair, so the table through 12 from the example
in section 5 of the source note (README.md) is added for this purpose.

Part 2. Larger tables come from check_finitely_many_first_moved.py, the program
of the earlier note. They are used for Proposition 4, for the displayed
equations of section 7, and for the rule of Theorem 1. The function psi is too
large to compute, so the rule is tested with the number of rows that the step
really adds in place of psi(t). The small tables are used for the corollary of
Proposition 2.
"""
import itertools, random, time
from collections import Counter
import check_finitely_many_first_moved as earlier

def par(S, y):
    s = S[y]; t = set(s); c = 0
    while c in t: c += 1
    return c, len(s)

def val(S, y, x):
    s = S[y]
    if x < len(s): return s[x]
    return y if x == len(s) else par(S, y)[0]

def row_ok(S, y):
    d = len(S[y])
    return all(val(S, y, val(S, x, z)) == val(S, val(S, y, x), val(S, y, z))
               for x in range(d) for z in range(d))

def tables(N):
    def go(S):
        y = len(S)
        if y > N: yield list(S); return
        for r in range(y + 1):
            for s in itertools.combinations(range(y), r):
                S.append(s)
                if row_ok(S, y): yield from go(S)
                S.pop()
    yield from go([])

def random_table(N, rng):
    S = []
    for y in range(N + 1):
        good = []
        for r in range(y + 1):
            for s in itertools.combinations(range(y), r):
                S.append(s)
                if row_ok(S, y): good.append(s)
                S.pop()
        act = [s for s in good if len(s) < y]
        S.append(rng.choice(act) if act and rng.random() < .75 else tuple(range(y)))
    return S

def systems(N):
    """all nonempty sets of pairwise disjoint intervals (k,p) in [0,N]"""
    def go(start):
        yield []
        for k in range(start, N + 1):
            for p in range(k, N + 1):
                for rest in go(p + 1): yield [(k, p)] + rest
    return [B for B in go(0) if B]

def collapse(S, B):
    """None if condition 2 or 3 fails, else the collapsed table and parameters"""
    idx = {P: i for i, P in enumerate(B)}
    T, want = [], []
    for i, (k, p) in enumerate(B):
        c, d = par(S, p)
        if d == p:
            T.append(tuple(range(i))); want.append((i, i)); continue
        G = [j for j in range(i) if B[j][0] == c]
        D = [j for j in range(i) if B[j][0] <= d <= B[j][1]]
        if not G or not D or G[0] > D[0]: return None
        im = []
        for j in range(D[0]):
            Q = (val(S, p, B[j][0]), val(S, p, B[j][1]))
            if Q not in idx: return None
            im.append(idx[Q])
        T.append(tuple(im)); want.append((G[0], D[0]))
    return T, want

def test(S, sysN, cnt):
    for B in sysN:
        r = collapse(S, B)
        if r is None: continue
        T, want = r
        cnt['systems'] += 1
        longer = any(k < p for k, p in B)
        active = [i for i in range(len(T)) if len(T[i]) < i]
        cnt['with a longer interval and an active row'] += bool(longer and active)
        for i in range(len(T)):
            assert list(T[i]) == sorted(set(T[i])) and all(v < i for v in T[i])
            assert row_ok(T, i), (S, B, T)
            assert par(T, i) == want[i], (S, B, T)
        cnt['with a row that moves an active row'] += any(
            len(T[x]) < x and T[i][x] != x for i in active for x in range(len(T[i])))
    prop4(S, cnt)

def prop4(S, cnt):
    pr = [par(S, y) for y in range(len(S))]
    for w in range(len(S)):
        cw = pr[w][0]
        for u in range(len(S[w])):
            cu, du = pr[u]
            if cu < du < val(S, u, cu) and du < u and cu < cw <= du:
                h = val(S, w, u); ch, dh = pr[h]
                assert ch == cu and dh == val(S, w, du) and val(S, h, cu) > dh
                assert dh > len(S[w])
                cnt['pairs for Proposition 4'] += 1

def delete(S, m):
    """Lemma 3 of the source note"""
    T = []
    for y in range(m, len(S)):
        c, d = par(S, y)
        if d < y and c >= m: T.append(tuple(val(S, y, x) - m for x in range(m, d)))
        else: T.append(tuple(range(y - m)))
    return T

def corollary(S, cnt):
    """even m: if no row above m has a fault of kind 1, the even numbers are
    closed after the deletion, and the collapsed table has the row law"""
    for m in range(0, len(S) - 1, 2):
        faultless = True; active = False
        for y in range(m, len(S), 2):
            c, d = par(S, y)
            if d < y and c >= m:
                active = True
                faultless &= c % 2 == d % 2 == 0 and all(
                    val(S, y, x) % 2 == 0 for x in range(m, d, 2))
        if not faultless: continue
        T = delete(S, m)
        r = collapse(T, [(x, x) for x in range(0, len(T), 2)])
        assert r is not None
        U, want = r
        for i in range(len(U)):
            assert row_ok(U, i) and par(U, i) == want[i]
        cnt['corollary of Proposition 2: tables without a fault, with an active row'] += active

def section7(S, rng, tries, cnt):
    """(y(sx))z = (yx)z if x < d_s, s < d_y, g <= d_x, c_s > xg, z < yg"""
    act = [y for y in range(len(S)) if len(S[y]) < y]
    for _ in range(tries):
        y = rng.choice(act); s = rng.choice(act)
        if s >= len(S[y]) or not S[s]: continue
        x = rng.randrange(len(S[s])); g = rng.randrange(len(S[x]) + 1)
        if par(S, s)[0] <= val(S, x, g): continue
        assert x < len(S[y])
        a, b = val(S, y, val(S, s, x)), val(S, y, x)
        for z in range(val(S, y, g)): assert val(S, a, z) == val(S, b, z)
        cnt['section 7: cases of the equation'] += 1
        cnt['section 7: cases with y(sx) different from yx'] += a != b

def greedy(A, steps, cnt):
    """the rule in the proof of Theorem 1, with the real growth for psi"""
    b = earlier.Build(); b.add(('C',)); b.add(('C',))
    const = [0, 1]; done = set()
    new = lambda: b.table(len(b.steps), (None,) * b.K[-1])
    old = new()
    for _ in range(steps):
        t = len(old)
        wanted = [(d, d) for d in range(1, t)] + [(e, d) for d in range(t) for e in range(d) if A(e)]
        wanted = sorted((q for q in wanted if q not in done), key=lambda q: (q[0] + q[1], q))
        step = None
        if wanted:
            a, d = wanted[0]
            assert a == d or a in const
            step = ('I', d) if a == d else ('M', const.index(a), d)
            b.add(step)
            try: T = new()
            except earlier.TooLong: cnt['rule of Theorem 1: lists stopped early'] += 1; return None
            if any(A(i) for i in range(t, len(T))):
                b.steps.pop(); b.K.pop()
                for memo in (b.memo_t, b.memo_m): memo.clear()
                step = None
        if step is None:
            b.add(('C',)); const.append(t); T = new(); assert len(T) == t + 1
        else:
            done.add((a, d)); y = len(T) - 1
            assert len(T[y]) == d and T[y][:a] == tuple(range(a)) and (a == d or T[y][a] > d)
            cnt['rule of Theorem 1: requests (a,b) with a < b answered'] += a < d
        assert T[:t] == old
        old = T
        assert all(len(old[e]) == e for e in range(len(old)) if A(e))
    assert earlier.law_holds(old)
    cnt['rule of Theorem 1: lists finished'] += 1
    return old

def part2(rng, cnt):
    for S in tables(5): corollary(S, cnt)
    for _ in range(150): corollary(random_table(8, rng), cnt)
    big = [greedy(lambda i, k=k: i % k == 0, 40, cnt) for k in range(5, 12)]
    big += [greedy(lambda i: i % 40 < 4, 40, cnt)]
    for _ in range(150):
        b = earlier.Build()
        for _ in range(rng.randrange(2, 5)): b.add(('C',))
        pos = list(range(len(b.steps))); S = b.table(len(pos), (None,) * len(pos))
        for _ in range(7):
            a = rng.randrange(len(pos))
            d = rng.randrange(a + 1, len(S)) if a + 1 < len(S) else None
            if d is None: continue
            b.add(('M', a, d))
            try: S = b.table(len(b.steps), (None,) * len(pos))
            except earlier.TooLong: break
        big.append(S)
    for S in big:
        if S and any(len(S[y]) < y for y in range(len(S))):
            cnt['larger tables'] += 1; cnt['longest'] = max(cnt['longest'], len(S))
            prop4(S, cnt); section7(S, rng, 3000, cnt)

def main():
    t0 = time.time(); rng = random.Random(1)
    cnt = Counter()
    s5 = systems(5)
    for S in tables(5): cnt['tables through 5'] += 1; test(S, s5, cnt)
    s8 = systems(8)
    for _ in range(150): cnt['random tables through 8'] += 1; test(random_table(8, rng), s8, cnt)
    S = [tuple(range(y)) for y in range(13)]
    S[3] = (2,); S[9] = (0, 1, 2, 3, 4, 5, 8); S[11] = (6, 7, 8, 9, 10); S[12] = (0, 5, 6, 11)
    assert all(row_ok(S, y) for y in range(13))
    cnt['example through 12'] += 1; test(S, [], cnt)
    print('part 1')
    for k, v in cnt.items(): print(f'  {k}: {v}')
    cnt = Counter(); part2(rng, cnt)
    print('part 2')
    for k, v in cnt.items(): print(f'  {k}: {v}')
    print('all checks passed'); print(f'{time.time() - t0:.0f} seconds')
main()
