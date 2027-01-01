#!/usr/bin/env python3
# Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the
# direction of Tsvi Benson-Tilsen, on 2027-01-01. Not peer reviewed.
# Finite examples for bounded-gaps-first-moved.md. These are checks, not a proof.
#
# 1. k-fold blocks (section 3): for every table through 5 and random tables
#    through 9, and k = 2, 3, build the block table. Test the row law, the two
#    parameters, that the multiples of k are closed, and that collapsing them
#    gives back the table.
# 2. The collapse of Lemma 1 (section 3): in every table through 6, for k = 2, 3,
#    when the multiples of k are closed, the collapsed table has the row law.
#    Also counts the tables in which they are not closed.
# 3. The rejected variant of section 5: a longer block row can break the row law.
# 4. The inclusions of residue sets used in section 2, for moduli up to 6.
import itertools, random

def prod(S, y, x):
    s = S[y]
    if x < len(s): return s[x]
    if x == len(s): return y
    return least_out(s)

def least_out(s):
    c = 0
    while c < len(s) and s[c] == c: c += 1
    return c

def row_ok(S, y):
    d = len(S[y])
    return all(prod(S, y, prod(S, x, z)) == prod(S, prod(S, y, x), prod(S, y, z))
               for x in range(d) for z in range(d))

def law(S): return all(row_ok(S, y) for y in range(len(S)))

def next_rows(S):
    y = len(S)
    for r in range(y + 1):
        for s in itertools.combinations(range(y), r):
            T = S + [s]
            if row_ok(T, y): yield T

def tables(n):
    level = [[()]]
    for _ in range(n): level = [T for S in level for T in next_rows(S)]
    return level

def blocks(S, k):
    out = []
    for x in range(len(S)):
        for i in range(k):
            if i == 0 and len(S[x]) < x:
                out.append(tuple(k * v + j for v in S[x] for j in range(k)))
            else:
                out.append(tuple(range(k * x + i)))
    return out

def closed(S, k):
    B = range(0, len(S), k)
    return all(len(S[x]) % k == 0 for x in B) and \
           all(prod(S, x, z) % k == 0 for x in B for z in B)

def collapse(S, k):
    return [tuple(prod(S, y, x) // k for x in range(0, len(S[y]), k))
            for y in range(0, len(S), k)]

random.seed(1)
def random_table(n):
    S = [()]
    while len(S) <= n:
        opts = list(next_rows(S))
        act = [T for T in opts if len(T[-1]) < len(S)]
        S = random.choice(act if act and random.random() < .8 else opts)
    return S

small = tables(5)
pool = small + [random_table(9) for _ in range(60)]
n1 = 0
for S in pool:
    for k in (2, 3):
        G = blocks(S, k)
        assert law(G)
        for x in range(len(S)):
            assert len(G[k * x]) == k * len(S[x])
            assert least_out(G[k * x]) == k * least_out(S[x])
        assert closed(G, k) and collapse(G, k) == [tuple(s) for s in S]
        n1 += 1
print("part 1: tables", len(pool), "block tables", n1, "all right")

six = tables(6)
for k in (2, 3):
    good = bad = act = 0
    for S in six:
        if closed(S, k):
            C = collapse(S, k)
            assert law(C)
            good += 1
            act += any(len(s) < y for y, s in enumerate(C))
        else: bad += 1
    print("part 2: k =", k, "closed", good, "with an active collapsed row", act,
          "not closed", bad)

# 3. Row 2 of S has S_2 = {0}. In blocks of 2 let row (2,1) have domain end
# (d_2, 1) and send (1,0) to (2,0). Its law fails.
S = [(), (0,), (0,)]
G = blocks(S, 2)
G[5] = (0, 1, 4)
print("part 3: law holds for the block table:", law(blocks(S, 2)),
      " after lengthening row 5:", law(G))
assert law(blocks(S, 2)) and not law(G)

cnt = 0
for n in range(2, 7):
    for r in range(1, n):
        for A in itertools.combinations(range(n), r):
            a, miss = A[0], min(set(range(n)) - set(A))
            shift = lambda X, m: {x for x in range(n) if (x + m) % n in X}
            assert 0 in shift(set(A), a)                      # nN inside A-a
            assert set(A) <= shift(set(range(1, n)), (n - miss) % n)
            cnt += 1
print("part 4: residue sets", cnt, "all right")
print("all checks passed")
