# Written 2027-01-01 by Anthropic Claude (model claude-opus-5-6), an AI system, under the
# direction of Tsvi Benson-Tilsen. Companion of f-implies-c.md. Not peer reviewed.
# Revised the same day by Claude (claude-opus-5-6), in a separate job, after two reports: part 1 now
# tests both directions and skips nothing in silence, and part 4 is new.
# Parts 1 to 3 are finite controls on classical Laver tables and their subalgebras.
# Part 4 checks the two small tables of Proposition 7, which are not of that kind.
# Plain standard library. Run: python3 f-implies-c-check.py
import random, time
from array import array
T0 = time.time()

class Laver:
    """Classical table A_n on residues mod 2^n, identity 0; each row is stored up to its period."""
    def __init__(s, n):
        N = 2 ** n; s.n = n; R = s.R = [None] * N
        for x in range(N - 1, 0, -1):
            k = (x + 1) % N; r = array('I'); v = k
            while v:
                r.append(v); q = R[v]; v = q[(k - 1) % len(q)]
            r.append(0); R[x] = r
    def mul(s, x, y):
        if x == 0: return y
        if y == 0: return 0
        r = s.R[x]; return r[(y - 1) % len(r)]
    def val(s, x):
        return s.n if x == 0 else (x & -x).bit_length() - 1
    def sub(s, gens, cap):
        S, new = {0}, set(gens)
        while new:
            S |= new
            if len(S) > cap: return None
            new = {s.mul(a, b) for a in S for b in S} - S
        return sorted(S)

class Table:
    """Labels 0..n-1, product table m, identity e, levels 0..top with top = level of e."""
    def __init__(s, m, lev, e, names=None):
        s.m, s.lev, s.e, s.N, s.top, s.names = m, lev, e, len(m), max(lev), names
        one = {}
        for i, l in enumerate(lev): one.setdefault(l, i)
        s.act = [[lev[r[one[i]]] for i in range(s.top + 1)] for r in m]
    def power(s, x, y, r):
        for _ in range(r): y = s.m[x][y]
        return y
    def length(s, x):
        return s.act[x].index(s.top)
    def laws(s):
        m = s.m
        return all(m[s.e][x] == x and m[x][s.e] == s.e for x in range(s.N)) and all(
            [X[v] for v in m[y]] == [m[X[y]][v] for v in X] for X in m for y in range(s.N))
    def order(s, r):
        return all((s.power(x, y, r) == s.e) == (s.lev[x] <= s.lev[y])
                   for x in range(s.N) for y in range(s.N))
    def traj(s, x):
        out, i = [], s.lev[x]
        while i < s.top: out.append(i); i = s.act[x][i]
        return tuple(out)
    def roots(s, l):
        return [x for x in range(s.N) if s.lev[x] == l and s.m[x][x] == s.e]

def table(L, els, quotient=False):
    lv = sorted({L.val(x) for x in els}); pos = {v: i for i, v in enumerate(lv)}
    cl = {x: (pos[L.val(x)] if quotient else i) for i, x in enumerate(els)}
    while quotient:                       # coarsest congruence inside 'same level'
        k = len(set(cl.values())); nm = {}
        sig = {x: (cl[x], tuple(cl[L.mul(x, p)] for p in els), tuple(cl[L.mul(p, x)] for p in els)) for x in els}
        cl = {x: nm.setdefault(sig[x], len(nm)) for x in els}
        if len(nm) == k: break
    rep = {}
    for x in els: rep.setdefault(cl[x], x)
    K = sorted(rep)
    return Table([[cl[L.mul(rep[a], rep[b])] for b in K] for a in K],
                 [pos[L.val(rep[a])] for a in K], cl[0], [rep[a] for a in K])

def add_row(B, x, T):
    """Theorem 1: adjoin t with y.t = y*x, t.y = T(y), t.t = T(x)."""
    n, e = B.N, B.e
    m = [list(r) + [r[x]] for r in B.m]; m[e][n] = n
    m.append([T[y] for y in range(n)] + [T[x]])
    return Table(m, B.lev + [B.lev[x]], e)

# 1. Theorem 1. A row t with four moves, cut above d, is the new row of a one-row extension of B.
#    2 => 1: read off x = v^3(t') and check (1).  1 => 2: extend again from x and T.
four = given = cont = 0
for n in (5, 6, 7):
    L = Laver(n); A = table(L, range(2 ** n))
    for t in range(1, 2 ** n):
        tr = A.traj(t)
        if len(tr) != 4: continue
        four += 1
        a, b, c, d = tr
        p = A.roots(d + 1)[0]
        els = sorted({A.m[p][z] for z in range(A.N)})          # the cut table, levels <= d
        B = [z for z in els if A.power(z, z, 3) == A.e]         # its order-3 part
        t1 = A.m[p][t]; E = B + [t1]                            # the new row, cut above d
        assert t1 not in B and all(A.m[y][z] in (E if y == A.e else B) for y in E for z in E)
        ix = {z: i for i, z in enumerate(E)}; new = len(B)
        G = Table([[ix[A.m[y][z]] for z in E] for y in E], [min(A.lev[z], d + 1) for z in E], ix[A.e])
        assert G.laws() and G.order(4) and G.traj(new) == (a, b, c, d)
        BT = Table([r[:new] for r in G.m[:new]], G.lev[:new], G.e)
        assert set(BT.lev) == set(range(d + 2)) and BT.order(3)
        given += 1                                             # a one-row extension G of BT is given
        T = G.m[new][:new]
        v = next(i for i in range(new) if BT.lev[i] == d)
        x0 = G.power(v, new, 3)                                # the row of the proof of 2 => 1
        xs = [x for x in range(BT.N) if BT.traj(x) == (a, b, c)
              and all(BT.m[x][z] == BT.power(v, T[z], 3) for z in range(BT.N))]
        assert x0 in xs
        for x in xs:
            Q = add_row(BT, x, T)
            assert Q.laws() and Q.order(4) and Q.traj(Q.N - 1) == (a, b, c, d)
            cont += 1
            for z in range(BT.N):                              # Proposition 4
                if BT.lev[z] < c and c in BT.act[z]:
                    j = BT.act[z].index(c); w = BT.m[x][z]
                    assert BT.length(w) == BT.act[x][j] and all(BT.act[w][i] < d for i in range(BT.act[x][j]))
print("Theorem 1: rows with exactly four moves:", four, "; one-row extensions given by them:", given,
      "; pairs (x, T) extended again:", cont)

# 2. The fixing lemma, Theorem 6 and the observation on x*x.
random.seed(1)
tabs = rows = full = obs = 0
for n in (5, 6, 7, 8, 9, 12):
    L = Laver(n); seen = set()
    for _ in range(4000):
        g = [random.randrange(1, 2 ** n) for _ in range(random.randint(1, 4))]
        g = [x for x in g if L.mul(x, L.mul(x, L.mul(x, x))) == 0]
        S = L.sub(g, 45) if g else None
        if not S or tuple(S) in seen: continue
        seen.add(tuple(S)); A = table(L, S, quotient=True); tabs += 1
        root = {}
        for l in range(A.top + 1):
            r = A.roots(l); assert len(r) == 1; root[l] = r[0]
        for y in range(A.N):
            for l in range(A.lev[y] + 1):
                for z in range(A.N):
                    h = A.m[root[l]][z]; assert A.m[y][h] == h
        for x in range(A.N):
            if x == A.e: continue
            xx = A.m[x][x]
            obs += any(A.act[xx][i] > A.act[x][i] for i in range(A.top))
            tr = A.traj(x)
            if len(tr) < 3: continue
            a, b, c = tr
            if A.act[x][b - 1] >= A.length(x): continue
            rows += 1; full += A.length(x) == c
            beta = A.act[x][A.act[x][b - 1]]; P = root[beta + 1]
            X, Y = A.m[P][x], A.m[P][xx]
            first = next(i for i in range(A.top + 1) if A.act[X][i] >= A.length(Y))
            assert first == b and A.act[Y][b] == c and A.length(A.m[Y][X]) == b
print("tables:", tabs, "; rows in Theorem 6:", rows, "; of these alive at every level below c:", full)
print("rows with (x*x)(i) > x(i) for some i:", obs)

# 3. The 28-element table: the necessary condition holds there although C fails.
L = Laver(5); A = table(L, L.sub([25, 2], 99), quotient=True)
a, b, c, d = 0, 1, 2, 4
x = A.names.index(25); ok = True
for z in range(A.N):
    if A.lev[z] < c and c in A.act[z]:
        j = A.act[z].index(c); w = A.m[x][z]
        ok &= A.length(w) == A.act[x][j] and all(A.act[w][i] < d for i in range(A.act[x][j]))
print("28 labels, row 25, marks 0,1,2,4: condition of Proposition 4 holds:", ok)

# 4. Proposition 7: a row alive below c whose square dies below c.
S = """10 10 10 10 10 10 10 10 10 10 10 / 5 6 6 6 5 8 8 9 10 10 10 / 5 5 5 5 5 10 10 10 10 10 10
/ 5 6 6 6 5 8 8 10 10 10 10 / 8 8 8 8 8 10 10 10 10 10 10 / 0 0 0 0 0 10 10 10 10 10 10
/ 0 4 4 4 0 8 8 10 10 10 10 / 0 2 2 2 0 5 5 10 10 10 10 / 0 2 2 2 0 5 5 7 10 10 10
/ 0 3 2 3 4 5 6 7 8 10 10 / 0 1 2 3 4 5 6 7 8 9 10"""
m = [[int(v) for v in r.split()] for r in S.split("/")]
A = Table(m, [0, 0, 0, 0, 0, 1, 1, 2, 3, 4, 5], 10)
assert A.laws() and A.order(3) and A.act[1] == [1, 3, 4, 5, 5, 5]
assert m[1][1] == 6 and A.act[6] == [0, 3, 5, 5, 5, 5]
f = lambda y: 11 if y == 10 else y                             # new label r = 10 on a new level 5, e = 11
m = [[f(v) for v in r[:10]] + [11, 11] for r in m[:10]] + [list(range(10)) + [11, 11], list(range(12))]
A = Table(m, [0, 0, 0, 0, 0, 1, 1, 2, 3, 4, 5, 6], 11)
assert A.laws() and A.order(3)
R = [x for x in range(12) if A.traj(x)[:3] == (0, 1, 3)]
F1 = [x for x in R if all(A.act[x][j] < 5 for j in range(3))]
F2 = [x for x in F1 if all(A.act[A.m[x][x]][j] < 5 for j in range(3))]
assert not any(A.traj(x)[:3] == (1, 3, 5) for x in range(12))   # so this is no witness of F
print("12 labels, levels 0,1,3,5: rows 0->1->3:", R, "; with the bound of F:", F1, "; with (2) as well:", F2)
print("seconds: %.1f" % (time.time() - T0))
