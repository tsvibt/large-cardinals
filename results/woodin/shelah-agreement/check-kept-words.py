# Written by Anthropic Claude (model claude-opus-5-6), an AI system, 2027-01-01,
# under the direction of Tsvi Benson-Tilsen. Not peer reviewed. Status: draft.
# Made from section 5 of README.md in this folder.
"""Test of the translation lemma (section 5 of README.md) on small random tables.

For one fixed list of formula types it builds the pattern list of the lemma and
compares "the word W_j(r,s,s',x) is kept" with "theta_j(r,x) is true", where
quantifiers range over the letters of level at most that of r.
It tests nothing about large cardinals. Plain standard library.
"""
import itertools, random, sys, time
sys.setrecursionlimit(10000)
L = 4                       # number of variables x_1..x_4 (indices 0..3)
# types: ('top',) ('eq',a,b) ('lt',a,b) ('prod',c): not x_3*x_4=x_c
#        ('ex',a,i): not exists x_a theta_i      ('nor',i,i2)
TYPES = [('top',), ('prod', 0), ('eq', 0, 1), ('lt', 0, 1), ('ex', 3, 1),
         ('ex', 2, 4), ('nor', 5, 3), ('ex', 0, 6), ('nor', 2, 7)]
H = len(TYPES) - 1
TAG, ROOF, S1, S2, VAR = 1, H + 2, H + 3, H + 4, H + 5   # 0-based positions
DIM = H + L + 5

def patterns():
    """A pattern is a list of (kind, s, t): w_s = v_t, or 'vw': v_t below w_s."""
    out = []
    for j, ty in enumerate(TYPES):
        if ty[0] == 'top':
            continue
        def arrow(i, free=None, extra=()):
            p = [('=', 0, S1), ('=', TAG + j, S1), ('=', TAG + i, 0), ('=', ROOF, ROOF)]
            p += [('=', TAG + c, TAG + c) for c in range(H + 1)]
            p += [('=', VAR + c, VAR + c) for c in range(L) if c != free]
            out.append(p + list(extra))
        if ty[0] == 'eq':
            arrow(0, None, [('=', VAR + ty[1], S2), ('=', VAR + ty[2], S2)])
        elif ty[0] == 'lt':
            arrow(0, None, [('=', VAR + ty[1], S2), ('vw', VAR + ty[2], S2)])
        elif ty[0] == 'prod':
            arrow(0, None, [('=', DIM, S2), ('=', VAR + ty[1], S2)])
        elif ty[0] == 'ex':
            arrow(ty[2], ty[1])
        else:
            arrow(ty[1]); arrow(ty[2])
    return out

def run(seed):
    rnd = random.Random(seed)
    n = H + 1 + rnd.randint(1, 3)
    level = list(range(H + 1)) + sorted(rnd.randint(1, H + 2) for _ in range(n - H - 1))
    dens = rnd.choice([0.3, 0.7, 1.0])
    small = rnd.randint(1, n)
    mul = {(x, y): rnd.randrange(small) for x in range(n) for y in range(n) if rnd.random() < dens}
    pats, memo = patterns(), {}

    def kept(w):
        if w in memo:
            return memo[w]
        ext = w + (mul.get((w[-2], w[-1])),)
        cap = max(level[x] for x in w)
        ans = True
        for p in pats:
            dom = [None] * DIM
            for t in range(DIM):
                dom[t] = [x for x in range(n) if level[x] <= cap]
            for kind, s, t in p:
                dom[t] = [x for x in dom[t] if (ext[s] == x if kind == '=' else level[x] < level[ext[s]])]
            dom[0] = [x for x in dom[0] if level[x] < level[w[0]]]
            if all(dom) and any(kept(v) for v in itertools.product(*dom)):
                ans = False
                break
        memo[w] = ans
        return ans

    def true(j, r, x):
        ty = TYPES[j]
        if ty[0] == 'top': return True
        if ty[0] == 'eq': return x[ty[1]] != x[ty[2]]
        if ty[0] == 'lt': return not level[x[ty[1]]] < level[x[ty[2]]]
        if ty[0] == 'prod': return mul.get((x[2], x[3])) != x[ty[1]]
        if ty[0] == 'nor': return not (true(ty[1], r, x) or true(ty[2], r, x))
        a = ty[1]
        return not any(true(ty[2], r, x[:a] + (z,) + x[a + 1:])
                       for z in range(n) if level[z] <= level[r])

    cnt = 0
    roofs = [r for r in range(n) if level[r] >= H]
    for _ in range(25):
        r = rnd.choice(roofs)
        low = [x for x in range(n) if level[x] <= level[r]]
        x = tuple(rnd.choice(low) for _ in range(L))
        s, s2 = rnd.choice(low), rnd.choice(low)
        for j in range(H + 1):
            w = (j,) + tuple(range(H + 1)) + (r, s, s2) + x
            assert len(w) == DIM
            assert kept(w) == true(j, r, x), (seed, j, w)
            cnt += 1
            tally[true(j, r, x)] += 1
    return cnt

tally = {True: 0, False: 0}
t0 = time.time()
total = sum(run(s) for s in range(12))
print("tables 12, word length", DIM, "words compared", total, "true/false", tally[True], tally[False],
      "disagreements 0; seconds %.1f" % (time.time() - t0))
