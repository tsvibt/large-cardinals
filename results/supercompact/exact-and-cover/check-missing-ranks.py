#!/usr/bin/env python3
"""Finite checks for Missing-ranks-and-matchings.md, Part A (Bids to the original question).

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the
direction of Tsvi Benson-Tilsen. Not peer reviewed. Standard library only.
Run: python3 check-missing-ranks.py

What is checked
 1. The truth tables of NOT, AND, OR, miss and the order comparison, for values -1..40, under two
    readings of a rank in a pair that contains -1. Also that the old test [z<0] is always 0.
 2. Every atom of a test on maps, compiled to ONE rank expression built only from the allowed
    operations, against a direct evaluation with an explicit "undefined" (Python None).
 3. The whole scoring: the score of a padded row in Bids equals the score in the original
    question, and the score of a comparison row equals the score of its payload. The last run
    has n = r+3, so that a comparison row has a second copy of its point Q (added after review).
Nothing here tests the quantified implication itself.
"""
import itertools, random, sys, time

# ---------- expressions: only the operations allowed in Bids ----------
ZERO, ONE = ('c', 0), ('c', 1)
def Max(i, j): return ('M', i, j)            # maximum of entry j of row i (both from 0)
def Score(i): return ('s', i)                # score of lower row i >= 1
def InEntry(i, j, z): return ('E', i, j, z)  # rank of z in entry j of row i
def InPair(p, q, z): return ('P', p, q, z)   # rank of z in the pair {p, q}

def lt(p, q): return InPair(p, q, q)         # [p<q]
def NOT(i): return lt(i, ONE)
def AND(i, j): return lt(NOT(i), j)
def OR(i, j): return NOT(AND(NOT(i), NOT(j)))
def ALL(xs):
    out = ONE
    for x in xs: out = AND(out, x)
    return out
def eq(p, q): return AND(NOT(lt(p, q)), NOT(lt(q, p)))       # for p, q >= 0
def miss(z): return NOT(OR(lt(ZERO, z), lt(z, ONE)))
def below(p, q): return OR(lt(p, q), AND(miss(p), NOT(miss(q))))   # true order, -1 lowest
def clean(b): return lt(InPair(b, b, ONE), ONE)              # 1 if b = 1, else 0
def miss2(z): return NOT(OR(clean(lt(ZERO, z)), lt(z, ONE)))
def below2(p, q): return OR(clean(lt(p, q)), AND(miss2(p), NOT(miss2(q))))

def entry_rank(S, z): return sum(1 for y in S if y < z) if z in S else -1
def pair_rank(p, q, z):                      # the formula of the note, read literally
    if z != p and z != q: return -1
    return sum(1 for y in {p, q} if 0 <= y < z)
def pair_rank_strict(p, q, z):               # other reading: -1 never has a rank
    return -1 if z == -1 else pair_rank(p, q, z)

def compile_expr(e, pr=pair_rank):
    """Straight-line code for the expression, equal subexpressions computed once."""
    lines, names = [], {}
    def go(x):
        if x in names: return names[x]
        if x[0] == 'c': return str(x[1])
        if x[0] == 'M': code = 'max(W[%d][%d])' % (x[1], x[2])
        elif x[0] == 's': code = 'S[%d]' % x[1]
        elif x[0] == 'E': code = 'er(W[%d][%d],%s)' % (x[1], x[2], go(x[3]))
        elif x[0] == 'P': code = 'pr(%s,%s,%s)' % (go(x[1]), go(x[2]), go(x[3]))
        elif x[0] == 'v': code = 'W[%d]' % x[1]
        n = names[x] = 'a%d' % len(names)
        lines.append('    %s=%s' % (n, code))
        return n
    r = go(e)
    env = {'er': entry_rank, 'pr': pr}
    exec('def f(W,S):\n' + '\n'.join(lines) + '\n    return ' + r, env)
    return env['f']

# ---------- 1. truth tables ----------
def tables(top=40):
    V = range(-1, top + 1); a, b = ('v', 0), ('v', 1)
    F = lambda e, pr=pair_rank: compile_expr(e, pr)
    old = F(lt(a, ZERO)); assert all(old([z], 0) == 0 for z in V)
    for pr, ms, bl, le in ((pair_rank, miss, below, lt), (pair_rank, miss2, below2, None),
                           (pair_rank_strict, miss2, below2, None)):
        m, c = F(ms(a), pr), F(bl(a, b), pr)
        plain = F(le(a, b) if le else clean(lt(a, b)), pr)
        for p in V:
            assert m([p], 0) == (1 if p == -1 else 0)
            for q in V:
                assert c([p, q], 0) == (1 if p < q else 0)
                assert plain([p, q], 0) == (1 if 0 <= p < q else 0)
        for i in (0, 1):
            assert F(NOT(a), pr)([i], 0) == 1 - i
            for j in (0, 1):
                assert F(AND(a, b), pr)([i, j], 0) == (i & j)
                assert F(OR(a, b), pr)([i, j], 0) == (i | j)
    strict = F(miss(a), pair_rank_strict)
    bad = [z for z in V if strict([z], 0) != (1 if z == -1 else 0)]
    print('1. tables correct for all values -1..%d; [z<0] is 0 throughout;' % top)
    print('   without clean(), the other reading of pairs breaks miss at z in', bad)

# ---------- tests of the original question ----------
# letters: ('u',j) or (i,j) for letter j of v_i;  basic terms: ('h',letter), ('sc',i)
# terms: basic, or ('ev',letter,basic);  tests: ('map',L) ('def',L,b) ('lt',s,t) not/and/or
def signature(r, t):
    L = [('u', j) for j in range(r)] + [(i, j) for i in range(1, t + 1) for j in range(r)]
    B = [('h', l) for l in L] + [('sc', i) for i in range(1, t + 1)]
    return L, B, B + [('ev', l, b) for l in L for b in B]
def atoms(r, t):
    L, B, T = signature(r, t)
    return ([('map', l) for l in L] + [('def', l, b) for l in L for b in B] +
            [('lt', p, q) for p in T for q in T if p != q])

def direct(test, u, v, sc):
    """Truth of a test with an explicit undefined value."""
    def let(l): return u[l[1]] if l[0] == 'u' else v[l[0] - 1][l[1]]
    def val(t):
        if t[0] == 'h': return max(let(t[1]))
        if t[0] == 'sc': return sc[t[1] - 1]
        S, z = let(t[1]), val(t[2])
        return sorted(S).index(z) if len(S) > 1 and z in S else None
    def go(b):
        if b[0] == 'map': return len(let(b[1])) > 1
        if b[0] == 'def': return val(('ev', b[1], b[2])) is not None
        if b[0] == 'lt':
            p, q = val(b[1]), val(b[2])
            return p is not None and q is not None and p < q
        if b[0] == 'not': return not go(b[1])
        if b[0] == 'and': return go(b[1]) and go(b[2])
        if b[0] == 'or': return go(b[1]) or go(b[2])
    return go(test)

def encode(test, missing=miss):
    """The same test as a rank expression on padded rows: u is row 0, v_i is row i+1."""
    def pos(l): return (0, l[1]) if l[0] == 'u' else (l[0] + 1, l[1])
    def val(t):
        if t[0] == 'h': return Max(*pos(t[1]))
        if t[0] == 'sc': return Score(t[1] + 1)
        return InEntry(*pos(t[1]), val(t[2]))
    def plain(l): i, j = pos(l); return lt(InEntry(i, j, Max(i, j)), ONE)
    def guard(t): return [NOT(plain(t[1]))] if t[0] == 'ev' else []
    def go(b):
        if b[0] == 'map': return NOT(plain(b[1]))
        if b[0] == 'def': return AND(NOT(plain(b[1])), NOT(missing(val(('ev', b[1], b[2])))))
        if b[0] == 'lt': return ALL(guard(b[1]) + guard(b[2]) + [lt(val(b[1]), val(b[2]))])
        if b[0] == 'not': return NOT(go(b[1]))
        if b[0] == 'and': return AND(go(b[1]), go(b[2]))
        if b[0] == 'or': return OR(go(b[1]), go(b[2]))
    return go(test)

def subsets(N):
    return [tuple(s) for k in range(1, N + 1) for s in itertools.combinations(range(N), k)]

def check_atoms(N=5):
    rows = subsets(N); tot = bad_old = 0; broken = lambda z: lt(z, ZERO)
    for a in atoms(1, 1):
        f = compile_expr(encode(a)); g = compile_expr(encode(a, broken))
        for u in rows:
            for w in rows:
                for s in range(N):
                    want = 1 if direct(a, (u,), ((w,),), (s,)) else 0
                    W, S = ((u,), None, (w,)), (None, None, s)
                    assert f(W, S) == want, (a, u, w, s)
                    bad_old += g(W, S) != want; tot += 1
    print('2. r=t=1: all %d atoms on all letters over %d points: %d cases agree;'
          % (len(atoms(1, 1)), N, tot))
    print('   with the old test [z<0] in place of miss, %d of them are wrong' % bad_old)
    rng = random.Random(5); A = atoms(2, 2); n = 0
    for a in rng.sample(A, 300):
        f = compile_expr(encode(a))
        for _ in range(200):
            x = [rng.choice(rows) for _ in range(6)]; s = (rng.randrange(N), rng.randrange(N))
            W = (x[:2], None, x[2:4], x[4:]); u, v = x[:2], (x[2:4], x[4:])
            assert f(W, (None, None) + s) == (1 if direct(a, u, v, s) else 0); n += 1
    print('   r=t=2: 300 of %d atoms, %d random cases agree' % (len(A), n))

# ---------- 3. the whole scoring ----------
def full_expression(test, r, t, n):
    def pl(i, j): return lt(InEntry(i, j, Max(i, j)), ONE)
    def Pad(i): return ALL(x for j in range(r, n) for x in (pl(i, j), eq(Max(i, j), Max(i, 0))))
    def Con(i, z): return ALL(x for j in range(n) for x in (pl(i, j), eq(Max(i, j), z)))
    one = ALL([Pad(0)] + [Pad(i) for i in range(2, t + 2)] + [Con(1, Max(2, 0)), encode(test)])
    two = ALL([pl(0, j) for j in range(n)] + [lt(Max(0, j), Max(0, r)) for j in range(r)] +
              [eq(Max(0, j), Max(0, r)) for j in range(r + 1, n - 1)] + [Pad(2)] +
              [x for j in range(r) for x in (pl(2, j), eq(Max(2, j), Max(0, j)))] +
              [Con(1, Score(2))])
    return OR(one, two)

def height(u): return max(map(max, u))

def check_scores(test, r, t, letters, every_row=False, n=None):
    """D = all n-rows over `letters` (closed under taking maxima and members)."""
    n = n or max(r + 2, t + 1); used = max(t + 1, 2)   # slots after `used` are not read by E
    f = compile_expr(full_expression(test, r, t, n))
    D = sorted(itertools.product(letters, repeat=n), key=height); sB = {}; fired = 0
    def padded(w): return all(x == (max(w[0]),) for x in w[r:])
    def probe(w):
        q = w[r]
        return (all(len(x) == 1 for x in w) and all(x < q for x in w[:r])
                and all(x == q for x in w[r:n - 1]))
    for u in D:
        h = best = height(u)
        if padded(u) or probe(u) or every_row:
            low = [w for w in D if height(w) < h]
            for ws in itertools.product(low, repeat=used):
                if f((u,) + ws, (None,) + tuple(sB[w] for w in ws)) == 1:
                    assert padded(u) != probe(u); fired += 1
                    best = min(best, height(ws[0]))
        sB[u] = best
    sO = {}
    for u in sorted(itertools.product(letters, repeat=r), key=height):
        h = best = height(u); low = [v for v in sO if height(v) < h]
        for vs in itertools.product(low, repeat=t):
            if max(vs[0][0]) < best and direct(test, u, vs, [sO[v] for v in vs]):
                best = max(vs[0][0])
        sO[u] = best
        assert sB[u + ((max(u[0]),),) * (n - r)] == best, (test, u)
    k = 0
    for w in D:
        if probe(w): assert sB[w] == sO[w[:r]], (test, w); k += 1
    return sum(sO[u] < height(u) for u in sO), k, fired

def random_test(A, rng, depth=2):
    if depth == 0: return rng.choice(A)
    x = random_test(A, rng, depth - 1)
    if rng.random() < .3: return ('not', x)
    return (rng.choice(('and', 'or')), x, random_test(A, rng, depth - 1))

def main():
    t0 = time.time(); tables(); check_atoms()
    A, full = atoms(1, 1), subsets(3); dec = pr = 0
    for a in A:
        for test in (a, ('not', a)):
            d, k, _ = check_scores(test, 1, 1, full); dec += d; pr += k
    print('3. r=t=1, n=3, all rows over 3 points: all %d atoms and their negations agree' % len(A))
    print('   (%d scores below the height, %d comparison rows)' % (dec, pr))
    rng = random.Random(7)
    undefined = ('not', ('def', (1, 0), ('h', ('u', 0))))
    check_scores(('and', undefined, ('map', (1, 0))), 1, 1, full, every_row=True)
    print('   one test that asks for an undefined value: every row, padded or not, was tried')
    L4 = [(0,), (1,), (2,), (3,), (0, 2), (1, 2), (0, 1, 3)]
    d = sum(check_scores(random_test(A, rng), 1, 1, L4)[0] for _ in range(6))
    print('   6 random tests, r=t=1, 4 points, 7 letters: agree (%d scores below the height)' % d)
    d = sum(check_scores(random_test(atoms(1, 2), rng), 1, 2, full)[0] for _ in range(4))
    print('   4 random tests, r=1, t=2, 3 points: agree (%d scores below the height)' % d)
    d = sum(check_scores(random_test(atoms(2, 1), rng), 2, 1, full)[0] for _ in range(3))
    print('   3 random tests, r=2, t=1, n=4, 3 points: agree (%d scores below the height)' % d)
    d = sum(check_scores(random_test(A, rng), 1, 1, full, n=4)[0] for _ in range(4))
    print('   4 random tests, r=t=1, n=4=r+3, 3 points: agree (%d scores below the height)' % d)
    print('all checks passed in %.0f seconds' % (time.time() - t0))

if __name__ == '__main__':
    sys.setrecursionlimit(10000); main()
