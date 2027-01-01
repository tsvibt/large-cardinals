#!/usr/bin/env python3
# Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the
# direction of Tsvi Benson-Tilsen, to accompany Greedy-words-first-letter.md. Not peer reviewed.
# Status: draft. Plain standard library. What it printed and how long it ran: see the note, section 10.
"""Compile guarded programs to literal coordinate patterns and run the greedy rule on finite orders.

The compiler follows the transition table of the note (rows 1 to 17). The greedy rule is the one of
GW: w is kept iff there is no lexicographically earlier kept v that w matches on a listed pattern.
It is evaluated lazily on the full dictionary L^d: for one w every pattern is solved for v by reading
off the listed equalities, every unlisted position of v runs through all of L, the product equation
is checked on v, v < w is checked as Python tuples, and the same rule is applied to v.
Nothing in the evaluator knows what a register or a state is.
"""
import itertools, random, sys, time
sys.setrecursionlimit(1000000)

# terms: ('c',i) tag constant, ('v',name) variable; the stage variable is ('v','@')
# formulas: ('lt',s,t) ('eq',s,t) ('mul',s,t,r) ('not',F) ('or',F,G) ('ex',name,F) ('call',R,s,args)

class Compiler:
    def __init__(self, blocks, roots, ntags, digits):
        """blocks: list of dicts R -> (args, body); roots: list of (args, body), variable 'z' allowed."""
        self.blocks, self.roots, self.ntags, self.digits = blocks, roots, ntags, digits
        self.blockof = {R: i + 1 for i, b in enumerate(blocks) for R in b}
        self.argsof = {R: b[R][0] for b in blocks for R in b}
        p = len(blocks)
        self.k = 0
        self.regs = {}
        jobs = [(i + 1, R, *b[R]) for i, b in enumerate(blocks) for R in b]
        jobs += [(p + 1, ('root', j), args, body) for j, (args, body) in enumerate(roots)]
        for ph, name, args, body in jobs:       # one data register per variable, D_0 for z
            m = {'z': 0}
            for a in args: m[a] = len(m)
            self.collect(body, m)
            self.regs[name] = m
            self.k = max(self.k, max(m.values()))
        # positions, 0-based: Z, tags, phase digits, stage, gate digits, D_0..D_k, U, V; then E
        self.Z = 0
        self.T = [1 + i for i in range(ntags)]
        q = 1 + ntags
        self.PH = list(range(q, q + digits)); q += digits
        self.ST = q; q += 1
        self.GA = list(range(q, q + digits)); q += digits
        self.D = list(range(q, q + self.k + 1)); q += self.k + 1
        self.U, self.V = q, q + 1
        self.d = q + 2
        self.E = self.d
        self.patterns, self.exaux = [], []
        self.ent = {}
        plan = []
        for ph in range(1, p + 2):              # gates: inner states first, then pre, then ent
            mine = [job for job in jobs if job[0] == ph]
            states = {}
            g = 0
            for _, name, args, body in mine:
                g = self.number(body, name, (), states, g)
            for _, name, *_ in mine: states[name, 'pre'] = g; g += 1
            for _, name, *_ in mine:
                if ph <= p: states[name, 'ent'] = g; self.ent[name] = (ph, g); g += 1
            plan.append((ph, mine, states))
            assert g <= ntags ** digits, ('too many gates', g)
        self.top, self.O0, self.O1 = (0, 2), (0, 0), (0, 1)
        C, D, T0 = self.copy(), self.D, self.T[0]
        self.add(self.O0, self.O1, self.fixed(ST=D[0]))                                    # row 15
        for ph, mine, states in plan:
            for _, name, args, body in mine:
                lab = lambda key: (ph, states[key])
                if ph <= p:
                    self.add(lab((name, 'ent')), lab((name, 'pre')), C)                    # row 3
                else:
                    j = name[1]
                    self.add((p + 2, j), lab((name, 'pre')),
                             self.fixed(data={0: self.Z, **{i: D[i] for i in range(1, len(args) + 1)}}))  # row 1
                self.add(lab((name, 'pre')), lab((name, ())), C)                           # rows 2, 4
                self.compile(body, name, (), states, ph)

    def collect(self, F, m):
        if F[0] == 'ex':
            assert F[1] not in m; m[F[1]] = len(m); self.collect(F[2], m)
        elif F[0] == 'not': self.collect(F[1], m)
        elif F[0] == 'or': self.collect(F[1], m); self.collect(F[2], m)

    def number(self, F, name, path, states, g):
        kids = {'not': [1], 'or': [1, 2], 'ex': [2]}.get(F[0], [])
        for c in kids: g = self.number(F[c], name, path + (c,), states, g)
        states[name, path, '*'] = g; states[name, path] = g + 1
        return g + 2

    def digitsof(self, x):
        out = []
        for _ in range(self.digits): out.append(x % self.ntags); x //= self.ntags
        return out[::-1]

    def copy(self, free=None):
        return [(self.ST, self.ST)] + [(r, r) for r in self.D if r != free] + \
               [(self.T[0], self.U), (self.T[0], self.V)]

    def fixed(self, ST=None, data={}, U=None, V=None, extra=()):
        T0 = self.T[0]
        pick = lambda x: T0 if x is None else x
        return [(pick(ST), self.ST)] + [(data.get(i, T0), r) for i, r in enumerate(self.D)] + \
               [(pick(U), self.U), (pick(V), self.V)] + list(extra)

    def add(self, src, dst, rest):
        pat = [(self.T[0], self.Z)] + [(t, t) for t in self.T]
        pat += [(r, self.T[x]) for r, x in zip(self.PH, self.digitsof(src[0]))]
        pat += [(r, self.T[x]) for r, x in zip(self.GA, self.digitsof(src[1]))]
        pat += [(self.T[x], r) for r, x in zip(self.PH, self.digitsof(dst[0]))]
        pat += [(self.T[x], r) for r, x in zip(self.GA, self.digitsof(dst[1]))]
        self.patterns.append(sorted(set(pat + rest)))

    def compile(self, F, name, path, states, ph):
        here, aux = (ph, states[name, path]), (ph, states[name, path, '*'])
        sub = lambda c: (ph, states[name, path + (c,)])
        m = self.regs[name]
        rho = lambda s: self.T[s[1]] if s[0] == 'c' else self.ST if s[1] == '@' else self.D[m[s[1]]]
        C, op = self.copy(), F[0]
        if op == 'not':
            self.add(here, sub(1), C); self.compile(F[1], name, path + (1,), states, ph); return
        if op == 'lt':
            self.add(here, self.O0, self.fixed(ST=rho(F[2]), data={0: rho(F[1])})); return
        self.add(here, aux, C)
        if op == 'or':
            for c in (1, 2): self.add(aux, sub(c), C); self.compile(F[c], name, path + (c,), states, ph)
        elif op == 'ex':
            r = self.D[m[F[1]]]
            self.add(aux, sub(2), self.copy(free=r)); self.exaux.append((name, path, aux, r, F))
            self.compile(F[2], name, path + (2,), states, ph)
        elif op == 'eq':
            self.add(aux, self.top, self.fixed(data={0: rho(F[1])}, extra=[(rho(F[2]), self.D[0])]))
        elif op == 'mul':
            self.add(aux, self.top, self.fixed(U=rho(F[1]), V=rho(F[2]), extra=[(rho(F[3]), self.E)]))
        elif op == 'call':
            self.add(aux, self.ent[F[1]], self.fixed(ST=rho(F[2]),
                     data={i + 1: rho(t) for i, t in enumerate(F[3])}))

    def word(self, tags, label, Z, ST, data):
        w = [tags[0]] * self.d
        w[self.Z] = Z
        for r, t in zip(self.T, tags): w[r] = t
        for r, x in zip(self.PH, self.digitsof(label[0])): w[r] = tags[x]
        for r, x in zip(self.GA, self.digitsof(label[1])): w[r] = tags[x]
        w[self.ST] = ST
        for i, v in data.items(): w[self.D[i]] = v
        return tuple(w)

    def rootword(self, tags, j, z, u):
        return self.word(tags, (len(self.blocks) + 2, j), z, tags[0], {i + 1: x for i, x in enumerate(u)})

class Greedy:
    """The plain greedy rule on the full dictionary range(n)^d, evaluated lazily."""
    def __init__(self, n, mul, patterns, d):
        self.n, self.mul, self.d, self.memo = n, mul, d, {}
        self.pats = [(pat, [t for t in range(d) if all(b != t for _, b in pat)]) for pat in patterns]
    def matches(self, w):
        d = self.d
        for pat, free in self.pats:
            v, want, ok = [None] * d, None, True
            for s, t in pat:
                if t == d:
                    if want is not None and want != w[s]: ok = False; break
                    want = w[s]
                elif v[t] is None: v[t] = w[s]
                elif v[t] != w[s]: ok = False; break
            if not ok: continue
            for fill in itertools.product(range(self.n), repeat=len(free)):
                for t, x in zip(free, fill): v[t] = x
                if want is not None and self.mul.get((v[d - 2], v[d - 1])) != want: continue
                if tuple(v) < w: yield tuple(v)
    def kept(self, w):
        if w not in self.memo: self.memo[w] = not any(self.kept(v) for v in self.matches(w))
        return self.memo[w]
    def first(self, w):
        return min((v for v in self.matches(w) if self.kept(v)), default=None)

class Direct:
    """Ordinary truth, with same-block calls guarded by stage < current stage."""
    def __init__(self, comp, n, mul, tags):
        self.c, self.n, self.mul, self.tags, self.memo = comp, n, mul, tags, {}
    def rel(self, R, s, args):
        key = (R, s, args)
        if key not in self.memo:
            i = self.c.blockof[R]; names, body = self.c.blocks[i - 1][R]
            self.memo[key] = self.ev(body, {'@': s, **dict(zip(names, args))}, i)
        return self.memo[key]
    def ev(self, F, a, blk):
        v = lambda s: self.tags[s[1]] if s[0] == 'c' else a[s[1]]
        op = F[0]
        if op == 'lt': return v(F[1]) < v(F[2])
        if op == 'eq': return v(F[1]) == v(F[2])
        if op == 'mul': return self.mul.get((v(F[1]), v(F[2]))) == v(F[3])
        if op == 'not': return not self.ev(F[1], a, blk)
        if op == 'or': return self.ev(F[1], a, blk) or self.ev(F[2], a, blk)
        if op == 'ex': return any(self.ev(F[2], {**a, F[1]: x}, blk) for x in range(self.n))
        s = v(F[2])
        if self.c.blockof[F[1]] == blk and not s < a['@']: return False
        return self.rel(F[1], s, tuple(v(t) for t in F[3]))

def randmul(rng, n):
    if rng.random() < .5:       # any partial function
        return {(x, y): rng.randrange(n) for x in range(n) for y in range(n) if rng.random() < .6}
    out = {}                    # increasing rows below the row name, as in an alphabet of GW
    for a in range(n):
        dom = [x for x in range(a) if rng.random() < .7]
        for x, y in zip(dom, sorted(rng.sample(range(a), len(dom)))): out[a, x] = y
    return out

def randformula(rng, depth, scope, callable_, ntags, fresh):
    term = lambda: ('v', rng.choice(scope)) if rng.random() < .85 else ('c', rng.randrange(ntags))
    if depth == 0 or rng.random() < .1:
        op = rng.choice(['lt', 'eq', 'mul', 'call', 'call'])
        if op == 'call' and callable_:
            R, ar = rng.choice(callable_)
            return ('call', R, term(), [term() for _ in range(ar)])
        return ('mul', term(), term(), term()) if op == 'mul' else ('lt' if op == 'call' else op, term(), term())
    op = rng.choice(['not', 'or', 'or', 'ex', 'ex'])
    if op == 'not': return ('not', randformula(rng, depth - 1, scope, callable_, ntags, fresh))
    if op == 'or': return ('or',) + tuple(randformula(rng, depth - 1, scope, callable_, ntags, fresh) for _ in 'ab')
    x = 'x%d' % next(fresh)
    return ('ex', x, randformula(rng, depth - 1, scope + [x], callable_, ntags, fresh))

def randprogram(rng, ntags):
    fresh = itertools.count()
    sig1, sig2 = [('P', 1)], [('A', 0), ('E', 1)]
    b1 = {'P': (['p'], randformula(rng, 4, ['@', 'p'], sig1, ntags, fresh))}
    b2 = {'A': ([], randformula(rng, 3, ['@'], sig1 + sig2, ntags, fresh)),
          'E': (['e'], randformula(rng, 3, ['@', 'e'], sig1 + sig2, ntags, fresh))}
    roots = [(['u1', 'u2'], randformula(rng, 4, ['z', 'u1', 'u2'], sig1 + sig2, ntags, fresh)) for _ in range(2)]
    return [b1, b2], roots

def fuzz(seed, programs, n, tags):
    """returns words tested, wrong with z >= tags[0], wrong with z < tags[0], least witnesses tested, wrong"""
    rng = random.Random(seed); tested = hi = lo = wit = witbad = true = 0
    for _ in range(programs):
        blocks, roots = randprogram(rng, len(tags))
        comp = Compiler(blocks, roots, len(tags), 5)
        mul = randmul(rng, n)
        G, T = Greedy(n, mul, comp.patterns, comp.d), Direct(comp, n, mul, tags)
        for j in range(len(roots)):
            for z, u1, u2 in itertools.product(range(n), repeat=3):
                truth = T.ev(roots[j][1], {'z': z, 'u1': u1, 'u2': u2}, 3)
                got = G.kept(comp.rootword(tags, j, z, (u1, u2)))
                tested += 1; true += truth
                if got != truth:
                    if z >= tags[0]: hi += 1
                    else: lo += 1
        for name, path, aux, reg, F in comp.exaux:      # least witness = first blocker
            if not isinstance(name, tuple): continue
            m = comp.regs[name]
            inv = {r: x for x, r in m.items()}
            for w in [w for w in list(G.memo) if w[comp.Z] == tags[0]
                      and [w[r] for r in comp.PH] == [tags[x] for x in comp.digitsof(aux[0])]
                      and [w[r] for r in comp.GA] == [tags[x] for x in comp.digitsof(aux[1])]][:40]:
                a = {x: w[comp.D[r]] for x, r in m.items()}
                least = next((x for x in range(n) if T.ev(F[2], {**a, F[1]: x}, 3)), None)
                v = G.first(w); wit += 1
                witbad += (None if v is None else v[reg]) != least
    return dict(words=tested, true=true, wrong_z_at_or_above_tag0=hi, wrong_z_below_tag0=lo,
                least_witness_tests=wit, least_witness_wrong=witbad)

V = lambda x: ('v', x)
def AND(*f): return ('not', OR(*[('not', g) for g in f]))
def OR(*f): return f[0] if len(f) == 1 else ('or', f[0], OR(*f[1:]))
def ALL(x, F): return ('not', ('ex', x, ('not', F)))
def IMP(F, G): return ('or', ('not', F), G)
def before(a, b, c, d):
    """(a,b) strictly before (c,d): by maximum, then lexicographically"""
    a, b, c, d = map(V, (a, b, c, d))
    lt = lambda s, t: ('lt', s, t); le = lambda s, t: ('not', ('lt', t, s)); eq = lambda s, t: ('eq', s, t)
    maxlt = OR(AND(lt(a, c), lt(b, c)), AND(lt(a, d), lt(b, d)))
    maxle = OR(AND(le(a, c), le(b, c)), AND(le(a, d), le(b, d)))
    return OR(maxlt, AND(maxle, OR(lt(a, c), AND(eq(a, c), lt(b, d)))))

def pairing(n, tags):
    """the recursion for P, section 6 of the note, against the true pairing index"""
    w = V('w1')
    body = AND(ALL('w1', IMP(('lt', w, V('@')), ('ex', 'a1', ('ex', 'b1', ('call', 'P', w, [V('a1'), V('b1')]))))),
               ALL('w2', IMP(('lt', V('w2'), V('@')), ALL('a2', ALL('b2', IMP(('call', 'P', V('w2'), [V('a2'), V('b2')]),
                   before('a2', 'b2', 'a', 'b')))))),
               ALL('a3', ALL('b3', IMP(before('a3', 'b3', 'a', 'b'), ('ex', 'w3', ('call', 'P', V('w3'), [V('a3'), V('b3')]))))))
    comp = Compiler([{'P': (['a', 'b'], body)}], [(['u1', 'u2'], ('call', 'P', V('z'), [V('u1'), V('u2')]))], len(tags), 6)
    G = Greedy(n, {}, comp.patterns, comp.d)
    order = sorted(itertools.product(range(n), repeat=2), key=lambda q: (max(q), q))
    bad = sum(G.kept(comp.rootword(tags, 0, c, (a, b))) != (order.index((a, b)) == c)
              for a in range(n) for b in range(n) for c in range(n))
    return dict(letters=n, word_length=comp.d, patterns=len(comp.patterns), words=n ** 3, wrong=bad, words_evaluated=len(G.memo))

if __name__ == '__main__':
    t = time.time()
    print('A. tag 0 = first letter     ', fuzz(1, 150, 5, (0, 2, 3)))
    print('B. tag 0 = third letter     ', fuzz(1, 150, 5, (2, 3, 4)))
    print('C. pairing recursion        ', pairing(5, (0, 1, 3)))
    print('seconds: %.0f' % (time.time() - t))
