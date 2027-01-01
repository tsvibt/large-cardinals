#!/usr/bin/env python3
# Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01,
# under the direction of Tsvi Benson-Tilsen. Not peer reviewed.
# Companion of largest-first-implies-r.md. Standard library only.
#
# Part 1 builds the complete set G of triples of the note for random (d,F) and
#   compares, for random pairs (source, target head), two things:
#     * some transition has all its atoms true;
#     * some suffix of the target satisfies every triple of G
#   (decided exactly, by a pass along the chain of links). When a transition is
#   true it also writes down the suffix of Lemma 1, checks every triple, and
#   checks that the suffix uses letters of the target head only.
# Part 2 compares, on random finite chains with matchings, the greedy set of
#   LOCAL words for (d,F) with the bits that the largest-letter-first greedy
#   rule gives to the coded words. Suffixes are represented by their largest
#   letter; which largest letters occur is chosen at random, always including
#   one that Lemma 1 provides. The same is done for the lexicographic order of
#   all words (the remark on P_1 in the note). This is a finite chain with all letters in one
#   stage, so the bookkeeping of stages is not tested.
import itertools
import random
import sys
import time

sys.setrecursionlimit(200000)


def random_matchings(rng, N):
    """swap[a] = dict of the matching named by a; its letters are < a."""
    swap = []
    for a in range(N):
        letters = list(range(a))
        rng.shuffle(letters)
        m = {}
        for _ in range(rng.randint(0, a // 2)):
            x, y = letters.pop(), letters.pop()
            m[x] = y
            m[y] = x
        swap.append(m)
    return swap


def make_D(swap):
    def D(x, y, z):
        return x == y or y == z or x == z or swap[x].get(y) == z
    return D


class Coding:
    """Head slots: w (d), tags (h), gate, y (d), c_2..c_d, flag. Then the suffix."""

    def __init__(self, d, F):
        self.d, self.F = d, F
        nF = len(F)
        self.h = h = max(10, nF + 4)
        # gates as tag numbers: end < a_T < m < e < lo
        self.END, self.A, self.M, self.E, self.LO = 0, list(range(1, nF + 1)), nF + 1, nF + 2, nF + 3
        self.w = list(range(d))
        self.tag = list(range(d, d + h))
        self.gate = d + h
        self.y = list(range(d + h + 1, 2 * d + h + 1))
        self.c = [None] + list(range(2 * d + h + 1, 3 * d + h))
        self.flag = 3 * d + h
        self.H = self.flag + 1
        self.build_transitions()

    def build_transitions(self):
        d, h = self.d, self.h
        S = lambda p: ("s", p)
        T = lambda p: ("t", p)
        out = []

        def tr(gate, newgate, w_from, y_from, c_from, newflag, extra=()):
            """w_from etc. list source slots; None = free."""
            atoms = [("eq", S(self.flag), T(self.tag[0]))]
            if gate is not None:
                atoms.append(("eq", S(self.gate), T(self.tag[gate])))
            atoms += [("eq", S(p), T(p)) for p in self.tag]
            atoms.append(("eq", S(newgate), T(self.gate)))
            atoms += [("eq", S(a), T(b)) for a, b in zip(w_from, self.w)]
            atoms += [("eq", S(a), T(b)) for a, b in zip(y_from, self.y) if a is not None]
            atoms += [("eq", S(a), T(b)) for a, b in zip(c_from, self.c[1:])]
            atoms.append(("eq", S(self.tag[newflag]), T(self.flag)))
            atoms += list(extra)
            out.append(atoms)

        tag, w, y, c = self.tag, self.w, self.y, self.c[1:]
        # tests: c_i := w_1, flag 1 -> flag 2
        for i in range(1, d):
            c2 = list(c)
            c2[i - 1] = w[0]
            tr(None, self.gate, w, y, c2, 1)
        # a_T -> end if D holds at T
        for t, trip in enumerate(self.F):
            slot = lambda p: T(w[p]) if p < d else T(y[p - d])
            tr(self.A[t], tag[self.END], w, y, w[1:], 0, [("D",) + tuple(slot(p) for p in trip)])
        # m -> lo with y in place of w
        tr(self.M, tag[self.LO], y, [tag[0]] * d, y[1:], 0)
        # e -> m, e -> a_T
        for g in [self.M] + self.A:
            tr(self.E, tag[g], w, y, w[1:], 0)
        # lo -> e with y free
        tr(self.LO, tag[self.E], w, [None] * d, w[1:], 0)
        self.trans = out

    def true_transitions(self, src, tgt, D):
        val = lambda s: (src if s[0] == "s" else tgt)[s[1]]
        good = []
        for c, atoms in enumerate(self.trans):
            if all((val(a[1]) == val(a[2])) if a[0] == "eq" else D(val(a[1]), val(a[2]), val(a[3]))
                   for a in atoms):
                good.append(c)
        return good

    def build_triples(self):
        """The set G, and a recipe that writes the suffix of Lemma 1."""
        self.nsuf = 0
        G, recipe = [], []

        def new(how):
            self.nsuf += 1
            recipe.append(how)
            return ("x", self.nsuf - 1)

        def U(a, b, c):
            G.append((a, b, c))
            G.append((b, a, c))

        k = len(self.trans)
        gs, hs = ("s", self.tag[0]), ("s", self.tag[1])
        e = [gs] + [new(("link", c)) for c in range(1, k)] + [hs]
        pairs = [(("s", self.tag[2 * r]), ("s", self.tag[2 * r + 1])) for r in range(5)]

        def either(x, y, c):  # "x = y, or link c"; y is a letter of the target head
            z, v = e[c], e[c + 1]
            for p, q in pairs:
                b = new(("b", c, p, q))
                t = new(("t", c, p, y))
                u = new(("u", c, q, z))
                U(p, q, b), U(x, y, t), U(z, v, u), U(t, p, b), U(u, q, b)

        for c, atoms in enumerate(self.trans):
            for a in atoms:
                if a[0] == "eq":
                    either(a[1], a[2], c)
                else:
                    z1 = new(("z", c, a[3], a[2]))
                    G.append((a[1], a[2], z1))
                    either(z1, a[3], c)
        assert all(len(set(t)) == 3 for t in G)
        self.G, self.recipe, self.pairs, self.e = G, recipe, pairs, e

    def suffix(self, src, tgt, chosen):
        suf = []

        def val(s):
            return src[s[1]] if s[0] == "s" else tgt[s[1]] if s[0] == "t" else suf[s[1]]

        for r in self.recipe:
            if r[0] == "link":
                suf.append(src[self.tag[0]] if r[1] <= chosen else src[self.tag[1]])
            else:
                yes = r[1] == chosen
                if r[0] == "b":
                    suf.append(val(r[3]) if yes else val(r[2]))
                elif r[0] == "t":
                    suf.append(val(r[2]) if yes else val(r[3]))
                elif r[0] == "u":
                    suf.append(val(r[3]) if yes else val(r[2]))
                else:
                    suf.append(val(r[2]) if yes else val(r[3]))
        return suf


def part1(rng, systems, tests):
    counts = [0, 0]
    sizes = []
    for _ in range(systems):
        d = rng.choice([2, 2, 3])
        allt = list(itertools.permutations(range(2 * d), 3))
        C = Coding(d, rng.sample(allt, rng.randint(1, 3)))
        C.build_triples()
        sizes.append((d, len(C.F), C.H + C.nsuf, len(C.G)))
        N = C.h + 4
        D = make_D(random_matchings(rng, N))
        U = lambda a, b, c: D(a, b, c) and D(b, a, c)
        tags = sorted(rng.sample(range(N), C.h))
        pr = [(tags[2 * r], tags[2 * r + 1]) for r in range(5)]
        memo = {}

        def gad(x, y, z, v):
            key = (x, y, z, v)
            if key not in memo:
                memo[key] = all(
                    any(U(p, q, b) and any(U(x, y, t) and U(t, p, b) for t in range(N))
                        and any(U(z, v, u) and U(u, q, b) for u in range(N)) for b in range(N))
                    for p, q in pr)
            return memo[key]

        for _ in range(tests):
            src = [rng.randrange(N) for _ in range(C.H)]
            for p, t in zip(C.tag, tags):
                src[p] = t
            src[C.gate] = tags[rng.randrange(len(C.F) + 4)]
            src[C.flag] = tags[rng.choice([0, 0, 0, 0, 1])]
            # a target: follow one transition, then perhaps spoil one slot
            tgt = [rng.randrange(N) for _ in range(C.H)]
            fits = [a for a in C.trans if all(
                src[x[1][1]] == tags[C.tag.index(x[2][1])] for x in a
                if x[0] == "eq" and x[1][1] in (C.flag, C.gate) and x[2][1] in C.tag)]
            for a in rng.choice(fits or C.trans):
                if a[0] == "eq":
                    tgt[a[2][1]] = src[a[1][1]]
            if rng.random() < 0.4:
                tgt[rng.randrange(C.H)] = rng.randrange(N)
            true = C.true_transitions(src, tgt, D)
            val = lambda s: src[s[1]] if s[0] == "s" else tgt[s[1]]
            reach = {tags[0]}
            k = len(C.trans)
            for c, atoms in enumerate(C.trans):
                def ok(e0, e1):
                    for a in atoms:
                        if a[0] == "eq":
                            if not gad(val(a[1]), val(a[2]), e0, e1):
                                return False
                        elif not any(D(val(a[1]), val(a[2]), z) and gad(z, val(a[3]), e0, e1)
                                     for z in range(N)):
                            return False
                    return True
                ends = range(N) if c < k - 1 else [tags[1]]
                reach = {e1 for e1 in ends if any(ok(e0, e1) for e0 in reach)}
            assert bool(reach) == bool(true), "atoms and triples disagree"
            for c in true:
                suf = C.suffix(src, tgt, c)
                v3 = lambda s: suf[s[1]] if s[0] == "x" else val(s)
                assert all(D(v3(a), v3(b), v3(z)) for a, b, z in C.G), "suffix fails"
                assert set(suf) <= set(tgt), "suffix leaves the target head"
            counts[bool(true)] += 1
    return counts, sizes


def part2(rng, systems, largest_first):
    total = kept = ends = 0
    for _ in range(systems):
        d = 2
        allt = list(itertools.permutations(range(2 * d), 3))
        F = rng.sample(allt, rng.randint(0, 2))
        nF = len(F)
        h = max(10, nF + 4)
        N = h + 4
        D = make_D(random_matchings(rng, N))
        tags = sorted(rng.sample(range(N), h))
        END, M, E, LO = tags[0], tags[nF + 1], tags[nF + 2], tags[nF + 3]
        AT = tags[1:nF + 1]
        t1, t2, top = tags[0], tags[1], tags[-1]
        seed = rng.random()

        def targets(hd):
            w, g, y, c, fl = hd
            if fl != t1:
                return
            # the tests
            for i in range(d - 1):
                yield (w, g, y, c[:i] + (w[0],) + c[i + 1:], t2)
            for t, trip in enumerate(F):
                if g == AT[t] and D(*[(w + y)[p] for p in trip]):
                    yield (w, END, y, w[1:], t1)
            if g == M:
                yield (y, LO, (t1,) * d, y[1:], t1)
            if g == E:
                yield (w, M, y, w[1:], t1)
                for a in AT:
                    yield (w, a, y, w[1:], t1)
            if g == LO:
                for z in itertools.product(range(N), repeat=d):
                    yield (w, E, z, w[1:], t1)

        hmax = lambda hd: max(max(hd[0]), max(hd[2]), max(hd[3]), top)
        memo = {}

        def bit(hd, s):
            key = (hd, s)
            if key in memo:
                return memo[key]
            # heads of source and target always differ, so suffixes never decide
            me = (max(hmax(hd), s) if largest_first else 0, hd)
            res = True
            for tg in targets(hd):
                m = hmax(tg)
                r = random.Random(hash((seed, hd, tg)))
                for s2 in {r.randint(0, m), r.randrange(N), r.randrange(N)}:
                    if (max(m, s2) if largest_first else 0, tg) < me and bit(tg, s2):
                        res = False
                        break
                if not res:
                    break
            memo[key] = res
            return res

        local = [w for w in itertools.product(range(N), repeat=d) if max(w) == w[0]]
        K = set()
        for w in local:
            if not any(v in K and all(D(*[(w + v)[p] for p in trip]) for trip in F)
                       for v in local if v < w):
                K.add(w)
        for w in local:
            M_w = max(w[0], top)
            for s in {t1, rng.randint(0, M_w), M_w}:
                assert bit((w, LO, (t1,) * d, w[1:], t1), s) == (w in K), "wrong bit"
                total += 1
                kept += w in K
        for w in itertools.product(range(N), repeat=d):
            assert bit((w, END, (t1,) * d, w[1:], t1), t1) == (max(w) == w[0]), "order test"
            ends += 1
    return total, kept, ends


if __name__ == "__main__":
    start = time.time()
    rng = random.Random(20270101)
    counts, sizes = part1(rng, 6, 60)
    print("part 1: (d, |F|, word length, |G|) per system:", sizes)
    print("part 1: pairs with no true transition, with one:", counts)
    print("part 2, largest letter first: coded bits compared, of which kept, tests of locality:",
          part2(rng, 8, True))
    print("part 2, lexicographic:         coded bits compared, of which kept, tests of locality:",
          part2(rng, 8, False))
    print("no failure; seconds: %.1f" % (time.time() - start))
