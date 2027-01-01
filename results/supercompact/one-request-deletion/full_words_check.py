# Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01,
# under the direction of Tsvi Benson-Tilsen, for the note one-interval-full-words.md
# in this folder. Not peer reviewed. Standard library only. Run: python3 full_words_check.py
#
# It checks two finite steps of the Coding Lemma (section 4 of the note) on random
# systems of matchings. It does not test the principle, and it proves nothing.
import random
import time
from itertools import product


def random_system(size, rng):
    """One partial involution on the earlier letters for each letter."""
    swaps = []
    for a in range(size):
        earlier = list(range(a))
        rng.shuffle(earlier)
        m = {}
        for k in range(rng.randint(0, a // 2)):
            x, y = earlier[2 * k], earlier[2 * k + 1]
            m[x], m[y] = y, x
        swaps.append(m)
    return swaps


def make_d(swaps):
    def d(x, y, z):
        return x == y or x == z or y == z or swaps[x].get(y) == z
    return d


# Part 1. The suffix gadget: some choice of auxiliary letters meets all demands
# exactly when one of the transitions has all its atoms true.
def part1(rng, systems=6, trials=250, size=13):
    done = 0
    for _ in range(systems):
        d = make_d(random_system(size, rng))
        letters = range(size)
        tags = sorted(rng.sample(letters, 10))
        pairs = [(tags[2 * i], tags[2 * i + 1]) for i in range(5)]
        g, h = tags[0], tags[1]

        def u(x, y, z):
            return d(x, y, z) and d(y, x, z)

        memo = {}

        def either(x, y, z, w):          # "x=y or z=w" by auxiliary letters
            key = (x, y, z, w)
            if key not in memo:
                memo[key] = all(
                    any(u(p, q, b)
                        and any(u(x, y, t) and u(t, p, b) for t in letters)
                        and any(u(z, w, v) and u(v, q, b) for v in letters)
                        for b in letters)
                    for p, q in pairs)
            return memo[key]

        for x, y, z, w in product(letters, repeat=4):
            if rng.random() < 0.05:
                assert either(x, y, z, w) == (x == y or z == w)

        def demand(atom, e, e2):
            if atom[0] == "eq":
                return either(atom[1], atom[2], e, e2)
            _, x, y, z = atom
            return any(d(x, y, s) and either(s, z, e, e2) for s in letters)

        def true(atom):
            return atom[1] == atom[2] if atom[0] == "eq" else d(*atom[1:])

        for _ in range(trials):
            k = rng.randint(1, 3)
            trans = []
            for _ in range(k):
                atoms = []
                for _ in range(rng.randint(1, 3)):
                    x, y, z = (rng.choice(letters) for _ in range(3))
                    if rng.random() < 0.5:
                        atoms.append(("eq", x, x if rng.random() < 0.5 else y))
                    else:
                        atoms.append(("D", x, y, y if rng.random() < 0.4 else z))
                trans.append(atoms)
            found = any(
                all(demand(at, ch[c], ch[c + 1])
                    for c in range(k) for at in trans[c])
                for mid in product(letters, repeat=k - 1)
                for ch in [(g,) + mid + (h,)])
            assert found == any(all(true(a) for a in t) for t in trans)
            done += 1
    return done


# Part 2. The gates, for one recursion whose index runs through PAIRS of letters
# in lexicographic order and whose clause has unbounded quantifiers:
#   S(i,j) iff there are no y,z with (y,z) < (i,j), S(y,z), j<z and not D(i,y,z).
# A head is (i, j, gate, comparison, flag, y, z). Kept means: no allowed earlier
# target head is kept. "Earlier" is tested as comparison of tuples and nothing else.
def part2(rng, systems=6, size=14):
    bits = 0
    ones = 0
    for _ in range(systems):
        d = make_d(random_system(size, rng))
        L = range(size)
        # the recursion itself, computed directly
        s = {}
        for i, j in product(L, L):
            s[i, j] = not any(s[y, z] and j < z and not d(i, y, z)
                              for y, z in product(L, L) if (y, z) < (i, j))
        # thirteen gates named by the letters 0..12; lower gates are smaller letters
        end, nS, nD, cmpx, lt, D, nlt, both, neg, body, noz, ez, top = range(13)
        nor = {D: (nD, nD), nlt: (lt, lt), both: (D, nlt), neg: (both, both),
               body: (nS, neg), ez: (noz, noz)}
        kept = {}

        def targets(head):
            i, j, gate, c, flag, y, z = head
            if gate == end or flag != 0:
                return
            if gate in nor:
                for g2 in nor[gate]:
                    yield (i, j, g2, 0, 0, y, z)
            elif gate == noz:
                for z2 in L:
                    yield (i, j, body, 0, 0, y, z2)
            elif gate == top:
                for y2 in L:
                    yield (i, j, ez, 0, 0, y2, z)
            elif gate == nS:
                yield (y, z, top, 0, 0, 0, 0)
            elif gate == nD:
                if d(i, y, z):
                    yield (i, j, end, 0, 0, y, z)
            elif gate == lt:
                yield (i, j, cmpx, z, 0, y, z)
            elif gate == cmpx:
                yield (i, j, cmpx, j, 1, y, z)

        def value(head):                 # iterative evaluation, no deep recursion
            stack = [head]
            while stack:
                hd = stack[-1]
                if hd in kept:
                    stack.pop()
                    continue
                ts = [t for t in targets(hd) if t < hd]
                todo = [t for t in ts if t not in kept]
                if todo:
                    stack.extend(todo)
                else:
                    kept[hd] = not any(kept[t] for t in ts)
                    stack.pop()
            return kept[head]

        for i, j in product(L, L):
            assert value((i, j, top, 0, 0, 0, 0)) == s[i, j]
            bits += 1
            ones += s[i, j]
    return bits, ones


if __name__ == "__main__":
    start = time.time()
    rng = random.Random(20270101)
    print("part 1: transitions tested:", part1(rng))
    print("part 2: bits compared, of which true:", part2(rng))
    print("no failure; seconds:", round(time.time() - start, 1))
