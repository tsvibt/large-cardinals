"""Checks for results/laver/inner-moves/README.md.

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01,
under the direction of Tsvi Benson-Tilsen. Not peer reviewed. Status: see README.md.
Standard library only. Run: python3 check.py

Part 1 tests the example of section 1 and three damaged versions of it.
Part 2 tests the gadget "x = y or z = w" for upward maps on random systems.
Part 3 does the same for the gadget "D(x,y,z) or g = h", with all five pairs of tags.
Part 3 was added on 2027-01-01 after a reader asked for it (same model, separate job).
Nothing here tests the principle itself.
"""
import itertools
import random
import time


def near(F, maps, later, earlier):
    s = later + earlier
    for p, q, r in F:
        x, y, z = s[p - 1], s[q - 1], s[r - 1]
        if not (x == y or y == z or x == z or maps.get(x, {}).get(y) == z):
            return False
    return True


def greedy(size, d, F, maps):
    kept = []
    for w in itertools.product(range(size), repeat=d):
        if max(w) == w[0] and not any(near(F, maps, w, v) for v in kept):
            kept.append(w)
    return set(kept)


def check(n, d, F, maps, X, names):
    """Return None if all rules hold, otherwise the first failure."""
    size = max(X[-1]) + 1
    if X[-1] != set(range(size)):
        return "last stage is not the chain"
    for a, f in maps.items():
        ins = sorted(f)
        if any(not (x < f[x] < a) for x in ins) or \
           any(f[x] >= f[y] for x, y in zip(ins, ins[1:])):
            return "map of %d is not upward" % a
    b = [max(s) for s in X]
    if any(not X[l] <= X[l + 1] or b[l] >= b[l + 1] for l in range(n)):
        return "stages or records"
    bound = 1
    for l in range(n + 1):
        if len(X[l]) > bound:
            return "size"
        bound = bound + (n + 1) * bound ** 2 + d * bound ** d + 3
    K = greedy(size, d, F, maps)
    for l in range(n):
        for a in X[l]:
            for x, y in maps.get(a, {}).items():
                if x in X[l] and y not in X[l + 1]:
                    return "images"
        for w in itertools.product(sorted(X[l]), repeat=d):
            if max(w) != w[0]:
                continue
            seen = any(v < w and max(v) == v[0] and v in K and near(F, maps, w, v)
                       for v in itertools.product(sorted(X[l + 1]), repeat=d))
            if (w in K) == seen:
                return "greedy rule at %s" % (w,)
    for i in range(n - 2):
        a = names[i]
        fam = maps[a]
        if a not in X[i + 2] or not set(fam) & X[i + 2]:
            return "name of family %d" % i
        block = range(b[i], b[i + 1])
        for q in set(fam) & X[n - 1]:
            f = maps.get(q, {})
            if any(x not in block or y not in block for x, y in f.items()):
                return "member %d leaves block %d" % (q, i)
            dom = [x for x in X[n - 1] if x < b[i] or x in f]
            for w in itertools.product(dom, repeat=d):
                if max(w) == w[0] and \
                   (w in K) != (tuple(f.get(x, x) for x in w) in K):
                    return "preservation: member %d at %s" % (q, w)
        for l in range(i + 2, n - 1):
            for q in set(fam) & X[l]:
                for x in set(block) & X[l]:
                    if not any(x in maps.get(r, {}) and
                               maps.get(q, {}).items() <= maps[r].items()
                               for r in set(fam) & X[l + 1]):
                        return "request %d for member %d" % (x, q)
    return None


def part1():
    F = [(2, 1, 3), (2, 1, 4)]
    maps = {8: {1: 3}, 9: {1: 4}, 10: {1: 3, 2: 5}, 11: {1: 4, 2: 6},
            16: {8: 12, 9: 13, 10: 14, 11: 15}, 20: {18: 19}}
    X1 = {0, 1, 2, 7}
    X2 = X1 | {8, 9, 16, 17}
    X3 = X2 | {3, 4, 10, 11, 12, 13, 18, 20, 21}
    X = [{1}, X1, X2, X3, set(range(23))]
    names = [16, 20]
    print("example:", check(4, 2, F, maps, X, names),
          "| sizes", [len(s) for s in X],
          "| kept words", len(greedy(23, 2, F, maps)))
    bad = dict(maps)
    bad[11] = {1: 4}
    print("11 no longer covers 2:", check(4, 2, F, bad, X, names))
    bad = dict(maps)
    bad[11] = {1: 4, 2: 7}
    print("11 sends 2 to 7:", check(4, 2, F, bad, X, names))
    # X_1 needs no change: only the set F is different here
    print("other F:", check(4, 2, [(1, 2, 3)], maps, X, names))


def random_maps(rng, size):
    maps = {}
    for a in range(2, size):
        f, last = {}, -1
        for x in range(a):
            lo = max(x, last) + 1
            if lo < a and rng.random() < 0.6:
                f[x] = last = rng.randrange(lo, a)
        maps[a] = f
    return maps


def part2(rng):
    size, tests, solvable = 9, 0, 0
    for _ in range(40):
        maps = random_maps(rng, size)

        def D(x, y, z):
            return x == y or y == z or x == z or maps.get(x, {}).get(y) == z

        def U(x, y, z):
            return D(x, y, z) and D(y, x, z)
        for x, y, z in itertools.product(range(size), repeat=3):
            assert U(x, y, z) == (len({x, y, z}) < 3)
        for _ in range(150):
            p, pp = rng.sample(range(size), 2)
            x, y, z, w = (rng.randrange(size) for _ in range(4))
            if rng.random() < 0.3:
                y = x
            if rng.random() < 0.3:
                w = z
            found = any(U(p, pp, b) and U(x, y, t) and U(z, w, u)
                        and U(t, p, b) and U(u, pp, b)
                        for b, t, u in itertools.product(range(size), repeat=3))
            if x == y or z == w:
                assert found
                solvable += 1
            elif not {x, y, z, w} & {p, pp}:
                assert not found
            tests += 1
    print("gadget tests:", tests, "of which an equality held:", solvable)


def part3(rng):
    """D(x,y,z) or g = h: some v has D(x,y,v) and passes "v = z or g = h" for all five tag pairs."""
    size, tests, true_cases, by_map = 14, 0, 0, 0
    letters = range(size)
    for _ in range(40):
        maps = random_maps(rng, size)

        def D(x, y, z):
            return x == y or y == z or x == z or maps.get(x, {}).get(y) == z
        U = {t: D(*t) and D(t[1], t[0], t[2])
             for t in itertools.product(letters, repeat=3)}
        third = {(x, y): [t for t in letters if U[x, y, t]]
                 for x in letters for y in letters}

        def equal_or(x, y, z, w, p, q):
            return any(U[t, p, b] and U[u, q, b] for b in third[p, q]
                       for t in third[x, y] for u in third[z, w])
        for _ in range(150):
            tags = sorted(rng.sample(letters, 10))
            pairs = list(zip(tags[::2], tags[1::2]))
            x, y, z, g, h = (rng.choice(letters) for _ in range(5))
            if rng.random() < 0.3:
                h = g
            if rng.random() < 0.4 and y in maps.get(x, {}):
                z = maps[x][y]
            found = any(D(x, y, v) and all(equal_or(v, z, g, h, p, q) for p, q in pairs)
                        for v in letters)
            assert found == (D(x, y, z) or g == h)
            tests += 1
            true_cases += found
            by_map += g != h and len({x, y, z}) == 3 and found
    print("D-atom gadget tests:", tests, "of which true:", true_cases,
          "| only because x sends y to z:", by_map)


if __name__ == "__main__":
    start = time.time()
    part1()
    part2(random.Random(1))
    part3(random.Random(2))
    print("seconds: %.1f" % (time.time() - start))
