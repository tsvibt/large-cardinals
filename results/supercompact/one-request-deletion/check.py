# Written 2027-01-01 by Anthropic Claude (model claude-opus-5-6), an AI system,
# under the direction of Tsvi Benson-Tilsen. Not peer reviewed. Status: draft.
# Revised the same day by Claude (claude-opus-5-6) after two reports: the size
# bound of the statement is now tested, and the example obeys it.
# Checks for README.md in this folder. Plain Python 3, standard library only.
"""Part 1: the worked example of Local Partial Swaps (n = 4, d = 2).
Part 2: the elementary construction for One-Request Deletion, small n.
Part 3: the gadget for "x = y or z = w" used in the lower bound."""
import random
import time
from itertools import product


# ---------------------------------------------------------------- Part 1
def swap(M, a, x):
    for u, v in M.get(a, ()):
        if x == u:
            return v
        if x == v:
            return u
    return x


def moved(M, a):
    return {x for pair in M.get(a, ()) for x in pair}


def local_example(X, M, jump, F, n, d=2):
    """Return the greedy set if (X, M, jump) is a witness, else raise."""
    bound = 1                        # the size bound q_0, q_1, ... of R
    for Y in X:
        assert Y and len(Y) <= bound, "size"
        bound += 1 + 2 * n + (1 + n * n) * bound ** 2 + d * bound ** d
    A = sorted(X[n])
    W = [w for w in product(A, repeat=d) if w[0] == max(w)]
    W.sort()

    def neighbours(w, v):            # w is the later word, read first
        t = w + v
        for i, j, k in F:
            a, x, y = t[i - 1], t[j - 1], t[k - 1]
            if len({a, x, y}) == 3 and swap(M, a, x) != y:
                return False
        return True

    K = set()
    for w in W:
        if not any(neighbours(w, v) for v in K):
            K.add(w)
    for q in A:
        assert len(moved(M, q)) == 2 * len(M.get(q, ()))
        assert all(x < y < q for x, y in M.get(q, ()))
    b = [max(Y) for Y in X]
    for l in range(n):
        assert X[l] <= X[l + 1] and b[l] < b[l + 1]
        assert all(swap(M, a, x) in X[l + 1] for a in X[l] for x in X[l])
        for w in W:
            if set(w) <= X[l]:
                blocked = any(v < w and set(v) <= X[l + 1] and neighbours(w, v)
                              for v in K)
                assert (w in K) == (not blocked)
    for i in range(n - 1):
        for j in range(i + 1, n - 1):
            a = jump[i, j]
            block = {x for x in A if b[i] <= x <= b[j]}
            assert a in X[j + 1] and moved(M, a) & X[j + 1]
            for q in moved(M, a) & X[n - 1]:
                pairs = sorted(M.get(q, ()))
                assert all(x in block and y > b[j] for x, y in pairs)
                assert all(p[1] < r[1] for p, r in zip(pairs, pairs[1:]))
                letters = {x for x in X[n - 1]
                           if x < b[i] or x in block & moved(M, q)}
                for w in W:
                    if set(w) <= letters:
                        image = tuple(swap(M, q, x) for x in w)
                        assert (w in K) == (image in K)
            for l in range(j + 1, n - 1):
                for q in moved(M, a) & X[l]:
                    for x in block & X[l]:
                        assert any(x in moved(M, r)
                                   and set(M.get(q, ())) <= set(M.get(r, ()))
                                   for r in moved(M, a) & X[l + 1])
    return K


def example_data():
    X = [{1}, {0, 1, 2}, {0, 1, 2, 6, 7, 10}, set(range(14)),
         set(range(15))]
    M = {6: {(1, 3)}, 7: {(1, 4)}, 8: {(1, 3), (2, 4)}, 9: {(1, 4), (2, 5)},
         10: {(6, 8), (7, 9)}, 13: {(11, 12)}}
    return X, M, {(0, 1): 10, (0, 2): 13, (1, 2): 13}


def part1():
    X, M, jump = example_data()
    F = {(2, 1, 3), (2, 1, 4)}
    K = local_example(X, M, jump, F, 4)
    assert K == {(0, 0)} | {(x, y) for x in X[4] for y in X[4] if 0 < y < x}
    print("part 1: F =", sorted(F), "accepted, kept", len(K),
          "sizes", [len(Y) for Y in X])
    try:
        local_example([{0, 1}] + X[1:], M, jump, F, 4)
    except AssertionError as error:
        assert error.args == ("size",)
        print("part 1: two letters at stage 0 are rejected by the size bound")
    else:
        raise AssertionError("size bound not enforced")
    M[9] = {(1, 4), (2, 3)}
    try:
        local_example(X, M, jump, F, 4)
    except AssertionError:
        print("part 1: the reversed extension is rejected")
    else:
        raise AssertionError("reversed extension accepted")
    M[9] = {(1, 4)}
    try:
        local_example(X, M, jump, F, 4)
    except AssertionError:
        print("part 1: a family that does not answer a request is rejected")
    else:
        raise AssertionError("unanswered request accepted")


# ---------------------------------------------------------------- Part 2
class Chain:
    """A finite chain whose letters carry finite increasing partial maps.
    Letters are objects numbered by birth; self.order lists them in order."""

    def __init__(self, k):
        self.order = list(range(k))
        self.r = {x: {} for x in range(k)}

    def pos(self):
        return {x: i for i, x in enumerate(self.order)}

    def add(self, index, row):
        y = len(self.r)
        self.r[y] = dict(row)
        self.order.insert(index, y)
        return y

    def is_jump(self, y, a, k, pos):
        return all(pos[x] <= pos[k] and
                   (v == x if pos[x] < pos[a] else pos[v] > pos[k])
                   for x, v in self.r[y].items())

    def extend(self, row, a, k, x):
        """Add x (and first the letters its own map uses) to an (a,k)-jump."""
        if x in row:
            return
        for z in sorted({t for p in self.r[x].items() for t in p},
                        key=lambda t: self.pos()[t]):
            self.extend(row, a, k, z)
        pos = self.pos()
        if pos[x] < pos[a]:
            row[x] = x
            return
        low = max([pos[k]] + [pos[v] for u, v in row.items() if pos[u] < pos[x]])
        high = min([len(self.order)] +
                   [pos[v] for u, v in row.items() if pos[u] > pos[x]])
        assert low < high
        image = {row[u]: row[v] for u, v in self.r[x].items()}
        row[x] = self.add(low + 1, image)

    def check_law(self):
        pos = self.pos()
        for y, row in self.r.items():
            items = sorted(row.items(), key=lambda p: pos[p[0]])
            assert all(pos[u] < pos[y] and pos[v] < pos[y] for u, v in items)
            assert all(pos[p[1]] < pos[q[1]] for p, q in zip(items, items[1:]))
            for x in row:
                assert all(u in row and v in row for u, v in self.r[x].items())
                assert self.r[row[x]] == {row[u]: row[v]
                                          for u, v in self.r[x].items()}


def answer(C, requests):
    for a, k, y, x in requests:
        row = dict(C.r[y])
        C.extend(row, a, k, x)
        new = C.add(len(C.order), row)
        assert C.is_jump(new, a, k, C.pos())
        assert x in C.r[new] and C.r[y].items() <= C.r[new].items()
    C.check_law()


def all_requests(C):
    pos = C.pos()
    return [(a, k, y, x) for a in C.order for k in C.order if pos[a] <= pos[k]
            for y in C.order if C.is_jump(y, a, k, pos)
            for x in C.order if pos[x] <= pos[k]]


def some_requests(C, number, rng):
    """Random requests, preferring long maps y."""
    pos, found = C.pos(), []
    by_length = sorted(C.order, key=lambda y: -len(C.r[y]))[:40]
    while len(found) < number:
        y = rng.choice(by_length)
        a, k = sorted(rng.choices(C.order, k=2), key=lambda t: pos[t])
        x = rng.choice(C.order[:pos[k] + 1])
        if C.is_jump(y, a, k, pos):
            found.append((a, k, y, x))
    return found


def part2():
    C = Chain(3)
    requests = all_requests(C)
    answer(C, requests)
    print("part 2: full stage from 3 letters:", len(requests),
          "requests,", len(C.order), "letters after it")
    C, rng = Chain(3), random.Random(1)
    for stage in range(6):
        answer(C, some_requests(C, 60, rng))
        print("part 2: sampled stage", stage, "60 requests,", len(C.order),
              "letters, longest map", max(len(r) for r in C.r.values()))


# ---------------------------------------------------------------- Part 3
def part3():
    """U(x,y,z): two of the three agree. Tags p,q range over ten letters."""
    def U(x, y, z):
        return len({x, y, z}) < 3
    letters = range(10)
    for x, y, z, w in product(range(4), repeat=4):   # enough up to renaming
        good = all(any(U(p, q, b) and U(x, y, u) and U(z, w, v)
                       and U(u, p, b) and U(v, q, b)
                       for b in letters for u in letters for v in letters)
                   for p, q in ((0, 1), (2, 3), (4, 5), (6, 7), (8, 9)))
        assert good == (x == y or z == w)
        for p, q in ((0, 1), (2, 3), (4, 5), (6, 7), (8, 9)):
            if x == y:
                b, u, v = q, p, z
            elif z == w:
                b, u, v = p, y, q
            else:
                continue
            assert U(p, q, b) and U(x, y, u) and U(z, w, v)
            assert U(u, p, b) and U(v, q, b)
    print("part 3: gadget correct, with witnesses among p, q, y, z")


if __name__ == "__main__":
    start = time.time()
    part1()
    part2()
    part3()
    print("seconds:", round(time.time() - start, 1))
