# Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the
# direction of Tsvi Benson-Tilsen. Not peer reviewed. Status: draft.
"""Finite checks for f-last-levels.md in this folder. Python 3 standard library only.

1. The 32-element table of section 2: the laws, the order, generation, the configuration.
2. The enlarged tables of section 3, built from the product formula given there: the laws on all
   triples for M = 1 and 2, on 300000 random triples for M = 3, and the configuration.
"""
import random

D = "0123456789ABCDEFGHIJKLMNOPQRSTUV"
# Row x, column y is the product x*y. The identity e is V. Labels are sorted by level.
ROWS = [
    "HFHHKKKHKKKKKNUUUUUUUUUVVVVVVVVV",
    "VVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVV",
    "FFFFFFFFFFFFFVVVVVVVVVVVVVVVVVVV",
    "IFIIIIIIIIIIINVVVVVVVVVVVVVVVVVV",
    "RPRRQQQRQQQQQSTTTTTTTTTVVVVVVVVV",
    "VVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVV",
    "PPPPPPPPPPPPPVVVVVVVVVVVVVVVVVVV",
    "KFKKKKKKKKKKKNVVVVVVVVVVVVVVVVVV",
    "UUUUUUUUUUUUUVVVVVVVVVVVVVVVVVVV",
    "VVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVV",
    "VVVVVVVVVVVVVVVVVVVVVVVVVVVVVVVV",
    "QPQQQQQQQQQQQSVVVVVVVVVVVVVVVVVV",
    "TTTTTTTTTTTTTVVVVVVVVVVVVVVVVVVV",
    "1111111111111VVVVVVVVVVVVVVVVVVV",
    "41648984AAA8ADOPOQQOQOQSUUUUVVVV",
    "5155555555555DVVVVVVVVVVVVVVVVVV",
    "6166999699999DPPPPPPPPPVVVVVVVVV",
    "8188AAA8AAAAADUUUUUUUUUVVVVVVVVV",
    "9199999999999DVVVVVVVVVVVVVVVVVV",
    "4164A9A4AAAAADQPQQQQQQQSVVVVVVVV",
    "A1AAAAAAAAAAADVVVVVVVVVVVVVVVVVV",
    "B16BA9ABAAAAADQPQQQQQQQSVVVVVVVV",
    "C1CCAAACAAAAADTTTTTTTTTVVVVVVVVV",
    "2122555255555DFFFFFFFFFVVVVVVVVV",
    "71278587AAA8ADHFHKKHKHKNUUUUVVVV",
    "3123959399999DIFIIIIIIINVVVVVVVV",
    "7127A5A7AAAAADKFKKKKKKKNVVVVVVVV",
    "7127C5C7AAACADMFMKKMKMKNTTTTVVVV",
    "3123656399969DGFGIIGIGINPPPPVVVV",
    "7123B567A9ABADLFGKILKLKNQPQQSVVV",
    "71234567A9ABCDJFGKIJKLMNQPQRSTVV",
    "0123456789ABCDEFGHIJKLMNOPQRSTUV",
]
# The level of each label; 8 stands for infinity.
LEVEL = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 4, 4, 4, 4, 5, 6, 7, 8]
T = [[D.index(ch) for ch in row] for row in ROWS]
N, INF = len(T), 8
E, G, H, ROOT1 = D.index("V"), D.index("E"), D.index("0"), D.index("D")


def laws(els, mul, e, level, triples=None):
    for x in els:
        assert mul(e, x) == x and mul(x, e) == e
        for y in els:
            assert (mul(x, mul(x, mul(x, y))) == e) == (level(x) <= level(y))
    if triples is None:
        triples = ((x, y, z) for x in els for y in els for z in els)
    count = 0
    for x, y, z in triples:
        assert mul(x, mul(y, z)) == mul(mul(x, y), mul(x, z))
        count += 1
    return count


def closure(gens, mul):
    seen, todo = set(gens), list(gens)
    while todo:
        x = todo.pop()
        for y in list(seen):
            for z in (mul(x, y), mul(y, x)):
                if z not in seen:
                    seen.add(z)
                    todo.append(z)
    return seen


def action(x):
    """x as a map on levels 0..8, after checking that it is well defined."""
    out = []
    for i in range(INF + 1):
        vals = {LEVEL[T[x][y]] for y in range(N) if LEVEL[y] == i}
        assert len(vals) == 1
        out.append(vals.pop())
    return out


def part1():
    mul = lambda x, y: T[x][y]
    c = laws(range(N), mul, E, lambda x: LEVEL[x])
    assert sorted(set(LEVEL)) == list(range(9)) and LEVEL.count(INF) == 1
    assert closure([E, G, H, ROOT1], mul) == set(range(N))
    print("table:", N, "labels,", INF, "ordinary levels,", c, "triples, laws and order hold")
    show = lambda f: " ".join("oo" if i == INF else str(i) for i in f)
    for name, x in (("root", ROOT1), ("g", G), ("h", H), ("g*h", T[G][H])):
        print("  %-4s label %s, level %d, action on levels 0..7: %s"
              % (name, D[x], LEVEL[x], show(action(x)[:INF])))
    reach = {i: sorted({action(x)[i] for x in range(N)} - {i, INF}) for i in range(INF)}
    print("  other ordinary levels reached from each level:", reach)
    return reach


ACT = [action(x) for x in range(N)]
ROOTS = [next(x for x in range(N) if LEVEL[x] == i and T[x][x] == E) for i in range(INF)] + [E]


def enlarged(M, reach):
    size = [M if i in (1, 3, 5) else 1 for i in range(INF)]
    assert all(size[i] <= size[k] for i in reach for k in reach[i])
    top = (INF, 0)
    lam = [(i, s) for i in range(INF) for s in range(size[i])] + [top]

    def hat(x, q):
        i = ACT[x][q[0]]
        return top if i == INF else (i, q[1])

    def norm(x, t):
        j = t[0] if t[1] == 0 else t[0] + 1        # first old level j with (j,0) >= t
        return (T[ROOTS[j]][x], t)

    def level(X):
        return min((LEVEL[X[0]], 0), X[1])

    one = (E, top)

    def mul(X, Y):
        if X == one:
            return Y
        if Y == one or hat(X[0], level(Y)) >= X[1]:
            return one
        return norm(T[X[0]][Y[0]], min(X[1], hat(X[0], Y[1])))

    els = sorted({norm(x, t) for x in range(N) for t in lam})
    if M <= 2:
        c, how = laws(els, mul, one, level), "all"
    else:
        rng = random.Random(1)
        c = laws(els, mul, one, level, ([rng.choice(els) for _ in range(3)] for _ in range(300000)))
        how = "random"
    assert {level(X) for X in els} == set(lam)
    g, h = (G, top), (H, top)
    V = mul(g, h)
    at = lambda X, q: level(mul(X, (E, q)))
    pos = lam.index
    u, a, b, c0 = (0, 0), (2, 0), (4, 0), (7, 0)
    assert level(h) == u and at(h, u) == a and at(h, a) == c0
    assert level(g) == a and at(g, a) == b and at(g, b) == c0
    assert pos(at(V, a)) == pos(c0) - 1
    print("M = %d: %d labels, %d ordinary levels, %d triples (%s); marks at levels %s; (g*h)(a) at level %d"
          % (M, len(els), len(lam) - 1, c, how, [pos(q) for q in (u, a, b, c0)], pos(at(V, a))))


if __name__ == "__main__":
    r = part1()
    for M in (1, 2, 3):
        enlarged(M, r)
