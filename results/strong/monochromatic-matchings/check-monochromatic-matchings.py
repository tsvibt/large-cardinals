# Provenance. Imported 2026-12-31. Source: branch cardinals/strong-monochromatic-matchings, commit 20305c4e81d9, path jobs/2026-12-26-strong-monochromatic-matchings/check-monochromatic-matchings.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Check ordered monochromatic matching copies from dimension four to three.

Python 3.10+. Use no external packages. A subfamily of long colorings suffices.
Bit zero is the first coordinate. A coloring is a bitset of vertices of color 1.
"""
from collections import deque
from itertools import combinations, product


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def project(x, positions):
    return sum(((x >> i) & 1) << j for j, i in enumerate(positions))


def matchings(n):
    """All matchings using at most two directions, in mate-array form."""
    out = set()
    for i, j in combinations(range(n), 2):
        rest = [a for a in range(n) if a not in (i, j)]
        for dirs in product((i, j), repeat=1 << len(rest)):
            h = tuple(x ^ (1 << dirs[project(x, rest)]) for x in range(1 << n))
            assert all(h[h[x]] == x and (x ^ h[x]).bit_count() == 1
                       for x in range(1 << n))
            out.add(h)
    return sorted(out)


def colorings():
    """All interior predicates, and one first-bit block with arbitrary constants elsewhere."""
    out = set()
    for labels in product((0, 1, 2), repeat=4):
        if labels.count(2) > 1:
            continue
        def color(x):
            a = labels[project(x, (1, 2))]
            return (x & 1) if a == 2 else a
        out.add(sum(color(x) << x for x in range(16)))
    return sorted(out)


def edges(h):
    return [(x, y) for x, y in enumerate(h) if x < y]


def possible_short_colors(edge_projection, h):
    """All color tables attainable for this cut and short matching.

    One long edge can be selected independently for each short edge, since
    different short edges have disjoint inverse images.
    """
    choices = [edge_projection.get(e, ()) for e in edges(h)]
    return {sum(c * ((1 << a) | (1 << b)) for (a, b), c in zip(edges(h), cs))
            for cs in product(*choices)}


def relation(F, H, short, cuts):
    """Rows of the allowed relation, one bitset of colorings per short matching."""
    rows = [0] * len(short)
    for q in cuts:
        image = {}
        for a, b in edges(H):
            if q[a] != q[b]:
                pair = tuple(sorted((q[a], q[b])))
                image.setdefault(pair, set()).add((F >> a) & 1)
        for i, h in enumerate(short):
            for f in possible_short_colors(image, h):
                rows[i] |= 1 << f
    return tuple(rows)


def instance(reversal=False, single=False):
    short = matchings(3)
    long = matchings(4)
    assert (len(long), len(short)) == (88, 9)
    if single:
        long = [h for h in long if len({x ^ y for x, y in edges(h)}) == 1]
    colors = colorings()
    positions = list(combinations(range(4), 3))
    if reversal:
        positions += [s[::-1] for s in positions]
    cuts = [tuple(project(x, s) for x in range(16)) for s in positions]
    domains = [(1 << len(short)) - 1] * len(long) + [(1 << 256) - 1] * len(colors)
    adjacency = [[] for _ in domains]
    for i, H in enumerate(long):
        for j, F in enumerate(colors, len(long)):
            if any(((F >> a) ^ (F >> b)) & 1 for a, b in edges(H)):
                continue
            rows = relation(F, H, short, cuts)
            adjacency[i].append((j, rows))
            transpose = [0] * 256
            for k, row in enumerate(rows):
                for f in bits(row):
                    transpose[f] |= 1 << k
            adjacency[j].append((i, tuple(transpose)))
    return domains, adjacency, len(long), len(colors)


def solve(domains, adjacency):
    """Exhaustive search with arc consistency. No structural lemmas assumed."""
    nodes = 0

    def visit(d, todo):
        nonlocal nodes
        nodes += 1
        while todo:
            i = todo.popleft()
            for j, relation_ij in adjacency[i]:
                supported = 0
                for a in bits(d[i]):
                    supported |= relation_ij[a]
                new = d[j] & supported
                if not new:
                    return False
                if new != d[j]:
                    d[j] = new
                    todo.append(j)
        remaining = [i for i, v in enumerate(d) if v.bit_count() > 1]
        if not remaining:
            return True
        i = min(remaining, key=lambda k: (d[k].bit_count(), -len(adjacency[k])))
        for a in bits(d[i]):
            dd = d.copy()
            dd[i] = 1 << a
            if visit(dd, deque([i])):
                return True
        return False

    return visit(domains, deque(range(len(domains)))), nodes


def direct_relation(F, H):
    """Check the defining equations using every ordered cut and section, 4 to 3."""
    rows = [0] * len(matchings(3))
    short = {h: i for i, h in enumerate(matchings(3))}
    sections = 0
    for omitted in range(4):
        mask = (1 << omitted) - 1

        def drop(x):
            return (x & mask) | ((x >> (omitted + 1)) << omitted)

        base = [(y & mask) | ((y >> omitted) << (omitted + 1)) for y in range(8)]
        for inserted in product((0, 1), repeat=8):
            r = tuple(b | (a << omitted) for b, a in zip(base, inserted))
            sections += 1
            assert all(drop(x) == y for y, x in enumerate(r))
            h = tuple(drop(H[x]) for x in r)
            if any(H[x] != r[h[y]] for y, x in enumerate(r)):
                continue
            assert h in short
            f = sum(((F >> x) & 1) << y for y, x in enumerate(r))
            rows[short[h]] |= 1 << f
    assert sections == 1024
    return tuple(rows)


def tiny_obstruction(domains, adjacency, nh):
    # Two interior bits a, b. The three colorings below ignore both end bits.
    # Each matching uses the last direction outside the stated condition.
    def mate(condition, direction):
        return tuple(x ^ (1 << (direction if condition((x >> 1) & 1, (x >> 2) & 1)
                                else 3)) for x in range(16))

    def table(predicate):
        return sum(int(predicate((x >> 1) & 1, (x >> 2) & 1)) << x for x in range(16))

    H = [mate(lambda a, b: a, 2),
         mate(lambda a, b: b and not a, 0),
         mate(lambda a, b: b, 1)]
    F = [table(lambda a, b: a or not b),
         table(lambda a, b: b),
         table(lambda a, b: a or b)]
    indexes = ([matchings(4).index(h) for h in H] +
               [nh + colorings().index(f) for f in F])
    a = [[(indexes.index(j), r) for j, r in adjacency[i] if j in indexes]
         for i in indexes]
    assert sum(map(len, a)) == 14
    for i, rows in enumerate(a[:3]):
        for j, allowed in rows:
            assert direct_relation(F[j - 3], H[i]) == allowed
    print("Edge and section checks agree on all 7 incidences (1,024 sections each).")
    return solve([domains[i] for i in indexes], a)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("The checks require assertions. Run without -O or -OO.")
    for single, reversal in [(False, False), (True, False), (False, True)]:
        domains, adjacency, nh, nf = instance(reversal=reversal, single=single)
        if not (single or reversal):
            small = tiny_obstruction(domains, adjacency, nh)
            print("Three matchings and three colorings (feasible, search nodes)", small)
            assert small == (False, 1)
        answer, nodes = solve(domains, adjacency)
        print(f"{nh} matchings, {nf} color tables, "
              f"{sum(map(len, adjacency))//2} incidences, "
              f"reversal={reversal}, feasible={answer}, search nodes={nodes}")
        assert (nh, nf) == (4 if single else 88, 48)
        assert sum(map(len, adjacency)) // 2 == (72 if single else 1124)
        assert answer == single
        if not answer:
            assert nodes == 1
