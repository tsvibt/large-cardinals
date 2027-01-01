# Provenance. Imported 2026-12-31. Source: branch cardinals/woodin-multiple-reaches, commit ec225533b749, path jobs/2026-12-26-woodin-multiple-reaches/check-woodin-reach.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite tests for the multiple-reach ZFC construction. Run with Python 3.10+.

No external packages. The comparison uses only the recursive rule on keys.
These checks sample the construction and do not decide well-foundedness.
"""
from functools import cache, cmp_to_key
from itertools import product
from collections import Counter

# 0 is the constant. Other IDs refer to an address, a kind, and parameters.
# IDs are never used for comparisons of distinct letters.
M, C, P = range(3)
nodes = [None]
counts = Counter()


@cache
def node(u, kind, data):
    nodes.append((u, kind, data))
    return len(nodes) - 1


def mark(u, n):
    return node(u, M, (n,))


def start(u):
    return node(u, C, ())


def pack(u, t, x):
    return node(u, P, (t, x))


def lex(a, b):
    for x, y in zip(a, b, strict=True):
        if x != y:
            return compare(x, y)
    return 0


def keys(x, y):
    a, k, d = nodes[x]
    b, l, e = nodes[y]
    if a != b:
        return lex(a, b)
    if k != l:
        return -1 if k < l else 1
    if k == M:
        return (d > e) - (d < e)
    return lex(d, e)


def args(x):
    a, k, d = nodes[x]
    return a + d if k == P else a


@cache
def compare(x, y):
    if x == y:
        return 0
    if not x or not y:
        return 1 if x else -1
    if keys(x, y) < 0:
        return -1 if all(compare(a, y) < 0 for a in args(x)) else 1
    return 1 if all(compare(b, x) < 0 for b in args(y)) else -1


def sorted_terms(xs):
    return sorted(xs, key=cmp_to_key(compare))


def strict(xs):
    return all(compare(a, b) < 0 for a, b in zip(xs, xs[1:]))


def active(u, t, x):
    # Only called on positive letters whose address is >= u.
    w, k, d = nodes[x]
    return compare(start(u), x) <= 0 and (
        compare(x, t) <= 0 or (w == u and k == P and compare(d[0], t) <= 0)
    )


@cache
def valid(x):
    if not x:
        return True
    u, k, d = nodes[x]
    if not all(valid(a) and compare(a, x) < 0 for a in args(x)):
        return False
    if k != P:
        return True
    t, y = d
    return bool(y) and compare(start(u), t) <= 0 and lex(nodes[y][0], u) >= 0 and active(u, t, y)


def structural(f, x):
    v, k, d = nodes[x]
    return node(tuple(map(f, v)), k, tuple(map(f, d)) if k == P else d)


@cache
def shift(u, t, x):
    if not x:
        return 0
    if lex(nodes[x][0], u) < 0:
        return structural(lambda y: shift(u, t, y), x)
    return pack(u, t, x) if active(u, t, x) else x


def support(xs):
    result = set(xs)
    pending = list(result)
    while pending:
        x = pending.pop()
        if x:
            for y in args(x) + (start(nodes[x][0]),):
                if y not in result:
                    result.add(y)
                    pending.append(y)
    return result


def compression(u, t, terms):
    # Define the compression by the interval cut, independently of active().
    c = start(u)
    h = pack(u, t, c)
    high = [x for x in sorted_terms(terms) if x and lex(nodes[x][0], u) >= 0]
    fresh = 1 + max((nodes[x][2][0] for x in high if nodes[x][:2] == (u, M)), default=-1)
    replacement = {}
    for x in high:
        v, k, d = nodes[x]
        if compare(c, x) <= 0 and compare(x, h) < 0:
            replacement[x] = mark(u, fresh)
            fresh += 1
            if v != u:
                counts["later roots compressed"] += 1
        elif v == u and k == P and d[0] == t:
            replacement[x] = d[1]

    @cache
    def g(x):
        assert x in terms
        if x and lex(nodes[x][0], u) < 0:
            return structural(g, x)
        return replacement.get(x, x)

    return g


def test_family(letters, addresses, moves):
    xs = sorted_terms(letters)
    assert all(compare(x, y) < 0 for j, y in enumerate(xs) for x in xs[:j])
    assert all(valid(x) for x in xs)
    entries = {}
    for u in addresses:
        c = start(u)
        reaches = [t for t in xs if compare(c, t) <= 0]
        heads = []
        for t in reaches:
            j = lambda x: shift(u, t, x)
            h = j(c)
            heads.append(h)
            assert compare(t, h) < 0 and h == pack(u, t, c)
            assert all(j(x) == x for x in xs if compare(x, c) < 0)
            assert all(j(start(v)) == start(v) for v in addresses
                       if lex(u, v) < 0 and compare(t, start(v)) < 0)
            row = [j(x) for x in xs]
            assert strict(row) and all(valid(y) for y in row)
            entries[u, t] = row
        assert strict(heads)
        for i, s in enumerate(reaches):
            assert all(shift(u, s, h) == h for h in heads[i+1:])
    counts["shifts"] += len(entries)
    terms = support(letters | {y for row in entries.values() for y in row}
                    | {start(v) for v in addresses})
    ordered = sorted_terms(terms)
    test_encoding(ordered)
    for u, t in moves:
        c = start(u)
        g = compression(u, t, terms)
        ys = [g(x) for x in ordered]
        assert strict(ys) and all(valid(y) for y in ys)
        test_encoding(ys)
        assert all(g(x) == x for x in ordered if compare(x, c) < 0)
        assert compare(g(t), c) < 0 and g(pack(u, t, c)) == c
        for x, jx in zip(xs, entries[u, t], strict=True):
            assert g(jx) == x
            counts["left inverse"] += 1
        for (v, s), outputs in entries.items():
            if lex(v, u) >= 0:
                continue
            gv = tuple(map(g, v))
            assert lex(gv, u) < 0 and g(start(v)) == start(gv)
            assert compare(start(gv), g(s)) <= 0
            for x, y in zip(xs, outputs, strict=True):
                assert g(y) == shift(gv, g(s), g(x))
                counts["transport"] += 1
                if s != g(s):
                    counts["transport with changed reach"] += 1
                if v != gv and s != g(s) and x != g(x) and y != g(y):
                    counts["all four changed"] += 1
                h = pack(u, t, c)
                if all(compare(a, h) < 0 for a in v + (s, x)):
                    assert compare(y, h) < 0
        counts["moves"] += 1
        g.cache_clear()


def crossing():
    v = (0, 0, 0)
    p = start(v)
    u = (p, 0, 0)
    q = start(u)
    A = lambda x: shift(v, p, x)
    L = lambda x: shift(v, q, x)
    B = lambda x: shift(u, q, x)
    assert strict([p, A(p), q, L(p), L(q), B(q)])
    assert A(q) == q and A(L(p)) == L(p)
    assert L(L(p)) != L(p)  # iterating at the very same reach
    xs = {0, p, q, A(p), L(p), L(q), L(L(q)), B(q), B(L(q)), B(B(q))}
    # Copy by B and realize both surviving shifts at the same start.
    h = B(q)
    g = compression(u, q, support(xs | {B(x) for x in xs} | {L(x) for x in xs} | {B(L(x)) for x in xs}))
    assert g(p) == p and g(q) != q and g(h) == q
    for x in xs:
        assert g(B(x)) == x
        assert shift(v, g(q), g(x)) == g(L(x))
        assert shift(v, g(B(q)), g(B(x))) == g(B(L(x)))
    assert shift(v, g(q), g(h)) == g(h)
    assert compare(g(h), shift(v, g(h), g(h))) < 0
    print("Crossing including both shifts after the copy passed.")
    return xs, v, u



# A separate implementation of the 5-ary tree order, using dominance first.
trees = [None]
nums = {0: 0}


@cache
def five(args5):
    assert len(args5) == 5
    if args5[:4] == (0, 0, 0, 0) and args5[4] in nums:
        nums[len(trees)] = 1 + nums[args5[4]]
    trees.append(args5)
    return len(trees) - 1


@cache
def below(x, y):
    # Pure chains in the last coordinate form the initial omega.
    # Comparing them directly avoids stack depth proportional to a mark.
    if x in nums or y in nums:
        return x in nums and (y not in nums or nums[x] < nums[y])
    if any(x == a or below(x, a) for a in trees[y]):
        return True
    for a, b in zip(trees[x], trees[y]):
        if a != b:
            return below(a, b) and all(below(t, y) for t in trees[x])
    return False


@cache
def numeral(i):
    x = 0
    for _ in range(i):
        x = five((0, 0, 0, 0, x))
    return x


@cache
def encode(x):
    if x == 0:
        return 0
    v, k, d = nodes[x]
    lead = tuple(map(encode, v))
    if k == M:
        return five(lead + (numeral(d[0]), 0))
    if k == C:
        return five(lead + (five((0, 0, 0, numeral(1), 0)), 0))
    return five(lead + tuple(map(encode, d)))


def test_encoding(ordered):
    # Adjacent comparisons include every term in the finite support.
    a = list(map(encode, ordered))
    assert len(set(a)) == len(a)
    for x, y in zip(a, a[1:]):
        assert below(x, y) and not below(y, x)
        counts["5-ary comparisons"] += 1


def nested_copies():
    # Reuse the compressed labels through several copies. Only selected
    # entries are requested here. This is not a complete game enumeration.
    v = (0, 0, 0)
    p = start(v)
    first = (0, p, 0)
    mid = (p, 0, 0)
    last = (p, p, 0)
    rows = [last, mid, first, v]
    terms = {0, p, mark(v, 0), mark(v, 6)} | set(map(start, rows))
    bound = None
    for u in rows:
        c = start(u)
        if bound is not None:
            assert compare(c, bound) < 0
        t = sorted_terms(terms)[-1]
        assert compare(c, t) <= 0
        h = shift(u, t, c)
        # Force a lower shift acting on the current maximum.
        if u != v:
            terms.add(shift(v, t, t))
        extended = support(terms | {shift(u, t, x) for x in terms})
        g = compression(u, t, extended)
        assert all(g(shift(u, t, x)) == x for x in terms)
        if u != v:
            assert g(shift(v, t, t)) == shift(v, g(t), g(t))
        terms = set(map(g, extended))
        assert all(valid(x) for x in terms)
        assert g(h) == c
        bound = g(h)
        test_encoding(sorted_terms(terms))
    print("Four successive compressions passed.")



def fill_all(alphabet, table):
    """One literal fill. Only the old alphabet supplies triples and extra reaches."""
    xs, rows = set(alphabet), {key: dict(row) for key, row in table.items()}
    for v in product(alphabet, repeat=3):
        c = start(v)
        xs.add(c)
        for s in {c} | {t for t in alphabet if compare(c, t) <= 0}:
            rows.setdefault((v, s), {})
    for (v, s), row in rows.items():
        for x in alphabet | {start(v)}:
            value = shift(v, s, x)
            assert row.setdefault(x, value) == value
            xs.add(value)
    return xs, rows


def copy_table(xs, rows, choice):
    """Complete the chosen map, compute the closure and check the two prescriptions."""
    u, t = choice
    c = start(u)
    image = {x: shift(u, t, x) for x in xs}
    h = image[c]
    assert strict([image[x] for x in sorted_terms(xs)])
    assert compare(t, h) < 0
    assert all(image[x] == x for x in xs if compare(x, c) < 0)
    D = {x for x in xs if compare(x, t) <= 0}
    while True:
        old_size = len(D)
        for (v, s), row in rows.items():
            if lex(v, u) < 0 and set(v) <= D:
                D.add(start(v))
                if s in D:
                    D.update({y for x, y in row.items() if x in D})
        if len(D) == old_size:
            break
    assert all(compare(x, h) < 0 for x in D)
    new, starts = {}, {}

    def prescribe(key, a, x, y):
        assert starts.setdefault(key[0], a) == a
        assert new.setdefault(key, {}).setdefault(x, y) == y

    for (v, s), row in rows.items():
        copied = (tuple(image[a] for a in v), image[s])
        for x, y in row.items():
            prescribe(copied, image[start(v)], image[x], image[y])
            if lex(v, u) < 0 and set(v) <= D and s in D and x in D:
                prescribe((v, s), start(v), x, y)
    union = xs | set(image.values())
    g = compression(u, t, support(union))
    assert strict([g(x) for x in sorted_terms(union)])
    assert all(g(image[x]) == x for x in xs)
    relabeled = {}
    for (v, s), row in new.items():
        gv = tuple(map(g, v))
        # Even a fixed address may have a moved start before relabeling.
        assert start(gv) == g(starts[v]) and starts[v] in row
        relabeled[gv, g(s)] = {g(x): g(y) for x, y in row.items()}
        assert all(shift(gv, g(s), g(x)) == g(y) for x, y in row.items())
    result = set(map(g, union)), relabeled, g(h)
    g.cache_clear()
    return result


def small_games():
    # The unique first move at n=1 must continue. Check every terminal reply.
    xs, rows = fill_all({0}, {})
    assert len(rows) == 1
    next_xs, next_rows, head = copy_table(xs, rows, next(iter(rows)))
    one_xs, one_rows = fill_all(next_xs, next_rows)
    for choice in one_rows:
        assert compare(start(choice[0]), head) >= 0
        copy_table(one_xs, one_rows, choice)
    print("n=1 complete tree, terminal copies", len(one_rows))
    # Two fills before the first move. No claim about the rest of this tree.
    two_xs, two_rows = fill_all(xs, rows)
    for choice in two_rows:
        copy_table(two_xs, two_rows, choice)
    print("n=2 first round, all choices", len(two_rows))



def main():
    nested_copies()
    letters, v, u = crossing()
    p, q = start(v), start(u)
    addresses = set(product((0, p), repeat=3)) | {(0, 0, q), (0, q, p), (p, p, q)}
    letters |= {start(w) for w in addresses} | {mark(w, i) for w in (v, u) for i in (0, 4)}
    letters |= {shift(w, start(w), start(w)) for w in addresses}
    letters |= {shift(v, x, x) for x in (p, q, shift(u, q, q))}
    moves = {(w, start(w)) for w in addresses} | {
        (w, t) for w in (v, u) for t in letters if compare(start(w), t) <= 0
    }
    test_family(letters, addresses, moves)
    for label, n in sorted(counts.items()):
        print(f"{label}  {n:,}")
    small_games()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
