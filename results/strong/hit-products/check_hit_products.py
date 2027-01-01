# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/check_hit_products.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Run with Python 3 and NumPy. Finite checks of the two products in hit-products.md."""
from itertools import product
import numpy as np


def double(x, y):
    return frozenset((x, y))


ordinals = []
for _ in range(12):
    ordinals.append(frozenset(ordinals))
left, right = ordinals[:5], ordinals[5:10]


def code(x, y):
    return frozenset([x, y] + [double(x, i) for i in left] + [double(y, j) for j in right])


def verify_collisions():
    pool = set(ordinals)
    for _ in range(2):
        pool |= {double(x, i) for x in pool for i in left + right}
    for x, y in product(pool, repeat=2):
        p = code(x, y)
        for tags, answer in ((left, x), (right, y)):
            assert [w for w in p if all(double(w, i) in p for i in tags)] == [answer]
    print(f"Direct decoding passed on {len(pool)**2:,} ordered pairs.")


def verify_tables():
    # Build a small transitive test arena with deliberate marker collisions.
    data = ordinals[:10] + [double(ordinals[0], ordinals[2]), double(ordinals[8], ordinals[8])]
    points = set(data)
    pairs = {(x, y): code(x, y) for x, y in product(data, repeat=2)}
    for p in pairs.values():
        points.add(p)
        points.update(p)
    relation = {(x, y) for i, x in enumerate(data) for j, y in enumerate(data)
                if (i * 7 + j * j) % 5 < 2}
    holder = frozenset(pairs[v] for v in relation)
    points.add(holder)
    assert all(p <= points for p in points)
    points = list(points)
    index = {a: k for k, a in enumerate(points)}
    n = len(points)
    E = np.array([[x in y for y in points] for x in points], dtype=bool)
    neighborhood = E | np.eye(n, dtype=bool)

    def bar(A, B):
        return ~(A & B.T)

    def star(A, B, center=None):
        domain = neighborhood if center is None else neighborhood[:, index[center], None]
        return A @ (B & domain)  # Boolean matrix multiplication

    # From here the table constructions only use bar, star and the generator E.
    C = bar(E, E)
    top = bar(C, bar(C, C))

    def neg(A):
        return bar(A, top)

    def tr(A):
        return neg(bar(top, A))

    def both(A, B):
        return neg(bar(A, tr(B)))

    incl = neg(star(neg(tr(E)), E))
    eq = both(incl, tr(incl))

    def second(A):
        return star(top, both(A, eq))

    def hit(prop):
        # prop(x, y) depends only on y. Return whether y has a member satisfying prop.
        return star(prop, E)

    tag_tests = []
    union = neg(top)
    required = top
    for _ in left + right:
        test = both(required, neg(hit(neg(union))))
        tag_tests.append(test)
        required = both(required, hit(test))
        union = neg(both(neg(union), neg(test)))

    def decoder(tags):
        # candidates(w,p) starts as the membership condition.
        candidates = E
        for t in tags:
            is_t = tag_tests[index_in_ordinals[t]]
            bad = both(neg(eq), neg(is_t))
            # exact(w,v) says v is the unordered pair of w with this tag.
            exact = both(both(E, hit(is_t)), neg(star(bad, E)))
            candidates = both(candidates, star(exact, E))
        return tr(both(candidates, neg(star(neg(eq), candidates))))

    index_in_ordinals = {x: i for i, x in enumerate(ordinals)}
    L, R = decoder(left), decoder(right)
    member_or_self = star(eq, top, holder)
    has_successor = star(E, top, holder)
    is_holder = both(member_or_self, neg(has_successor))
    in_holder = star(E, is_holder, holder)
    read = star(tr(both(L, in_holder)), R, holder)

    # Direct reference comparisons are separate from the table construction.
    assert np.array_equal(eq, np.eye(n, dtype=bool))
    for t, v in zip(tag_tests, ordinals):
        assert np.all(t == np.array([p == v for p in points]))
    for (x, y), p in pairs.items():
        assert np.flatnonzero(L[index[p]]).tolist() == [index[x]]
        assert np.flatnonzero(R[index[p]]).tolist() == [index[y]]
    expected = np.array([[(x, y) in relation for y in points] for x in points])
    assert np.array_equal(read, expected)
    assert np.all(second(read) == np.diag(expected))
    assert np.array_equal(star(read, E), expected @ E)
    print(f"Gate decoding passed on {len(pairs)} codes and all {n*n:,} table entries.")


if __name__ == "__main__":
    verify_tables()
    verify_collisions()
