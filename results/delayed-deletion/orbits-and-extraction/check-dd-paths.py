# Provenance. Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/check-dd-paths.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Checks for DD-paths.md. Python 3.10+, standard library, run without -O."""
from functools import cache

if not __debug__:
    raise SystemExit("Run without -O")


def val(x):
    assert x > 0
    return (x & -x).bit_length() - 1


def at(a, i, s):
    return a[i] if i < len(a) else s


def delta(a):
    return next((j for j, x in enumerate(a) if x != j), len(a))


def compose(a, b):
    return tuple(a[x] for x in b if x < len(a))


def check_answer(s, a, b, c):
    assert all(0 <= x < s for x in c) and sorted(set(c)) == list(c)
    assert delta(c) == at(a, delta(b), s)
    assert compose(c, a) == compose(a, b)


def classical(n):
    """Build star by the usual recursion, independently of path multiplication."""
    N = 1 << n
    rows = [None] * N
    rows[0] = list(range(1, N)) + [0]

    def star(i, j):
        row = rows[i % N]
        return row[(j - 1) % len(row)]

    for i in reversed(range(1, N)):
        x = (i + 1) % N
        row = []
        while x:
            assert x > i and (not row or x > row[-1])
            row.append(x)
            x = star(x, i + 1)
        row.append(0)
        assert len(row) & (len(row) - 1) == 0
        rows[i] = row
    masks = [tuple(val(star(i, 1 << j)) for j in range(val(len(rows[i]))))
             for i in range(N)]
    return star, masks, len(rows[1])


def abstract_rows(m):
    """C_m with columns starting at 0, periods truncated just after m-1."""
    rows = [list(range(m))] + [None] * (m - 1)
    for i in reversed(range(1, m)):
        row = [i]
        while row[-1] < m - 1:
            higher = rows[row[-1] + 1]
            x = higher[i % len(higher)]
            assert row[-1] < x < m
            row.append(x)
        rows[i] = row
    return rows


def test_arithmetic():
    for m in range(8, 513, 8):
        rows = abstract_rows(m)
        R = m & -m
        if m == R:
            star, _, _ = classical(val(m))
            for i, row in enumerate(rows):
                for j in range(m):
                    assert row[j % len(row)] == (star(i, j + 1) - 1) % m
        else:
            low = abstract_rows(2 * R)
            assert rows[m - 2*R:] == [[m - 2*R + x for x in row] for row in low]
            i = m - 2*R - 1
            assert rows[i][:3] == [i, m - R - 1, m - 1]


def generated(s, h):
    """Construct a board for two examples only. The rule is not always viable."""
    @cache
    def answer(a, b):
        u = at(a, delta(b), s)
        c = list(range(u))
        for j, image in enumerate(compose(a, b)):
            if a[j] < u:
                continue
            while len(c) < a[j]:
                c.append(c[-1] + 1)
            c.append(image)
        result = tuple(c)
        check_answer(s, a, b, result)
        return result

    masks = {h}
    while True:
        extra = {answer(a, b) for a in masks for b in masks} - masks
        if not extra:
            break
        masks.update(extra)
    assert tuple(range(s)) in masks
    assert all(answer(a, b) in masks for a in masks for b in masks)

    @cache
    def height(a):
        return 1 + max((height(answer(a, b)) for b in masks
                        if delta(b) < len(a)), default=0)

    assert max(height(a) for a in masks if delta(a) < s) == len(masks) - 1
    return masks, answer


def run(s, h, select):
    """A single finite tree, compressed by sharing identical calls."""
    U = (tuple(range(s)), h)
    nodes = {}
    resets = set()

    todo = [(U, U)]
    while todo:
        A, B = todo[-1]
        if len(B) == 2:
            X = A
        elif (A, B[:-1]) in nodes:
            X = nodes[A, B[:-1]][0]
        else:
            todo.append((A, B[:-1]))
            continue
        a, b, x = A[-1], B[-1], X[-1]
        D = select(A, B)
        check_answer(s, a, b, D)
        check_answer(s, x, h, D)
        if not x:
            assert D == U[0]
            resets.add(len(X))
            result, terminal = A, (A, B)
        else:
            left = X + (D,)
            if (left, A) not in nodes:
                todo.append((left, A))
                continue
            result, terminal = nodes[left, A]
        assert result[:len(A)] == A and result[-1] == compose(a, b)
        nodes[A, B] = (result, terminal)
        todo.pop()

    # From now on, lookups only. No additional calls to product.
    n = min(map(val, resets))
    N = 1 << n
    star, _, period = classical(n)
    for (A, B), (P, _) in nodes.items():
        assert len(P) % N == star(len(A) - 1, len(B))
        if len(resets) == 1:
            assert len(P) <= N and (len(P) < N or not P[-1])
    A = U
    degrees = [1]
    while A[-1]:
        P, (Q, B) = nodes[A, U]
        assert Q == P and P[-1] == compose(A[-1], h)
        assert B[:2] == U and (not P[-1] or len(B) > 2)
        if P[-1]:
            assert (P, U) in nodes and len(P) > len(A)
        degrees.append(len(P) - 1)
        A = P
    if len(resets) == 1:
        assert resets == {N}
        assert period >= 1 << (len(degrees) - 1)
    return degrees, sorted(resets), len(nodes)


def last_set(s, h, n, choose):
    """Increasing rows. Zero cells never participate in the construction."""
    star, _, _ = classical(n)
    N = 1 << n
    sets = [set() for _ in range(N)]
    sets[1].add(h)
    for i in range(1, N):
        assert sets[i]
        for j in range(1, max(i, 2)):
            w = star(i, j)
            if not w:
                continue
            assert w > i
            for a in sets[i]:
                for b in sets[j]:
                    D = choose(i, j, a, b)
                    check_answer(s, a, b, D)
                    sets[w].add(D)
    bound = min(at(a, 0, s) for a in sets[-1])
    # Verify the implied products and all the skipped equations after clipping.
    clipped = [{tuple(x for x in a if x < bound) for a in S} for S in sets]
    assert clipped[-1] == {()}
    for i in range(1, N):
        for j in range(1, max(i, 2)):
            target = (star(i, j + 1) - 1) % N
            for a in clipped[i]:
                for b in clipped[j]:
                    assert compose(a, b) in clipped[target]
                    if not star(i, j):
                        check_answer(bound, a, b, tuple(range(bound)))
    return bound


def test_trees():
    for n in range(2, 8):
        star, masks, period = classical(n)
        def choose(A, B):
            return masks[star(len(A) - 1, len(B) - 1)]
        deg, res, calls = run(n, masks[1], choose)
        assert res == [2**n] and deg[-1] == 2**n - 1
        print("classical", n, "period", period, "degrees", deg,
              "resets", res, "positive calls", calls)
    for s, h in [(5, (1, 2, 4)), (9, (1, 2, 4, 8))]:
        board, answer = generated(s, h)
        deg, res, calls = run(s, h, lambda A, B: answer(A[-1], B[-1]))
        assert len(board) == {5: 26, 9: 116}[s]
        assert deg == [1, 11, 15, 31] and res == [16, 24, 32]
        star, labels, _ = classical(5)
        labels[0], labels[1] = tuple(range(s)), h
        assert set(labels) <= board
        def choose_local(A, B):
            return labels[star(len(A) - 1, len(B) - 1)]
        same_deg, same_res, _ = run(s, h, choose_local)
        assert same_deg == deg and same_res == [32]
        assert last_set(s, h, 5, lambda i, j, a, b: labels[star(i, j)]) == s
        bounds = [last_set(s, h, n, lambda i, j, a, b: answer(a, b))
                  for n in range(2, 9)]
        assert bounds == [2, 3, 4, 3, 3, 3, 3]
        print("Last-set bounds", bounds, "alternative at level 5", s)
        if s == 9:
            _, nine, _ = classical(9)
            assert nine[1] == h and nine[12] == (0, 1, 4, 5)
            assert nine[12] not in board
        print("generated", s, "masks", len(board), "degrees", deg,
              "resets", res, "positive calls", calls, "alternative", same_res)


if __name__ == "__main__":
    test_arithmetic()
    test_trees()
    print("All checks passed.")
