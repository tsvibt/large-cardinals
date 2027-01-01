# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/check-deletion-trials.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Check the orbit arithmetic of sections 2 and 9 of the DD research draft.

Numbers here are *indices* along a surviving starter orbit.  A block (j,u)
means u iterations of the tail shift at index j.  Transported arrows store
only values forced by DJ=JK.  This is not a board generator or a check of
the infinite argument.  Run with Python 3 without -O.
"""
from itertools import accumulate


def act(blocks, i):
    for cutoff, count in reversed(blocks):
        if i >= cutoff:
            i += count
    return i


def trial(H, length, x):
    assert H >= max(6, length) and length >= 1
    u = [H + 1]
    for _ in range(H):
        u.append(sum(u) - 1)
    delta = sum(u)
    extra = x + 1
    end = length + extra + 3
    limit = H + (end + 1) * delta
    L = list(enumerate(u))
    base = tuple(range(H + 1))
    columns = [base]
    for _ in range(end):
        old = columns[-1]
        new = tuple(act(L, i) for i in old)
        assert old[-1] < new[0] and new[-1] <= limit
        assert all(a < b for a, b in zip(new, new[1:]))
        columns.append(new)
    first = columns[1]
    assert first == tuple(i + z for i, z in enumerate(accumulate(u)))

    # Check each edge witness on the base and the effect of its
    # successive transports by L on precisely the required arrows.
    for r in range(1, H + 1):
        points = base[:r] + (first[r - 1],)
        outputs = tuple(act(L[:r], i) for i in points)
        assert outputs == first[:r + 1]
        for source, target in zip(columns, columns[1:]):
            assert points == source[:r] + (target[r - 1],)
            assert outputs == target[:r + 1]
            points = tuple(act(L, i) for i in points)
            outputs = tuple(act(L, i) for i in outputs)
            assert max(outputs) <= limit

    # Eligibility of the first seven-entry cell, including its last bound.
    Q = [(1, u[0] - 1)] + [(i + 1, u[i]) for i in range(1, 6)]
    assert act(Q, 0) == 0
    src = base[1:7] + (first[5],)
    dst = tuple(act(Q, i) for i in src)
    assert dst[:6] == first[:6]
    assert dst[6] == first[6] - 1 == 4 + 2 * sum(u[:6])
    lift = lambda t: tuple(act(L, i) for i in t)
    c, d = first[:7], columns[2][:7]
    assert lift(src) == c[1:] + (columns[2][5],)
    assert lift(dst)[:6] == columns[2][:6]
    assert lift(dst)[-1] <= columns[2][6]
    assert lift(lift(src)) == d[1:] + (columns[3][5],)
    assert lift(lift(dst))[:6] == columns[3][:6]
    assert lift(lift(dst))[-1] <= columns[3][6]
    assert H < c[0] and c[-1] < d[0] and d[-1] < columns[3][0]

    # On the L-image the shift P has its values forced by PL=LL.
    P = {act(L, i): act(L, act(L, i)) for col in columns[:-1] for i in col}
    assert min(P) == c[0] and tuple(P[i] for i in c) == d
    start = 3 + extra
    for source, target in zip(columns[start:], columns[start + 1:]):
        assert tuple(P[i] for i in source) == target
    assert len(columns[start:]) == length + 1
    assert columns[x][H - 1] < columns[start][0]
    return limit


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    sizes = [trial(H, ell, x)
             for H in (*range(6, 23), 32, 48, 64)
             for ell in (1, 2, H // 2, H)
             for x in (0, 1, 7, 25)]
    print(f"Passed {len(sizes)} symbolic orbit checks. Largest index budget {max(sizes):,}.")
