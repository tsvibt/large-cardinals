# Provenance. Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/check-arithmetic-shifts.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Exact finite checks for arithmetic-shifts.md. Run with Python 3."""
from itertools import product


def star(x, y):
    if y <= x:
        return (1 << x) + y
    return y % x if x else y


def derived_power(x):
    s = star(x, x)
    return star(star(s, x), star(s, s))


def derived_zero(x):
    t = derived_power(x)
    return star(t, star(t, t))


def padded_sum(x, y, m, r):
    """Use M=2^m, K=2^r, B=2^K. The uniform term uses r=M."""
    M = star(m, 0)
    K = star(r, 0)
    assert m >= max(x, y) and M > x + y and K >= M + max(x, y)
    assert r >= 1 and (1 << K) > 3 * M + x + 2 * y
    P = star(K, star(m, x))
    Q = star(K, star(m, y))
    R = star(Q, star(star(r, 1), 0))
    return star(M, star(R, P))


def rem_via_star(x, y):
    # The sum formula is checked independently. Use + for the macro here.
    def raw(u, v):
        return star(v, u + v + v)
    return raw(raw(x, y), x + 1)


def force(orbit, n):
    """Construct the forced part of j, checking the exact extension criterion."""
    assert len(orbit) == n + 1 and all(x < y for x, y in zip(orbit, orbit[1:]))
    J = dict(zip(orbit, orbit[1:]))
    A = {orbit[0]}
    for _ in range(n):
        B = A | {J[x] for x in A}
        for x, y in product(A, repeat=2):
            z = star(x, y)
            w = star(J[x], J[y])
            if J.setdefault(z, w) != w:
                return None
            B.add(z)
        A = B
    assert set(J) <= A
    offset = 0
    for x, y in sorted(J.items()):
        if y - x < offset:
            return None
        offset = y - x
    J.setdefault(max(A), max(A) + offset)
    return J


def interpolate(J):
    vals = []
    delta = 0
    for x in range(max(J) + 1):
        if x in J:
            delta = J[x] - x
        vals.append(x + delta)
    return vals


def check_direct(n, a, vals):
    assert 0 <= a < len(vals) and a < vals[a]
    assert vals[0] >= 0 and all(x < y for x, y in zip(vals, vals[1:]))
    A = {a}
    for _ in range(n):
        B = A | {vals[x] for x in A}
        for x, y in product(A, repeat=2):
            z = star(x, y)
            assert vals[z] == star(vals[x], vals[y])
            B.add(z)
        assert max(B) < len(vals)
        A = B
    return A


def path_closure(chain, rounds, op=star):
    assert all(x < y for x, y in zip(chain, chain[1:]))
    A = set(zip(chain, chain[1:]))
    for _ in range(rounds):
        A |= {(op(a, c), op(b, d)) for (a, b), (c, d) in product(A, repeat=2)}
    return A


def main():
    good = path_closure([2, 4, 8], 2)
    bad = path_closure([1, 2, 3], 2)
    assert len(good) == 24 and all(x <= y for x, y in good)
    assert (1, 0) in bad
    assert (2, 0) in path_closure([1, 2, 4], 2)
    print('Path: 2,4,8 passes with 24 arrows. Both 1,2,3 and 1,2,4 fail.')
    def linear(x, y):
        return 2*x+y if y <= x else (y % x if x else y)
    assert all(y == 2*x for x,y in path_closure([1,2,4,8,16,32], 5, linear))
    print('Linear control checked for five rounds.')
    for x in range(17):
        assert derived_power(x) == (1 << x)
        assert derived_zero(x) == 0
    print('Derived power and zero checked on 0 through 16.')
    # Check the actual tower choice for the two smallest input bounds.
    for z in (0, 1):
        m = star(star(z, 0), 0)
        for x, y in product(range(z + 1), repeat=2):
            assert padded_sum(x, y, m, 1 << m) == x + y
    print('Uniform addition formula checked at bounds 0 and 1.')
    # Same identity with shorter admissible pads, keeping bit lengths small.
    for x, y in product(range(14), repeat=2):
        m = max(3, x, y)
        assert padded_sum(x, y, m, m + 1) == x + y
    print('Addition with shorter admissible pads checked on 196 pairs.')
    for x, y in product(range(256), repeat=2):
        assert rem_via_star(x, y) == (x % y if y else x)
    print('Remainder including both zero cases checked on 65536 pairs.')
    for n, orbit in [(1, (1, 2)), (2, (1, 2, 4))]:
        J = force(orbit, n)
        assert J is not None
        vals = interpolate(J)
        assert set(J) <= check_direct(n, orbit[0], vals)
        print('n =', n, 'orbit', orbit, 'j =', vals)
    assert force((1, 2, 3), 2) is None
    print('Orbit (1, 2, 3) correctly rejected at n = 2.')


if __name__ == '__main__':
    main()
