# Provenance. Imported 2026-12-31. Source: branch cardinals/two-history-copying, commit ca70cfa997c5, path jobs/2026-12-27-two-history-copying/check-two-history.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for two-history-copying.md. Python 3.10+ with assertions on.
No simulation of the large cardinals, ultrapowers or forcing is attempted.
"""
from fractions import Fraction
from itertools import product
from math import comb, gcd


def words(n, alphabet="AB"):
    for letters in product(alphabet, repeat=n):
        yield "".join(letters)


def plus(u, v):
    p, q = u
    r, s = v
    return p+r, s if r else q+s


def val(w, weights=((0, 1), (1, 0))):
    t = (0, 0)
    for x in w:
        t = plus(t, weights[x == 'B'])
    return t


def copy_by_tail(a, digit, z):
    if z < a:
        return z
    r, s = a
    p, q = z
    t = (p-r, q if p > r else q-s)
    assert plus(a, t) == z
    return plus(plus(a, digit), t)


def move(point, instruction):
    p, q = point
    r, s, vertical = instruction
    if vertical:
        if p < r or (p == r and q < s):
            return point
        return p+1, q-s if p == r else q
    if p == r and q >= s:
        return p, q+1
    return point


def moves(d):
    return [(r, s, t) for r in range(d+1) for s in range(d+1-r) for t in (0, 1)]


def raw_quotient(w):
    n = len(w)
    a = w.count('A')
    return a, n-a, n-len(w.rstrip('A')), n-len(w.rstrip('B'))


def check_raw():
    assert val("AB") == (1, 0) and val("BA") == (1, 1)
    assert val("ABBA") == val("BABA")
    weights = list(product(product(range(3), repeat=2), repeat=2))
    count = 0
    for n in range(10):
        classes, reverse = {}, {}
        for w in words(n):
            signature = tuple(val(w, pair) for pair in weights)
            key = raw_quotient(w)
            assert classes.setdefault(key, signature) == signature
            assert reverse.setdefault(signature, key) == key
            count += len(weights)
        assert len(classes) == (n*(n-1)+2 if n else 1)
    print("Raw word evaluations:", count)
    k = 0
    for r, s, b in moves(7):
        digit = (1, 0) if b else (0, 1)
        for z in product(range(12), repeat=2):
            assert move(z, (r, s, b)) == copy_by_tail((r, s), digit, z)
            k += 1
    print("Copied actions checked:", k)


def profile(i, u, v, p, q):
    # Point is a pairing of a two-level point and the point of weights p, q.
    a = val(u)
    x = val(v)
    digit = (0, 1) if i == 'A' else (1, 0)
    def weight(w):
        return w.count('A')*p+w.count('B')*q
    return copy_by_tail(a, digit, x) != x or weight(v) >= weight(u)


def check_profiles():
    ratios = {Fraction(p, q) for p in range(1, 10) for q in range(1, 10)}
    for t in ratios:
        p, q = t.numerator, t.denominator
        for i in 'AB':
            for n in range(7):
                for u in words(n):
                    assert profile(i, u, '', p, q) == (u == '')
        assert not profile('A', 'ABA', 'AB', p, q)
        assert profile('A', 'ABA', 'BA', p, q)
    print("Paired profile tests:", len(ratios))
    counts = []
    for n in range(1, 11):
        cutpoints = sorted({Fraction(x, y) for x in range(1, n+1) for y in range(1, n+1)})
        intervals = [(a+b)/2 for a, b in zip([0]+cutpoints, cutpoints+[n+1])]
        sigs, rows = set(), set()
        for t in cutpoints+intervals:
            p, q = t.numerator, t.denominator
            sig = tuple(profile(i, l*s, r*h, p, q) for i, l, r in
                        (('A', 'A', 'B'), ('A', 'B', 'A'), ('B', 'A', 'B'))
                        for s in range(1, n+1) for h in range(1, n+1))
            sigs.add(sig)
            rows.add(tuple((s*p <= h*q, h*q <= s*p)
                           for s in range(1, n+1) for h in range(1, n+1)))
        tot = sum(gcd(a, b) == 1 for a in range(1, n+1) for b in range(1, a+1))
        assert len(sigs) == len(rows) == 4*tot-1
        counts.append(len(sigs))
    print("Distinct paired profiles on the three pure-word tests, n = 1..10:", counts)



def check_independent_bits():
    tests = 0
    for size in range(1, 101):
        c = size**2
        m = c+1
        for j in range(1, size+1):
            q = m+2*j
            p = q+1
            z = c-j**2
            assert 0 <= z < min(p, q)
            assert (2*p+q) > p+q+z
            for i in range(1, size+1):
                a = c+m*i+i**2
                b = a+i
                assert p*a-q*b-z == (i-j)**2
                assert (p*a <= q*b+z) == (i == j)
                assert b <= size**3 + 2*size**2 + 2*size
                tests += 1
    size = 10
    c, m = size**2, size**2+1
    outputs = set()
    for mask in range(1 << size):
        state = []
        for i in range(1, size+1):
            a = c+m*i+i*i
            b = a+i
            state.append(any((m+2*j+1)*a <= (m+2*j)*b+c-j*j
                             for j in range(1, size+1) if mask >> (j-1) & 1))
        outputs.add(tuple(state))
    assert len(outputs) == 1 << size
    print("Selector entries:", tests, "distinct bit vectors:", len(outputs))



def normal(w, d):
    # Here words are in execution order, unlike in val().
    a = b = 0
    seen_x = seen_y = False
    for end, x in enumerate(w, 1):
        if x == 'X':
            a += 1
            seen_x |= b >= d
        else:
            b += 1
            seen_y |= a >= d
        if min(a, b) > d and seen_x and seen_y:
            return w[:end], w.count('X'), w.count('Y')
    return w, w.count('X'), w.count('Y')


def run(w, start, xx, yy):
    z = start
    for letter in w:
        z = move(z, xx if letter == 'X' else yy)
    return z


def check_depth():
    # All substitutions at the origin. Each child state is calculated
    # directly from its parent's list of states. Also test every predicted
    # collision on a square of nonzero starts at the smaller depths.
    for d in range(5):
        instructions = moves(d)
        assignments = list(product(instructions, repeat=2))
        states = {"": ((0, 0),)*len(assignments)}
        first = None
        trials = 0
        for n in range(1, 2*d+5):
            states = {w+x:tuple(move(z, ops[x == 'Y']) for z, ops in zip(results, assignments))
                      for w, results in states.items() for x in "XY"}
            seen, reverse = {}, {}
            for w, signature in states.items():
                key = normal(w, d)
                assert seen.setdefault(key, signature) == signature
                assert reverse.setdefault(signature, key) == key
            if len(seen) < len(states) and first is None:
                first = n
            if n == 2*d+4:
                lost = comb(2*d+2, d+1) - (2*comb(2*d, d-1) if d else 0)
                assert len(states)-len(seen) == lost
                for k in words(2*d+2, 'XY'):
                    if normal(k+'XY', d) != normal(k+'YX', d):
                        continue
                    for ops in assignments:
                        for z in product(range(d+2), repeat=2):
                            f = run(k, z, *ops)
                            assert run("XY", f, *ops) == run("YX", f, *ops)
                            trials += 1
        assert first == 2*d+4
        print(f"d={d}, instructions={len(instructions)}, first={first}, "
              f"classes at first={len(seen)}, commutation checks={trials}")


if __name__ == "__main__":
    assert __debug__
    check_raw()
    check_profiles()
    check_independent_bits()
    check_depth()
