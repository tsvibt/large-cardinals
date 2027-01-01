# Provenance. Imported 2026-12-31. Source: branch cardinals/two-history-copying, commit ca70cfa997c5, path jobs/2026-12-27-two-history-copying/check-ABBA-copies.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Check finite consequences of the copying argument, Python 3.10+, no dependencies.

A schedule encodes a draw by 0 and the replay of draw i by i (one-based).
Terms (children, n) represent a descending sum of omega^(child+1), plus n.
No ultrapower, forcing, transfinite induction or large cardinal is simulated.
"""
from functools import lru_cache
from itertools import product

ZERO = ((), 0)


def schedules(length, draws=0):
    yield ()
    if length:
        for a in range(draws + 1):
            for t in schedules(length - 1, draws + (a == 0)):
                yield (a,) + t


def expand(w):
    seq = []
    for i, c in enumerate(w, 1):
        seq.append(0)
        if c == 'A':
            seq.append(i)
    return tuple(seq)


def merge(left, right, letter=None):
    """Compare by synchronized draws. Optionally form a copied output."""
    # Fresh draw numbers in the common schedule increase on every draw.
    # The input tables translate local draw numbers to common ones.
    a, b = [0], [0]
    i = j = 0
    out = []
    fresh = 0
    while i < len(left) and j < len(right):
        x, y = a[left[i]], b[right[j]]
        out.append(min(x, y))
        if x == 0 or y == 0:
            fresh += 1
        if x <= y:
            i += 1
            if not x:
                a.append(fresh)
        if y <= x:
            j += 1
            if not y:
                b.append(fresh)
    if letter is None:
        return (i < len(left)) - (j < len(right))
    if i == len(left):
        insertion = expand(letter) if isinstance(letter, str) else letter
        out.extend(a + fresh if a else 0 for a in insertion)
        fresh += insertion.count(0)
        for token in right[j:]:
            if not token:
                fresh += 1
                b.append(fresh)
            out.append(b[token])
    return tuple(out)


@lru_cache(maxsize=200000)
def value(t):
    registers = [None]
    v = ZERO
    for a in t:
        children, n = v
        if a == 0:
            registers.append(v)
            v = children, n + 1
        else:
            z = registers[a]
            v = tuple(x for x in children if x >= z) + (z,), 0
    return v


def remainder(alpha, x):
    assert alpha <= x
    a, m = alpha
    b, n = x
    if a == b:
        return (), n - m
    k = 0
    while k < min(len(a), len(b)) and a[k] == b[k]:
        k += 1
    return b[k:], n


@lru_cache(maxsize=200000)
def copied(alpha, letter, x):
    """Compute the output directly by recursion on the ordinal term."""
    if x < alpha:
        return x
    children, n = x
    if children and children[0] >= alpha:
        return tuple(copied(alpha, letter, z) for z in children), n
    rest, tail = remainder(alpha, x)
    if letter == 'B':
        return x if rest else (children, n + 1)
    return (alpha,) + rest, tail


@lru_cache(maxsize=30000)
def address_set(x):
    children, n = x
    return {(children, i) for i in range(n+1)}.union(
        *(address_set(z) for z in children))


def compare_lists(left, right):
    count = 0
    for u in left:
        a = value(u)
        for v in right:
            x = value(v)
            assert merge(u, v) == (a > x) - (a < x), (u, v)
            for c in 'AB':
                got = value(merge(u, v, c))
                assert got == copied(a, c, x), (u, v, c, got, copied(a, c, x))
                assert (got > x) == ((a <= x) if c == 'A' else a in address_set(x))
                count += 1
    return count


def concatenate(s, t):
    d = s.count(0)
    return s + tuple(z+d if z else 0 for z in t)


def substitute(a, b):
    children, n = b
    if not children:
        return a[0], a[1]+n
    return tuple(substitute(a,c) for c in children), n


def check_rigidity():
    terms = list(schedules(5))[1:]
    words = [''.join(w) for i in range(4) for w in product('AB', repeat=i)]
    keys = {w: (w.count('A'), *map(len, w.split('A'))) for w in words}
    eligible = count = 0
    for s, t in product(terms, repeat=2):
        a, b = value(s), value(t)
        assert value(concatenate(s,t)) == substitute(a,b)
        probe = tuple(value(merge(t, s, c)) > a for c in (s,t))
        predicted = bool(a[0]) and not b[0] and b not in address_set(a)
        assert (probe == (True,False)) == predicted
        if not predicted:
            continue
        eligible += 1
        letters = dict(A=s, B=t)
        paths = {'': ()}
        for w in words[1:]:
            paths[w] = concatenate(paths[w[:-1]],letters[w[-1]])
        for u, v in product(words, repeat=2):
            x, y = paths[u], paths[v]
            assert (value(x) <= value(y)) == (keys[u] <= keys[v])
            for c in 'AB':
                expected = keys[u] <= keys[v] if c == 'A' else v.startswith(u)
                assert (value(merge(x,y,letters[c])) > value(y)) == expected, (s,t,u,v,c)
                count += 1
    print('substitution pairs', len(terms)**2, 'eligible', eligible, 'copy checks', count)


def verify_levels():
    total = bits = 0
    for n in range(1,5):
        words = [''.join(x) for x in product('AB',repeat=n)]
        pads = [expand(w+'A'*w.count('B')) for w in words]
        order = sorted(range(len(words)), key=lambda i: value(pads[i]))
        probes = [expand(w) for w in words]
        for mask in range(1 << len(words)):
            chosen = [i for i in order if (mask >> i) & 1]
            if not chosen:
                t = ()
            else:
                t = pads[chosen[0]]
                for i in chosen:
                    t = merge(pads[i], t, 'A')
            assert value(t) == (tuple(value(pads[i]) for i in reversed(chosen)), 0)
            # Read back by the independent scan, not by querying the tree support.
            for k, u in enumerate(probes):
                ans = merge(merge(u,t,'B'),t) > 0
                assert ans == bool((mask >> k) & 1), (n, mask, k)
                bits += 1
            total += 1
    print('level subsets',total,'readback bits',bits)


def main():
    assert __debug__
    terms = list(schedules(6))
    # All orders and both copies, including genuinely delayed and reused indices.
    print('schedules through 6', len(terms), 'distinct ranks', len(set(map(value, terms))))
    print('general copy checks', compare_lists(terms, terms))
    # More depth on one side and shorter words on the other.
    short = list(schedules(4))
    long = list(schedules(8))
    print('asymmetric copy checks', compare_lists(short, long) + compare_lists(long, short))
    words = [''.join(w) for i in range(9) for w in product('AB', repeat=i)]
    codes = {w: expand(w) for w in words}
    keys = {w: (w.count('A'), *map(len, w.split('A'))) for w in words}
    assert len(set(map(value, codes.values()))) == len(words)
    for u, t in codes.items():
        for v, s in codes.items():
            for c in 'AB':
                expected = keys[u] <= keys[v] if c == 'A' else v.startswith(u)
                assert (value(merge(t, s, c)) > value(s)) == expected, (u,v,c)
    print('binary table checks', 2*len(words)**2)
    # Close under four consecutive copied moves at ordinary histories through 2.
    ops = [(expand(u), c) for u in words if len(u) <= 2 for c in 'AB']
    frontier = {(): ZERO}
    for d in range(1, 5):
        new = {}
        count = 0
        for t, x in frontier.items():
            for u, c in ops:
                s = merge(u, t, c)
                y = copied(value(u), c, x)
                assert value(s) == y, (d,u,c,t,s)
                new[s] = y
                count += 1
        frontier = new
        print('depth', d, 'steps checked', count, 'schedules', len(new),
              'ranks', len(set(new.values())))
    # First escape and a second read.
    z = merge(expand('B'), expand('A'), 'A')
    assert z == (0, 0, 2, 1)
    assert value(z) == ((((), 1), ZERO), 0)
    assert value(merge(expand('BA'), z, 'B')) == value(z)
    assert value(merge(expand('BA'), z, 'A')) > value(z)
    assert all(value(expand('BA'+'B'*i)) < value(z) < value(expand('BBA'))
               for i in range(100))
    print('escape checks passed')
    check_rigidity()
    verify_levels()


if __name__ == '__main__':
    main()
