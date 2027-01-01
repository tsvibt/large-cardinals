# Provenance. Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/check-strong-word-traces.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for strong-word-traces.md. Run with Python 3.10+, assertions on.
No external packages. This does not test any infinite embedding assertion.
"""
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb

@cache
def board(h, d):
    return tuple(sorted(tuple(reversed(a)) for k in range(d+1)
                        for a in combinations_with_replacement(range(1, h+1), k)))

def push(stack, letter):
    return tuple(t for t in stack if t >= letter) + (letter,)

def scan(w, h, d):
    # Returns the marked nodes and starts of new blocks, excluding root as a cut.
    nodes = board(h, d)
    path = [()]
    for letter in w:
        path.append(push(path[-1], letter))
    assert all(x < y for x, y in zip(path, path[1:]))
    marks = frozenset(path).intersection(nodes)
    cuts = frozenset(b for a, b in zip(nodes, nodes[1:])
                     if any(a < p <= b for p in path))
    return marks, cuts

def consume(w, h, d):
    # Independent evaluation of the action at individual nodes.
    # Stop when the next letter is too large or a final sentinel is seen.
    nodes = board(h, d)
    out = []
    for v in nodes:
        r = v
        for t, i in enumerate((*w, h+1)):
            if not r or i > r[0]:
                break
            if i == r[0]:
                r = r[1:]
        out.append((t, r))
    assert out == sorted(out)
    marks = frozenset(v for v, (_, r) in zip(nodes, out) if not r)
    cuts = frozenset(v for v, x, y in zip(nodes[1:], out, out[1:]) if x[0] != y[0])
    for v, (_, r) in zip(nodes, out):
        longest = max(k for k in range(len(v)+1) if v[:k] in marks)
        assert r == v[longest:]
    return marks, cuts

def representative(h, d, marks, cuts):
    nodes = board(h, d)
    w = []
    for i, v in enumerate(nodes):
        if v in marks and v:
            w.append(v[-1])
        if i+1 < len(nodes) and nodes[i+1] in cuts - marks:
            assert len(v) == d and v in marks and d > 0
            w.append(1)
    return tuple(w)

@cache
def subtrees(h, d):
    if not d or not h:
        return (frozenset([()]),)
    choices = [ (frozenset(),) + subtrees(i, d-1) for i in range(1, h+1) ]
    return tuple(frozenset([()] + [(i,)+v for i, child in enumerate(children, 1)
                                    for v in child]) for children in product(*choices))

def decorated(h, d):
    nodes = board(h, d)
    for marks in subtrees(h, d):
        gaps = [b for a, b in zip(nodes, nodes[1:])
                if len(a) == d and a in marks and b not in marks]
        for bits in product((0, 1), repeat=len(gaps)):
            cuts = (marks - {()}) | frozenset(g for g, take in zip(gaps, bits) if take)
            yield marks, cuts

# Matrix carries a bit indicating whether the last board node was marked at depth d.
# A skipped subtree has a doubled weight if that bit is 1.
@cache
def matrix(h, d):
    if d == 0:
        return ((0, 1), (0, 1))
    row = (1, 0)
    for i in range(1, h+1):
        m = matrix(i, d-1)
        row = (row[0]*(m[0][0]+1) + row[1]*(m[1][0]+2),
               row[0]*m[0][1] + row[1]*m[1][1])
    return row, row

@cache
def count1(h, d):
    return 1 if h*d == 0 else count1(h-1, d) * (1 + count1(h, d-1))

def count2(h, d):
    return sum(matrix(h, d)[0])

def check(h, d):
    nodes = board(h, d)
    m = comb(h+d, d)
    assert len(nodes) == m
    assert len(subtrees(h, d)) == count1(h, d)
    seen = set()
    for signature in decorated(h, d):
        assert signature not in seen
        seen.add(signature)
        w = representative(h, d, *signature)
        assert len(w) == len(signature[1])
        assert scan(w, h, d) == signature == consume(w, h, d)
    assert len(seen) == count2(h, d)
    assert max(len(c) for _,c in seen) == m-1
    print(f'{h:2} {d:2} {m:4} {count1(h,d):9} {count2(h,d):10} {m-1:6}')

def check_words(h, d, length):
    shapes = {}
    alphabet = range(1, h+1)
    for n in range(length+1):
        for w in product(alphabet, repeat=n):
            s = scan(w, h, d)
            assert s == consume(w, h, d)
            assert n >= len(s[1])
            r = representative(h, d, *s)
            assert scan(r, h, d) == s
            for i in alphabet:
                for left in (True, False):
                    nxt = scan((i,)+w if left else w+(i,), h, d)
                    assert shapes.setdefault((s, i, left), nxt) == nxt
    return sum(h**n for n in range(length+1))

def check_factors(n, d):
    """The finite tables of §7, using (0,s,t) as a tag for a pair."""
    from itertools import combinations
    def key(v):
        if not v:
            return ()
        if v[0] == 0:
            return (v[1], 0, v[2])
        return (v[0], 1) + v[1:]

    def act(a, b, v):
        if not v:
            return v
        pair = v[0] == 0
        s = v[1] if pair else v[0]
        if s > b or s < a:
            return v
        if not a:  # Original embedding with label b
            return v[1:] if not pair and s == b else ()
        if s < b:
            return (0, a, s)
        if pair:
            return (0, a, v[2])
        return v[1:] if len(v)>1 and v[1]>a else (a,) + v[1:]

    nodes = set(board(n, d))
    pairs = {(0, a, t) for a in range(1, n) for t in range(a, n)}
    order = sorted(nodes | pairs, key=key)
    indices = range(n+1)
    generated = nodes.copy()
    assert len(order) == comb(n+d, d) + comb(n, 2)
    for a,b in combinations(indices,2):
        out = [act(a,b,v) for v in order]
        assert out == sorted(out, key=key)
        assert all(key(y)<=key(x) for x,y in zip(order, out))
        generated.update(act(a,b,v) for v in nodes)
        assert set(out) <= set(order)
    assert generated == set(order)
    for a,b,c in combinations(indices,3):
        for v in order:
            assert act(a,c,v) == act(a,b,act(b,c,v))

if __name__ == '__main__':
    assert __debug__, 'Use Python without -O'
    print(' h  d size     unary     binary    max')
    for hd in [(0, 2), (3, 0), (1, 4), (2, 1), (2, 2), (2, 3), (2, 4),
               (3, 1), (3, 2), (3, 3), (4, 2)]:
        check(*hd)
    total = sum(check_words(*t) for t in [(2, 1, 10), (2, 2, 10), (2, 3, 9),
                                           (3, 1, 7), (3, 2, 7), (3, 3, 6)])
    print('Word/board tests including interleaved left and right checks:', total)
    assert scan((1,), 2, 1)[0] == scan((1,1), 2, 1)[0]
    assert scan((1,), 2, 1)[1] != scan((1,1), 2, 1)[1]
    for n,d in product(range(1,9),range(1,6)):
        check_factors(n,d)
    print('All finite checks passed, including 40 factor boards.')
