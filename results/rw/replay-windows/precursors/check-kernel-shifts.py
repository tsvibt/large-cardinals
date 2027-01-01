# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/precursors/check-kernel-shifts.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite kernel shifts. Run with Python 3.10+ and assertions enabled.

This program checks the small examples, including every order-pattern game
on the eight-letter vocabulary. No external packages or theorem prover.
The consistency bounds in the accompanying note are mathematical arguments.
"""
from itertools import combinations, product


def pattern(a):
    idx = {v: i for i, v in enumerate(sorted(set(a)))}
    return tuple(idx[v] for v in a)


def vocabulary(n, m, seeds):
    """Legal words supported by a seed or by one letter."""
    supports = [frozenset(s) for s in seeds]
    return [w for w in product(range(m), repeat=n)
            if len(set(w)) == 1 or any(frozenset(w) <= s for s in supports)]


class BDD:
    """Reduced ordered Boolean decision diagrams. IDs 0 and 1 are terminals."""
    def __init__(self):
        self.nodes = [(float("inf"), 0, 0), (float("inf"), 1, 1)]
        self.ids = {}
        self.memo = {}
        self.neg = {0: 1, 1: 0}

    def make(self, k, low, high):
        if low == high:
            return low
        a = (k, low, high)
        if a not in self.ids:
            self.ids[a] = len(self.nodes)
            self.nodes.append(a)
        return self.ids[a]

    def inv(self, a):
        if a not in self.neg:
            i, low, high = self.nodes[a]
            b = self.make(i, self.inv(low), self.inv(high))
            self.neg[a] = b
            self.neg[b] = a
        return self.neg[a]

    def both(self, a, b):
        if a > b:
            a, b = b, a
        if a == 0 or a == b:
            return a
        if a == 1:
            return b
        if (a, b) not in self.memo:
            i, low, high = self.nodes[a]
            j, f, g = self.nodes[b]
            x, y = (low, high) if i <= j else (a, a)
            u, v = (f, g) if j <= i else (b, b)
            self.memo[a, b] = self.make(min(i, j), self.both(x, u),
                                       self.both(y, v))
        return self.memo[a, b]

    def evaluate(self, node, bits):
        while node > 1:
            i, low, high = self.nodes[node]
            node = high if bits[i] else low
        return node


def solve(words):
    """Return Boolean functions for loss and each possible first reply."""
    b = BDD()
    types = sorted({pattern(x+y) for x in words for y in words if max(y) < max(x)})
    switches = {t: b.make(i, 0, 1) for i, t in enumerate(types)}
    lose, first = {}, {}
    for x in sorted(words, key=max):
        free = 1
        first[x] = {}
        for y in sorted(words):
            if max(y) >= max(x):
                continue
            win = b.both(lose[y], switches[pattern(x+y)])
            chosen = b.both(free, win)
            if chosen:
                first[x][y] = chosen
            free = b.both(free, b.inv(win))
        lose[x] = free
    return b, types, lose, first


def exchanges(first):
    return {tuple(c if a == max(x) else a for a in x)
            for x, ys in first.items() for y in ys for c in set(y)}


def saturate(n, m, seeds):
    words = vocabulary(n, m, seeds)
    while True:
        b, types, lose, first = solve(words)
        new = exchanges(first).difference(words)
        if not new:
            return words, b, types, lose, first
        words = vocabulary(n, m, words + list(new))


def lift(e, w):
    if w is None or max(w) >= len(e):
        return None
    return tuple(e[v] for v in w)


def stable(words, lose, e):
    return all(lift(e, x) is None or (lift(e, x) in lose and
               lose[lift(e, x)] == lose[x]) for x in words)


def preserves_replies(words, first, e):
    # Node identities compare the entire Boolean functions.
    return all(lift(e, x) is None or
               {lift(e, y): f for y, f in first[x].items()} == first[lift(e, x)]
               for x in words)


def rot(x):
    return None if x is None else x[1:] + x[:1]


def test(x, y, z):
    if x is None:
        return None
    if (y is not None and z is not None and
            max(y) <= max(x) and max(z) <= max(x) and y[0] <= z[0]):
        return None
    return x


def hom(words, h):
    domain = words + [None]
    return (h[None] is None and
            all(h[rot(x)] == rot(h[x]) for x in domain) and
            all(h[test(x, y, z)] == test(h[x], h[y], h[z])
                for x, y, z in product(domain, repeat=3)))


def substitution_maps(words, m):
    for i in range(m+1):
        for e in combinations(range(m), i):
            if all(lift(e, x) in words or lift(e, x) is None for x in words):
                yield e


def check_all_homs():
    for n, m, seeds in [(1, 3, [(0, 1, 2)]), (2, 2, [(0, 1)]), (2, 3, [(1, 2)])]:
        words = vocabulary(n, m, seeds)
        domain = words + [None]
        calculated = {tuple(lift(e, x) for x in words)
                      for e in substitution_maps(words, m)}
        actual = set()
        for values in product(domain, repeat=len(words)):
            h = dict(zip(domain, values+(None,)))
            if hom(words, h):
                actual.add(values)
        assert actual == calculated
        print("Classification:", n, m, len(domain)**len(words),
              "zero-fixing maps,", len(actual), "endomorphisms")


def check_bdd():
    words = vocabulary(2, 3, [(1, 2)])
    b, types, lose, first = solve(words)
    index = {t: i for i, t in enumerate(types)}
    for bits in product((0, 1), repeat=len(types)):
        losses = set()
        for x in sorted(words, key=max):
            w = next((y for y in words if max(y) < max(x) and y in losses and
                      bits[index[pattern(x+y)]]), None)
            if w is None:
                losses.add(x)
            assert (x in losses) == bool(b.evaluate(lose[x], bits))
            assert [y for y, flag in first[x].items() if b.evaluate(flag, bits)] == (
                [] if w is None else [w])
    assert stable(words, lose, (0, 2))
    assert exchanges(first).difference(words)
    closed, _, _, closed_lose, _ = saturate(2, 3, [(1, 2)])
    assert not stable(closed, closed_lose, (0, 2))
    print("Three letters:", 2**len(types), "games checked directly,",
          "shift works only before saturation")


def check_eight():
    seeds = [range(6), (*range(5), 6, 7)]
    words, b, types, lose, first = saturate(2, 8, seeds)
    assert words == vocabulary(2, 8, seeds) and len(words) == 60
    assert len(types) == 29 and not exchanges(first).difference(words)
    e = (*range(6), 7)
    assert hom(words, {x: lift(e, x) for x in words+[None]})
    assert stable(words, lose, e) and preserves_replies(words, first, e)
    print("Eight letters:", len(words), "words,", 2**len(types),
          "games,", len(b.nodes), "BDD nodes including terminals.",
          "Saturation, homomorphism, kernels and first replies verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    check_all_homs()
    check_bdd()
    check_eight()
