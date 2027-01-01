#!/usr/bin/env python3
"""Exact minimax for Replay Windows on very small boards, under four resumption rules.

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the
direction of Tsvi Benson-Tilsen. Not peer reviewed. Companion of fewer-replay-points.md.

Boards: the output row depends only on the FIRST bit of each whole word z_1,...,z_d. It ignores
the start s and the bit play x,y. So every start offers the same play, a bit strategy has no
effect, and a whole word may be replaced by its first bit. The output bits at positions <= k+1
never matter (t_1 >= k+1, and no row is inspected before round 2), so they are set to 0.

Rules for resuming an earlier play just before the word z_i (counted from 1):
  all    every i                       (the rule of RW)
  chal   z_i belongs to Challenger     (RW^-)
  core   the same, and i >= 2          (R^c in the note)
  none   never                         (every play starts fresh; R^0 in the note)

Added after the two readings of the note, and read by nobody else: tests for section 9 of the
note (the last whole word costs nothing at even depth). See flashes, block_facts, simulate, fold.
"""
import itertools, random, sys, time
from functools import lru_cache

RULES = ("all", "chal", "core", "none")

def keeper_wins(d, k, N, table, rule, positions=False):
    """table: dict from d-tuples of bits to a frozenset of positions of the 1s."""
    def may_resume(side, i):            # i counted from 0; A moves at even i
        chal = (i % 2 == 0) != (side == "A")
        return {"all": True, "chal": chal, "core": chal and i >= 1, "none": False}[rule]

    @lru_cache(maxsize=None)
    def before_round(j, t, sides, plays):
        if j > k:
            return True
        options = {(s, ()) for s in sides}
        for s, w in plays:
            options |= {(s, w[:i]) for i in range(d) if may_resume(s, i)}
        return all(tail(j, t, sides, plays, s, w) for s, w in options)

    @lru_cache(maxsize=None)
    def tail(j, t, sides, plays, s, w):
        i = len(w)
        if i == d:
            return finish(j, t, sides, plays, (s, w))
        nxt = (tail(j, t, sides, plays, s, w + (b,)) for b in (0, 1))
        return any(nxt) if (i % 2 == 0) == (s == "A") else all(nxt)

    def finish(j, t, sides, plays, new):
        for u in range(t + 1, N + 1):   # the cut; only rows of earlier rounds are inspected
            if all(any(t < p <= u for p in table[w]) == (s == "A") for s, w in plays):
                for side in "AB":       # the designation of the newborn start
                    if before_round(j + 1, u, sides | {side}, plays | {new}):
                        return True
        return False

    if positions:                       # the two predicates "Keeper wins from here"
        return before_round, tail
    return any(before_round(1, k, frozenset(c), frozenset()) for c in "AB")

def subsets(lo, hi):
    pos = range(lo, hi + 1)
    return [frozenset(c) for r in range(len(pos) + 1) for c in itertools.combinations(pos, r)]

def compare(d, k, N, tables, label):
    t0 = time.time(); count = dict.fromkeys(RULES, 0); n = bad = sep = 0; first = None
    for table in tables:
        n += 1
        res = {r: keeper_wins(d, k, N, table, r) for r in RULES}
        for r in RULES: count[r] += res[r]
        if not (res["all"] == res["chal"] == res["core"]): bad += 1
        if res["all"] and not res["none"]: bad += 1
        if res["none"] and not res["all"]:
            sep += 1
            size = sum(map(len, table.values()))
            if first is None or size < first[0]: first = (size, table)
    print(f"{label}: d={d} k={k} N={N}, {n} boards, Keeper wins: {count}; "
          f"violations {bad}; none wins but all loses: {sep}; {time.time()-t0:.1f} s")
    if first: print("   example:", {w: sorted(v) for w, v in first[1].items()})
    sys.stdout.flush()
    assert bad == 0

def every(d, k, N):
    keys = list(itertools.product((0, 1), repeat=d))
    for rows in itertools.product(subsets(k + 2, N), repeat=len(keys)):
        yield dict(zip(keys, rows))

def sample(d, k, N, n, seed):
    rng = random.Random(seed); keys = list(itertools.product((0, 1), repeat=d)); subs = subsets(k + 2, N)
    for _ in range(n):
        yield {w: rng.choice(subs) for w in keys}

# ---- section 9 of the note ----

def flashes(hit, words, N):
    """e_1 < e_2 < ...: each e is the least L such that every last word of length L gives a 1 in
    (previous e, L]. hit(v, p) is the output bit at p; it may read only the first p bits of v."""
    es, e = [], 0
    for L in range(1, N + 1):
        if all(any(hit(v, p) for p in range(e + 1, L + 1)) for v in words(L)):
            es.append(L); e = L
    return es

def block_facts(N, n, seed):
    """Facts (a) and (b) of section 9, for random causal maps from a last word of N bits to rows."""
    rng = random.Random(seed); blocks = 0
    words = lambda L: list(itertools.product((0, 1), repeat=L))
    full = words(N)
    for _ in range(n):
        density = rng.choice((0.3, 0.5, 0.7, 0.9))
        tree = {v: rng.random() < density for L in range(1, N + 1) for v in words(L)}
        hit = lambda v, p: tree[v[:p]]
        es = [0] + flashes(hit, words, N); blocks += len(es) - 1
        for lo, hi in zip(es, es[1:]):                      # (a) no last word avoids a block
            assert all(any(hit(v, p) for p in range(lo + 1, hi + 1)) for v in full)
        for i, lo in enumerate(es):                         # (b) some last word is quiet up to the next
            hi = es[i + 1] - 1 if i + 1 < len(es) else N
            assert any(not any(hit(v, p) for p in range(lo + 1, hi + 1)) for v in full)
    print(f"section 9, facts (a) and (b): N={N}, {n} random maps, {blocks} blocks, no failure")

def simulate(table, folded, d, k, N):
    """Play the strategy of the proof of Theorem 8 against every Challenger on one first-bit board.
    The imagined contest has d-1 words, 2k rounds and the board `folded`. Returns the number of
    completed contests; an assertion fails if an inspection fails."""
    before, tail = keeper_wins(d - 1, 2 * k, N, folded, "all", positions=True)

    def finish(r, t, sides, plays, new):            # Keeper's cut and next side in imagined round r
        for u in range(t + 1, N + 1):
            if all(any(t < p <= u for p in folded[w]) == (s == "A") for s, w in plays):
                for c in "AB":
                    if before(r + 1, u, sides | {c}, plays | {new}):
                        return r + 1, u, sides | {c}, plays | {new}
        raise AssertionError("no winning cut")

    def endings(state, s, w):                       # all ways to complete the first d-1 words
        if len(w) == d - 1:
            yield w; return
        moves = (0, 1)
        if (len(w) % 2 == 0) == (s == "A"):         # Keeper writes: one winning bit
            moves = [b for b in moves if tail(*state, s, w + (b,))][:1]
            assert moves
        for b in moves:
            yield from endings(state, s, w + (b,))

    def filler(state):
        s = min(state[2])
        return finish(*state, (s, next(endings(state, s, ()))))

    def last(w, cut):                               # v(w, cut): quiet from the last flash <= cut on
        e = [0] + sorted(folded[w])
        i = max(i for i, x in enumerate(e) if x <= cut)
        hi = e[i + 1] - 1 if i + 1 < len(e) else N
        return next(b for b in (0, 1) if not any(e[i] < p <= hi for p in table[w + (b,)]))

    def go(j, T, state, rows):                      # rows: (side, all d words)
        if j > k:
            return 1
        outcomes = []                               # (new row, imagined state after one round)
        starts = {(s, ()) for s in state[2]} | {(s, w[:i]) for s, w in rows for i in range(d - 1)}
        for s, prefix in starts:
            for w in endings(state, s, prefix):
                after = finish(*state, (s, w))
                outcomes += [((s, w + (b,)), after)
                             for b in ((0, 1) if s == "A" else (last(w, after[1]),))]
        for s, w in rows:                           # resumption just before the last word
            outcomes += [((s, w[:-1] + (b,)), filler(state)) for b in ((0, 1) if s == "A" else w[-1:])]
        total = 0
        for new, after in outcomes:
            after = filler(after); u = after[1]
            for s, w in rows:
                assert any(T < p <= u for p in table[w]) == (s == "A")
            total += go(j + 1, u, after, rows | {new})
        return total

    side = next(c for c in "AB" if before(1, 2 * k, frozenset(c), frozenset()))
    return go(1, k, (1, 2 * k, frozenset(side), frozenset()), frozenset())

def fold(d, k, N, n, seed):
    """On random first-bit boards whose folded board Keeper wins, run the simulation."""
    t0 = time.time(); rng = random.Random(seed); won = contests = 0
    for _ in range(n):
        table = {}
        for w in itertools.product((0, 1), repeat=d):
            density = rng.choice((0, 0.5, 0.9, 1))
            table[w] = frozenset(p for p in range(1, N + 1) if rng.random() < density)
        folded = {w: frozenset(flashes(lambda v, p: p in table[w + v[:1]], lambda L: ((0,), (1,)), N))
                  for w in itertools.product((0, 1), repeat=d - 1)}
        if keeper_wins(d - 1, 2 * k, N, folded, "all"):
            won += 1; contests += simulate(table, folded, d, k, N)
    print(f"section 9, Theorem 8: d={d} k={k} N={N}, {n} random boards, folded board won on {won}; "
          f"{contests} contests by the strategy of the proof, no failure; {time.time()-t0:.1f} s")

if __name__ == "__main__":
    compare(1, 3, 8, every(1, 3, 8), "all boards of this kind")
    compare(2, 3, 6, every(2, 3, 6), "all boards of this kind")
    compare(2, 3, 7, every(2, 3, 7), "all boards of this kind")
    compare(2, 3, 8, sample(2, 3, 8, 6000, 1), "random boards")
    compare(2, 4, 9, sample(2, 4, 9, 1500, 2), "random boards")
    compare(3, 3, 8, sample(3, 3, 8, 1500, 3), "random boards")
    compare(4, 3, 7, sample(4, 3, 7, 300, 4), "random boards")
    block_facts(6, 400, 5)
    fold(2, 3, 13, 1000, 6)
    fold(2, 3, 15, 300, 7)
    fold(4, 3, 14, 60, 8)
