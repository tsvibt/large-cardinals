# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/greedy_replies.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Small-instance checker for the greedy replies in greedy-replies.md.

Run python greedy_replies.py or python greedy_replies.py --test.
Uses only the standard library. The main checker accepts a set of normalized
patterns, an available domain of words, and the sorted marks. It verifies a
proposed board. It does not search all boards or all masks at large sizes.
"""
from itertools import combinations, product
from random import Random
import argparse


def pattern(x, y):
    """Normalized word pair. Comparisons and ties are retained."""
    values = x + y
    ranks = {v: i for i, v in enumerate(sorted(set(values)))}
    return tuple(ranks[v] for v in values)


def all_patterns(d):
    """Intended only for small d."""
    return {w for w in product(range(2*d), repeat=2*d)
            if max(w[:d]) > max(w[d:]) and pattern(w[:d], w[d:]) == w}


def check_rule(d, rule):
    if any(len(w) != 2*d or w != pattern(w[:d], w[d:])
           or max(w[:d]) <= max(w[d:]) for w in rule):
        raise ValueError("Need normalized downward patterns.")


def greedy(domain, rule):
    """Return the first reply map. Its fixed points are the kept words."""
    kept = []
    reply = {}
    for x in sorted(domain, key=lambda u: (max(u), u)):
        reply[x] = min((y for y in kept if max(y) < max(x)
                        and pattern(x, y) in rule), default=x)
        if reply[x] == x:
            kept.append(x)
    return reply


def shifts(x, marks):
    for a, b in zip(marks, marks[1:]):
        if a in x and b not in x and all(v <= a or v in marks for v in x):
            yield tuple(b if v == a else v for v in x)


def replay(reply, marks):
    sets = [set(marks)]
    d = len(marks) - 1
    for _ in range(d):
        nxt = sets[-1].copy()
        for x in product(sets[-1], repeat=d):
            if x not in reply:
                raise ValueError(f"Missing word {x}")
            nxt.update(reply[x])
        sets.append(nxt)
    return sets


def check(domain, marks, rule):
    """Verify all requirements of assertion G for this single input."""
    d = len(marks) - 1
    if d < 1 or list(marks) != sorted(set(marks)):
        raise ValueError("Marks must be strictly increasing.")
    bound = d+1
    for _ in range(d):
        bound += d*bound**d
    if (marks[0] < 0 or marks[-1] >= bound or
            any(len(x) != d or min(x) < 0 or max(x) >= bound for x in domain)):
        raise ValueError("Bad word length or alphabet.")
    check_rule(d, rule)
    f = greedy(domain, rule)
    sets = replay(f, marks)
    for x in product(sets[-2], repeat=d):
        for y in shifts(x, marks):
            if (f[x] == x) != (f[y] == y):
                raise ValueError(f"Broken shift {x} -> {y}")
    return f, sets


def gap_example(d):
    """Section 7. Full domain, with a single permitted pattern."""
    if d not in (2, 3):
        raise ValueError("This brute-force demo is designed for d=2 or 3.")
    marks = tuple([i*(d+1) for i in range(d)] + [d*d+1])
    rule = {(0,) + (2,)*(d-1) + (1,)*d}
    domain = set(product(range(d*d+2), repeat=d))
    f, sets = check(domain, marks, rule)
    assert len(sets[-1]) == d*d+2
    print("Word length", d, "and marks", marks)
    for i, s in enumerate(sets):
        print(f"S_{i} =", sorted(s))
    print("Kept", sum(x == y for x, y in f.items()), "of", len(domain), "words")


def check_pruning(domain, rule, queries):
    f = greedy(domain, rule)
    small = queries | {f[x] for x in queries}
    g = greedy(small, rule)
    assert all(g[x] == f[x] for x in queries)
    assert all(f[f[x]] == f[x] for x in f)


def tests():
    assert len(all_patterns(1)) == 1
    types = sorted(all_patterns(2))
    assert len(types) == 29
    # Exhaustive check of the restriction lemma on two-letter words
    # over {0,1}, allowing every domain and every subset of queries.
    words = list(product(range(2), repeat=2))
    active = sorted({pattern(x, y) for x, y in product(words, repeat=2)
                     if max(y) < max(x)})
    count = 0
    for length in range(len(active)+1):
        for rule in combinations(active, length):
            for states in product(range(3), repeat=len(words)):
                domain = {x for x, s in zip(words, states) if s}
                queries = {x for x, s in zip(words, states) if s == 2}
                check_pruning(domain, set(rule), queries)
                count += 1
    print("Exhaustive pruning checks passed", count)
    rng = Random(772)
    words = list(product(range(5), repeat=2))
    for _ in range(100):
        rule = {t for t in types if rng.randrange(2)}
        domain = {x for x in words if rng.randrange(3)}
        queries = {x for x in domain if rng.randrange(2)}
        check_pruning(domain, rule, queries)
    print("100 additional pruning checks passed")
    gap_example(2)
    gap_example(3)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    parser.add_argument("d", nargs="?", type=int, default=2, choices=[2, 3])
    args = parser.parse_args()
    if args.test:
        tests()
    else:
        gap_example(args.d)
