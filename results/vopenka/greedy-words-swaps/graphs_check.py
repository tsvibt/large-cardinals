# Provenance. Imported 2026-12-31. Source: branch cardinals/greedy-words-swaps, commit 6f395a6d4be8, path jobs/2026-12-30-greedy-words-swaps/graphs_check.py in the project's private working repository.
# Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Local exhaustive checks of three finite steps from graphs.md. Run with python3."""
from itertools import product, combinations


def test_scores():
    cases = 0
    for s in range(4):
        n = 2 ** s
        target = 2 * n - 1
        for accepted in product((False, True), repeat=n):
            weights = [target - t for t, ok in enumerate(accepted) if ok]
            total = n - 1 + sum(weights)
            extra = total + 1
            always_false = 2 * target + extra - total
            assert total + extra + always_false == 2 * (target + extra)
            contributions = {0}
            for w in weights:
                contributions |= {z + w for z in contributions}
            for p in range(n):
                for fixed in (0, 1):
                    # A false mandatory test makes success impossible.
                    exists = target + extra - p - fixed * extra in contributions
                    assert exists == bool(accepted[p] and fixed)
                    cases += 1
    return cases


def possible_rows(name):
    for length in range(name + 1):
        for inputs in combinations(range(name), length):
            for outputs in combinations(range(name), length):
                yield dict(zip(inputs, outputs))


def test_clones():
    # Check the deficit lemma even without the row-copying law.
    cases = 0
    alphabet = range(4)
    for table in product(*(possible_rows(a) for a in alphabet)):
        for u, v in product(alphabet, repeat=2):
            scores = [int(table[u].get(q) == v) + int(table[v].get(q) == u)
                      for q in alphabet]
            assert max(scores) <= 1
            assert sum(scores) <= 1
            cases += 1
    return cases


def test_gates():
    # Abstract out a Boolean gate as the actual truth table of the adjacency rule.
    n = 5
    cases = 0
    for entries in product((False, True), repeat=n*(n+1)//2):
        edges = dict(zip(((x,y) for x in range(n) for y in range(x+1)), entries))
        keep = []
        roots = []
        for x in range(n):
            first = next((y for y in keep if edges[x,y]), None)
            if first is None:
                keep.append(x)
            # The tie at y=x is harmless only if the root is a higher gate.
            active = []
            for y in range(x+1):
                c = not (y < x and y in roots)
                g = not (not edges[x,y] or c)
                if g:
                    active.append(y)
            assert first == next(iter(active), None)
            if not active:
                roots.append(x)
        assert keep == roots
        cases += 1
    return cases


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("score cases", test_scores())
    print("clone cases", test_clones())
    print("root simulations", test_gates())
