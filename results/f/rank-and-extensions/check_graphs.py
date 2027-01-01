# Provenance. Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-rank-and-extensions/check_graphs.py in the project's private working repository.
# Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Compare the two operations of noncrossing.md with a direct crossing test.

This checks graph combinatorics only. It does not simulate any embeddings.
Run with Python 3.10+ and no additional packages.
"""
from itertools import combinations


def by_operations(n):
    """Graphs on n vertices as sets of ordered pairs, by concatenation and outer edges."""
    families = {2: {frozenset(), frozenset({(0, 1)})}}
    for size in range(3, n + 1):
        stage = set()
        for j in range(1, size - 1):
            for left in families[j + 1]:
                for right in families[size - j]:
                    union = left.union((j + a, j + b) for a, b in right)
                    stage.add(union)
                    stage.add(union.union({(0, size - 1)}))
        families[size] = stage
    return families


def check(size, graphs):
    bits = {e: 1 << i for i, e in enumerate(combinations(range(size), 2))}
    forbidden = [bits[a, c] | bits[b, d]
                 for a, b, c, d in combinations(range(size), 4)]
    generated = {sum(bits[e] for e in g) for g in graphs}
    assert len(generated) == len(graphs)
    direct = {mask for mask in range(1 << len(bits))
              if all(mask & pair != pair for pair in forbidden)}
    assert generated == direct

    # Only pairs with two more vertices to their right need interval tests.
    required = sum(bits[e] for e in combinations(range(size - 2), 2))
    assert (required in generated) == (size <= 5)
    print(f"{size} vertices, {len(graphs)} graphs, all interval pairs {required in generated}")


if __name__ == "__main__":
    for n, family in by_operations(7).items():
        check(n, family)
