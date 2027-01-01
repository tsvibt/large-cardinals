# Provenance. Imported 2026-12-31. Source: branch cardinals/virtual-woodin-partial-swaps, commit ac280d448445, path jobs/2026-12-31-virtual-woodin-partial-swaps/graph_check.py in the project's private working repository.
# Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Local finite checks for graph.md. Run with Python 3, assertions enabled."""

from itertools import product


def compatible(pattern, data):
    subst = dict(zip(pattern, data, strict=True))
    return all(subst[p] == v for p, v in zip(pattern, data, strict=True))


def legal(t):
    return len(set(t)) < 3 or t in ((2, 0, 1), (2, 1, 0))


assert legal((2, 0, 1)) and legal((0, 1, 0))
assert compatible('120202', '201010')
assert not compatible('120202', '201000')


def partition(arity, tests):
    # The first 2*arity names carry the individual source and target coordinates.
    # Fresh names at the end of the source occur only once.
    source_storage = tuple(i for i in range(arity) for _ in range(3))
    target_storage = tuple(i for i in range(arity, 2 * arity) for _ in range(3))
    source_suffix = tuple(range(2 * arity, 2 * arity + 3 * len(tests)))
    target_suffix = tuple(i for t in tests for i in t)
    return source_storage + source_suffix + target_storage + target_suffix


def triples(v):
    return all(legal(v[j:j+3]) for j in range(0, len(v), 3))


def storage(v):
    return tuple(x for x in v for _ in range(3))


def check_partition():
    count = 0
    for tests in [((0, 1, 2),), ((1, 0, 2), (0, 3, 2)), ((3, 1, 2), (1, 0, 3))]:
        pattern = partition(2, tests)
        for x in product(range(3), repeat=4):
            tail = tuple(x[i] for t in tests for i in t)
            target = storage(x[2:]) + tail
            for suffix in [(0,) * len(tail), (2, 0, 1) * len(tests)]:
                source = storage(x[:2]) + suffix
                assert triples(source) and compatible(pattern, source + target)
                assert triples(target) == all(legal(tuple(x[i] for i in t)) for t in tests)
                for j in range(len(tail)):
                    bad = target[:6+j] + ((tail[j]+1) % 3,) + target[7+j:]
                    assert not compatible(pattern, source + bad)
                count += 1
    return count


def check_gates():
    # All directed tests on 4 vertices, including loops and reverse edges.
    n = 4
    count = 0
    for mask in range(2 ** (n * n)):
        def edge(u, v):
            return mask & (1 << (u * n + v))

        kept = []
        roots = []
        for u in range(n):
            kept.append(not any(edge(u, v) and kept[v] for v in range(u)))
            # All potential transitions from C to later or same-row R are ignored.
            c = [not (v < u and roots[v]) for v in range(n)]
            b = [not x for x in c]
            roots.append(not any(edge(u, v) and b[v] for v in range(n)))
        assert kept == roots
        count += 1
    return count


if __name__ == '__main__':
    print(f'{check_partition()} storage examples, {check_gates()} directed tests')
