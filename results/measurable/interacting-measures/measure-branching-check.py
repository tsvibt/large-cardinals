# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-wholeness-thread, commit 3debc8beab2e, path jobs/2026-12-25-laver-wholeness-thread/originals/measure-branching-check.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Enumerate count profiles and test the overlap example (Python 3.10+)."""
from itertools import product
from collections import Counter

def next_types(previous):
    """Vectors over previous types in their original order, earlier first."""
    def extend(prefix):
        i = len(prefix)
        if i == len(previous):
            yield prefix
            return
        t = previous[i]
        assert not any(t[i:])
        for k in range(3 if all(x >= y for x, y in zip(prefix, t)) else 1):
            yield from extend(prefix + (k,))
    # Descendant types have zeroes in the newly introduced coordinates.
    old = [t+(0,)*(len(previous)-len(t)) for t in previous]
    known = set(old)
    return old + [t for t in extend(()) if t not in known]

def canonical(type_list):
    # Put two copies of each member of the previous level below one root.
    for v in type_list:
        labels = [(k, j) for k, count in enumerate(v) for j in range(count)]
        pred = {p: {q for q in labels if q[1] < type_list[p[0]][q[0]]}
                for p in labels}
        for p in labels:
            assert p not in pred[p]
            assert all(pred[q] <= pred[p] for q in pred[p])
            assert len(pred[p]) == sum(type_list[p[0]])

def compare_posets():
    common = ((), (), (0,), (0,), (0,1,2,3))
    split = ((), (), (0,), (1,), (0,1,2,3))
    def types(poset):
        out = []
        for row in poset:
            assert all(set(poset[i]) <= set(row) for i in row)
            out.append(tuple(sorted(Counter(out[i] for i in row).items())))
        return out
    def overlaps(poset):
        return any(i != j and set(poset[i]) & set(poset[j])
                   for i,j in product(poset[-1], repeat=2))
    assert types(common) == types(split)
    assert overlaps(common) and not overlaps(split)

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please enable assertions.")
    types = []
    for h in range(1,5):
        types = next_types(types)
        print("height", h, "number of profiles", len(types))
        assert len(types) == len(set(types))
        canonical(types)
    compare_posets()
    print("The two five-point orders agree on full count types and differ on overlap.")
