# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/check-feedback-boundary.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: file renamed.
# Not peer reviewed.
"""Finite sanity checks for the feedback note and the fresh-table clock.

The strategy counts enumerate all bit policies on a tiny public tree. The
threshold check treats h(0),...,h(2^c-1) as an arbitrary vector, as allowed
by the policy. Nothing here verifies Borel determinacy or the cut argument.
"""
from itertools import product


def strategy_masks(depth, side):
    """Leaf sets compatible with each policy for one side.

    Move 0 is A. The result ignores prescriptions on unreachable histories.
    Low bits correspond to the left subtree.
    """
    if depth == 0:
        return (1,)
    sub = strategy_masks(depth - 1, 1 - side)
    offset = 1 << (depth - 1)
    if side == 0:
        return sub + tuple(mask << offset for mask in sub)
    return tuple(lo | (hi << offset) for lo in sub for hi in sub)


def check_product_bound():
    # Choose at most one representative at each leaf here. The argument for
    # many different tails at one leaf is handled separately in the proof.
    depth = 4
    policies = [strategy_masks(depth, side) for side in (0, 1)]
    tight = 0
    for reps in range(1 << (1 << depth)):
        a, b = [max((m & reps).bit_count() for m in family)
                for family in policies]
        assert reps.bit_count() <= a * b
        tight += reps.bit_count() == a * b
    print('Public representative sets checked:', 1 << (1 << depth),
          'tight cases:', tight)


def check_threshold():
    # For each possible answer vector, find a counterplay unless it is
    # all ones. A false answer at index 0 gives an empty row past the mark.
    # At the first drop i-1,i the two live requirements can both hold only
    # on intervals containing i-1. Test every pair of disjoint adjacent
    # windows on the small domains (also for the dual quiet condition).
    policies = intervals = 0
    for c in range(1, 5):
        size = 1 << c
        for h in product((0, 1), repeat=size):
            policies += 1
            if not all(h):
                i = h.index(0)
                if i:
                    assert (h[i-1], h[i]) == (1, 0)
                else:
                    assert not any(h[0] == int(0 <= t) for t in range(size+1))
        for i in range(1, size):
            times = range(1, size + 3)
            rows = [[int(t >= i - 1) for t in times],
                    [int(t < i) for t in times]]
            for a in range(size + 1):
                for b in range(a + 1, size + 2):
                    for end in range(b + 1, size + 3):
                        intervals += 1
                        assert not all(any(r[a:b]) and any(r[b:end]) for r in rows)
                        assert not all(all(r[a:b]) and all(r[b:end]) for r in rows)
    print('Threshold policies:', policies, 'interval checks:', intervals)


def check_padding():
    # Only calculate the exponent of the second jump. The value itself
    # becomes too large to write down even for small input horizons.
    for t in range(16, 1025):
        first = (1 << ((t-2)//2)) - 1
        assert first >= 2*t+6
        assert (first-2)//2 > t
        assert (t+2)*t+2 <= 1 << t
    for t in range(1, 257):
        # Boundary check in m = floor(log2(b-2)).
        b = 1 << t
        if b >= 4:
            assert (b-2).bit_length()-1 == t-1
    print('Padding checks passed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled.')
    check_product_bound()
    check_threshold()
    check_padding()
